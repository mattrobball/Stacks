module

public import StacksFrontier.AlgebraicGeometry.ChartModuleSystem.HomGlue
public import StacksFrontier.AlgebraicGeometry.DeRham.Comparison.AffineSections
public import StacksFrontier.AlgebraicGeometry.DeRham.Comparison.PresentationMapsCharts
public import StacksFrontier.AlgebraicGeometry.Morphisms.Syntomic.QuasiFinite
public import StacksFrontier.AlgebraicGeometry.Properties.ExtendFiniteType.IdealSheafOfHomComap
public import StacksFrontier.AlgebraicGeometry.RelativeProjQcohSheaf.AffineOpenTensorSections
public import StacksFrontier.AlgebraicGeometry.DeRham.DerivedDirectImage
public import StacksFrontier.AlgebraicGeometry.NaiveCotangentDeterminant.Sheaf

/-!
# Existence of the maps of Section 0FL7

For a locally quasi-finite syntomic morphism `f : Y ⟶ X` we glue the maps of Remark 0FL9 on the
charts `(U, V)` of `f` for which `Γ(Y, V)` has a square relative global complete intersection
presentation over `Γ(X, U)` (these cover `Y` by Discriminants, Lemma 0BWE) into maps
`c^p : Ω^p_{Y/ℤ} ⟶ f^*Ω^p_{X/ℤ} ⊗ det(NL_{Y/X})`, and show that they satisfy the conditions
(0H9C) and (0H9D) of Section 0FL7.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.chartGarelMaps`: the glued maps.

## Main results

* `AlgebraicGeometry.Scheme.Hom.chartGarelMaps_app`: on a presented chart they are the maps of
  Remark 0FL9.
* `AlgebraicGeometry.Scheme.Hom.chartGarelMaps_isNormalized`: condition (0H9C).
* `AlgebraicGeometry.Scheme.Hom.chartGarelMaps_isMultiplicative`: condition (0H9D).
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

/-- A chart `(U, V)` of `f` is *presented* when `Γ(Y, V)` has a square presentation over
`Γ(X, U)` which is a relative global complete intersection (Remark 0FL9). -/
def _root_.Stacks.AlgebraicGeometry.Scheme.Hom.ChartPresented (c : (Stacks.AlgebraicGeometry.Scheme.Hom.chartIndex f).ι) : Prop :=
  letI := (Stacks.AlgebraicGeometry.Scheme.Hom.chartAlgebra f c.property)
  ∃ (n : ℕ) (P : Algebra.Presentation Γ(X, c.val.1.val) Γ(Y, c.val.2.val) (Fin n) (Fin n)),
    (Stacks.Algebra.Presentation.IsRelativeGlobalCompleteIntersection P)

/-- Every chart of a locally quasi-finite syntomic morphism is refined near each of its points
by a presented chart (Discriminants, Lemma 0BWE, part (5)): a basic open of `V` around the
point, with the same `U`. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.exists_refines_chartPresented (hf : Stacks.AlgebraicGeometry.Syntomic f) [LocallyQuasiFinite f]
    (c : (Stacks.AlgebraicGeometry.Scheme.Hom.chartIndex f).ι) {y : Y} (hy : y ∈ ((Stacks.AlgebraicGeometry.Scheme.Hom.chartIndex f).V c).val) :
    ∃ c', (Stacks.AlgebraicGeometry.Scheme.Hom.chartIndex f).Refines c' c ∧ (Stacks.AlgebraicGeometry.Scheme.Hom.ChartPresented f c') ∧ y ∈ ((Stacks.AlgebraicGeometry.Scheme.Hom.chartIndex f).V c').val := by
  let := (Stacks.AlgebraicGeometry.Scheme.Hom.chartAlgebra f c.property)
  have := (Stacks.AlgebraicGeometry.Scheme.Hom.syntomic_chartAlgebra f hf c.val.1 c.val.2 c.property)
  have hV : IsAffineOpen c.val.2.val := c.val.2.property
  obtain ⟨r, hr, hrgci⟩ := Stacks.Algebra.Syntomic.exists_notMem_isRelativeGlobalCompleteIntersection
    (R := Γ(X, c.val.1.val)) (hV.primeIdealOf ⟨y, hy⟩).asIdeal
  have hyr : y ∈ Y.basicOpen r := by
    have h : hV.fromSpec (hV.primeIdealOf ⟨y, hy⟩) ∈ Y.basicOpen r := by
      change _ ∈ hV.fromSpec ⁻¹ᵁ Y.basicOpen r
      rw [hV.fromSpec_preimage_basicOpen r]
      exact (PrimeSpectrum.mem_basicOpen r _).mpr hr
    rwa [hV.fromSpec_primeIdealOf ⟨y, hy⟩] at h
  have hle : Y.basicOpen r ≤ f ⁻¹ᵁ c.val.1.val := (Y.basicOpen_le r).trans c.property
  let c' : (Stacks.AlgebraicGeometry.Scheme.Hom.chartIndex f).ι := ⟨(c.val.1, ⟨Y.basicOpen r, hV.basicOpen r⟩), hle⟩
  refine ⟨c', ⟨Stacks.AlgebraicGeometry.Scheme.IsBasicOpenOf.refl _, ⟨r, rfl⟩⟩, ?_, hyr⟩
  let := (Stacks.AlgebraicGeometry.Scheme.Hom.chartAlgebra f c'.property)
  have := hV.isLocalization_basicOpen r
  have : IsScalarTower Γ(X, c.val.1.val) Γ(Y, c.val.2.val) Γ(Y, Y.basicOpen r) :=
    .of_algebraMap_eq fun x => by
      simp only [RingHom.algebraMap_toAlgebra, ← ConcreteCategory.comp_apply,
        Scheme.Hom.appLE_map]
      rfl
  have : Stacks.Algebra.IsRelativeGlobalCompleteIntersection Γ(X, c.val.1.val) Γ(Y, Y.basicOpen r) :=
    .of_algEquiv ((IsLocalization.algEquiv (Submonoid.powers r) (Localization.Away r)
      Γ(Y, Y.basicOpen r)).restrictScalars Γ(X, c.val.1.val))
  have : Algebra.QuasiFinite Γ(X, c.val.1.val) Γ(Y, Y.basicOpen r) :=
    (Stacks.AlgebraicGeometry.Scheme.Hom.quasiFinite_chartAlgebra f inferInstance c'.val.1 c'.val.2 c'.property)
  exact Stacks.Algebra.exists_square_presentation ((hV.basicOpen r).primeIdealOf ⟨y, hyr⟩).asIdeal

/-! ### The maps of Remark 0FL9 on presented charts -/

section ChartMaps

variable (hf : Stacks.AlgebraicGeometry.Syntomic f)

/-- A chosen square relative global complete intersection presentation of a presented chart. -/
def _root_.Stacks.AlgebraicGeometry.Scheme.Hom.chartPresentation (c : {c : (Stacks.AlgebraicGeometry.Scheme.Hom.chartIndex f).ι // (Stacks.AlgebraicGeometry.Scheme.Hom.ChartPresented f) c}) :
    letI := (Stacks.AlgebraicGeometry.Scheme.Hom.chartAlgebra f c.val.property)
    Σ n : ℕ, Algebra.Presentation Γ(X, c.val.val.1.val) Γ(Y, c.val.val.2.val) (Fin n) (Fin n) :=
  ⟨_, c.property.choose_spec.choose⟩

/-- The chosen presentation of a presented chart is a relative global complete intersection. -/
instance _root_.Stacks.AlgebraicGeometry.Scheme.Hom.isRelativeGlobalCompleteIntersection_chartPresentation
    (c : {c : (Stacks.AlgebraicGeometry.Scheme.Hom.chartIndex f).ι // (Stacks.AlgebraicGeometry.Scheme.Hom.ChartPresented f) c}) :
    letI := (Stacks.AlgebraicGeometry.Scheme.Hom.chartAlgebra f c.val.property)
    (Stacks.Algebra.Presentation.IsRelativeGlobalCompleteIntersection ((Stacks.AlgebraicGeometry.Scheme.Hom.chartPresentation f c)).2) :=
  c.property.choose_spec.choose_spec

/-- The maps of Remark 0FL9 on a presented chart `(U, V)`, with values in
`det(NL_{Γ(V)/Γ(U)})`. -/
def _root_.Stacks.AlgebraicGeometry.Scheme.Hom.chartGarelMap (c : {c : (Stacks.AlgebraicGeometry.Scheme.Hom.chartIndex f).ι // (Stacks.AlgebraicGeometry.Scheme.Hom.ChartPresented f) c}) (p : ℕ) :
    letI := (Stacks.AlgebraicGeometry.Scheme.Hom.chartAlgebra f c.val.property)
    (⋀[Γ(Y, c.val.val.2.val)]^p Ω[Γ(Y, c.val.val.2.val)⁄ℤ]) →ₗ[Γ(Y, c.val.val.2.val)]
      (⋀[Γ(Y, c.val.val.2.val)]^p
          (Γ(Y, c.val.val.2.val) ⊗[Γ(X, c.val.val.1.val)] Ω[Γ(X, c.val.val.1.val)⁄ℤ]))
        ⊗[Γ(Y, c.val.val.2.val)] (Stacks.AlgebraicGeometry.Scheme.Hom.detNLChart f) hf c.val :=
  letI := (Stacks.AlgebraicGeometry.Scheme.Hom.chartAlgebra f c.val.property)
  haveI := (Stacks.AlgebraicGeometry.Scheme.Hom.syntomic_chartAlgebra f hf c.val.val.1 c.val.val.2 c.val.property)
  Stacks.DeRham.presentationDetNLMap ((Stacks.AlgebraicGeometry.Scheme.Hom.chartPresentation f c)).2 p

attribute [local instance] Stacks.AlgebraicGeometry.Scheme.Hom.isQuasicoherent_relativeDifferentialForms

/-- The sections over `V` of `f^*Ω^p_{X/ℤ} ⊗ det(NL_{Y/X})` are
`Γ(f^*Ω^p_{X/ℤ}, V) ⊗ Γ(det(NL_{Y/X}), V)`, for `V` affine. -/
def _root_.Stacks.AlgebraicGeometry.Scheme.Hom.twistedSectionsEquiv {V : Y.Opens} (hV : IsAffineOpen V) (L : Y.Modules) [L.IsQuasicoherent]
    (p : ℕ) :
    Γ((Stacks.AlgebraicGeometry.Scheme.Hom.twistedPullbackForms f L p), V) ≃ₗ[Γ(Y, V)] Γ((Stacks.AlgebraicGeometry.Scheme.Hom.pullbackForms f p), V) ⊗[Γ(Y, V)] Γ(L, V) :=
  (Stacks.AlgebraicGeometry.AffineOpenTensorSections.gammaTensorEquiv hV
    ((Stacks.AlgebraicGeometry.Scheme.Hom.pullbackForms f p)) L).symm

open Stacks.PullbackTensorCoherence in
/-- Restriction of a local pure tensor of `f^*Ω^p_{X/ℤ} ⊗ L` is the pure tensor of the
restrictions. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.twistedPullbackFormsTmul_restrict (L : Y.Modules) (p : ℕ) {V V' : Y.Opens} (h : V' ≤ V)
    (a : Γ((Stacks.AlgebraicGeometry.Scheme.Hom.pullbackForms f p), V)) (t : Γ(L, V)) :
    ((Stacks.AlgebraicGeometry.Scheme.Hom.twistedPullbackForms f L p)).presheaf.map (homOfLE h).op
        ((Stacks.AlgebraicGeometry.Scheme.Hom.twistedPullbackFormsTmul f L p V a t)) =
      (Stacks.AlgebraicGeometry.Scheme.Hom.twistedPullbackFormsTmul f L p V' (((Stacks.AlgebraicGeometry.Scheme.Hom.pullbackForms f p)).presheaf.map (homOfLE h).op a)
        (L.presheaf.map (homOfLE h).op t)) :=
  tmul_restrict (homOfLE h).op a t

/-- `twistedSectionsEquiv` on a pure tensor is the local pure tensor. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.twistedSectionsEquiv_symm_tmul {V : Y.Opens} (hV : IsAffineOpen V) (L : Y.Modules)
    [L.IsQuasicoherent] (p : ℕ) (a : Γ((Stacks.AlgebraicGeometry.Scheme.Hom.pullbackForms f p), V)) (t : Γ(L, V)) :
    ((Stacks.AlgebraicGeometry.Scheme.Hom.twistedSectionsEquiv f hV L p)).symm (a ⊗ₜ t) = (Stacks.AlgebraicGeometry.Scheme.Hom.twistedPullbackFormsTmul f L p V a t) :=
  rfl

variable {f} in
/-- The maps of Remark 0FL9 on presented charts are natural under refinement (Lemma 0H9F
for the localizations `Γ(U) → Γ(U')`, `Γ(V) → Γ(V')`): the maps on a refinement, precomposed
with the restriction of forms, are the maps on the chart followed by the base change of pulled
back forms and of determinants. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.chartGarelMap_restrict [LocallyQuasiFinite f]
    (c c' : {c : (Stacks.AlgebraicGeometry.Scheme.Hom.chartIndex f).ι // (Stacks.AlgebraicGeometry.Scheme.Hom.ChartPresented f) c}) (h : (Stacks.AlgebraicGeometry.Scheme.Hom.chartIndex f).Refines c'.val c.val)
    (p : ℕ) (η : letI :=
        (Stacks.AlgebraicGeometry.Scheme.Hom.chartAlgebra f c.val.property); ⋀[Γ(Y, c.val.val.2.val)]^p Ω[Γ(Y, c.val.val.2.val)⁄ℤ]) :
    letI := (Stacks.AlgebraicGeometry.Scheme.Hom.chartAlgebra f c.val.property)
    letI := (Stacks.AlgebraicGeometry.Scheme.Hom.chartAlgebra f c'.val.property)
    letI := (Stacks.AlgebraicGeometry.Scheme.restrictAlgebra X h.1.le)
    letI := (Stacks.AlgebraicGeometry.Scheme.restrictAlgebra Y h.2.le)
    letI := (Stacks.AlgebraicGeometry.Scheme.Hom.chartAlgebra f (h.2.le.trans c.val.property))
    haveI := (Stacks.AlgebraicGeometry.Scheme.Hom.isScalarTower_chartAlgebra_restrict f c.val.property c'.val.property h.1.le h.2.le)
    haveI := (Stacks.AlgebraicGeometry.Scheme.Hom.isScalarTower_restrict_chartAlgebra f c.val.property h.2.le)
    (Stacks.AlgebraicGeometry.Scheme.Hom.chartGarelMap f hf c' p (Stacks.ExteriorAlgebra.powMapₛₗ p (algebraMap Γ(Y, c.val.val.2.val)
        Γ(Y, c'.val.val.2.val))
            (Stacks.DeRham.kaehlerMapₛₗ Γ(Y, c.val.val.2.val) Γ(Y, c'.val.val.2.val)) η)) =
      TensorProduct.map (Stacks.ExteriorAlgebra.powMapₛₗ p (algebraMap Γ(Y, c.val.val.2.val)
          Γ(Y, c'.val.val.2.val)) (Stacks.DeRham.formsBaseChangeMapₛₗ Γ(X, c.val.val.1.val)
            Γ(Y, c.val.val.2.val) Γ(X, c'.val.val.1.val) Γ(Y, c'.val.val.2.val)))
        ((Stacks.AlgebraicGeometry.Scheme.Hom.detNLChartRestrict f hf h)) ((Stacks.AlgebraicGeometry.Scheme.Hom.chartGarelMap f hf c p η)) := by
  let := (Stacks.AlgebraicGeometry.Scheme.Hom.chartAlgebra f c.val.property)
  let := (Stacks.AlgebraicGeometry.Scheme.Hom.chartAlgebra f c'.val.property)
  let := (Stacks.AlgebraicGeometry.Scheme.restrictAlgebra X h.1.le)
  let := (Stacks.AlgebraicGeometry.Scheme.restrictAlgebra Y h.2.le)
  let := (Stacks.AlgebraicGeometry.Scheme.Hom.chartAlgebra f (h.2.le.trans c.val.property))
  have := (Stacks.AlgebraicGeometry.Scheme.Hom.isScalarTower_chartAlgebra_restrict f c.val.property c'.val.property h.1.le h.2.le)
  have := (Stacks.AlgebraicGeometry.Scheme.Hom.isScalarTower_restrict_chartAlgebra f c.val.property h.2.le)
  have := (Stacks.AlgebraicGeometry.Scheme.Hom.syntomic_chartAlgebra f hf c.val.val.1 c.val.val.2 c.val.property)
  have := (Stacks.AlgebraicGeometry.Scheme.Hom.syntomic_chartAlgebra f hf c'.val.val.1 c'.val.val.2 c'.val.property)
  exact (Stacks.AlgebraicGeometry.Scheme.Hom.presentationDetNLMap_detNLChartRestrict f hf h ((Stacks.AlgebraicGeometry.Scheme.Hom.chartPresentation f c)).2
    ((Stacks.AlgebraicGeometry.Scheme.Hom.chartPresentation f c')).2 p η)

/-- The identification of the sections of `f^*Ω^p_{X/ℤ} ⊗ det(NL_{Y/X})` over a presented chart
with the ring-level module. -/
def _root_.Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv (c : {c : (Stacks.AlgebraicGeometry.Scheme.Hom.chartIndex f).ι // (Stacks.AlgebraicGeometry.Scheme.Hom.ChartPresented f) c}) (p : ℕ) :
    letI := (Stacks.AlgebraicGeometry.Scheme.Hom.chartAlgebra f c.val.property)
    Γ((Stacks.AlgebraicGeometry.Scheme.Hom.twistedPullbackForms f ((Stacks.AlgebraicGeometry.Scheme.Hom.detNL f hf)) p), c.val.val.2.val) ≃ₗ[Γ(Y, c.val.val.2.val)]
      (⋀[Γ(Y, c.val.val.2.val)]^p
          (Γ(Y, c.val.val.2.val) ⊗[Γ(X, c.val.val.1.val)] Ω[Γ(X, c.val.val.1.val)⁄ℤ]))
        ⊗[Γ(Y, c.val.val.2.val)] (Stacks.AlgebraicGeometry.Scheme.Hom.detNLChart f) hf c.val :=
  letI := (Stacks.AlgebraicGeometry.Scheme.Hom.chartAlgebra f c.val.property)
  (Stacks.AlgebraicGeometry.Scheme.Hom.twistedSectionsEquiv f c.val.val.2.property ((Stacks.AlgebraicGeometry.Scheme.Hom.detNL f hf)) p) ≪≫ₗ
    TensorProduct.congr (Stacks.AlgebraicGeometry.Scheme.pullbackFormsSectionsEquiv c.val.val.2.property f
        c.val.val.1.property c.val.property p)
      ((Stacks.AlgebraicGeometry.Scheme.Hom.detNLSectionsEquiv f hf c.val))

/-- `chartTwistedEquiv` on a local pure tensor. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv_tmul (c : {c : (Stacks.AlgebraicGeometry.Scheme.Hom.chartIndex f).ι // (Stacks.AlgebraicGeometry.Scheme.Hom.ChartPresented f) c}) (p : ℕ)
    (a : Γ((Stacks.AlgebraicGeometry.Scheme.Hom.pullbackForms f p), c.val.val.2.val)) (t : Γ((Stacks.AlgebraicGeometry.Scheme.Hom.detNL f hf), c.val.val.2.val)) :
    letI := (Stacks.AlgebraicGeometry.Scheme.Hom.chartAlgebra f c.val.property)
    (Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv f hf c p ((Stacks.AlgebraicGeometry.Scheme.Hom.twistedPullbackFormsTmul f ((Stacks.AlgebraicGeometry.Scheme.Hom.detNL f hf)) p c.val.val.2.val a t))) =
      Stacks.AlgebraicGeometry.Scheme.pullbackFormsSectionsEquiv c.val.val.2.property f c.val.val.1.property c.val.property
          p a ⊗ₜ
        (Stacks.AlgebraicGeometry.Scheme.Hom.detNLSectionsEquiv f) hf c.val t := by
  let := (Stacks.AlgebraicGeometry.Scheme.Hom.chartAlgebra f c.val.property)
  refine (congrArg ((Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv f hf c p))
    ((Stacks.AlgebraicGeometry.Scheme.Hom.twistedSectionsEquiv_symm_tmul f c.val.val.2.property ((Stacks.AlgebraicGeometry.Scheme.Hom.detNL f hf)) p a t)).symm).trans ?_
  simp only [Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    TensorProduct.congr_tmul]

variable {f} in
/-- `chartTwistedEquiv` is natural under restriction to a refinement, on local pure tensors. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv_restrict_tmul
    (c c' : {c : (Stacks.AlgebraicGeometry.Scheme.Hom.chartIndex f).ι // (Stacks.AlgebraicGeometry.Scheme.Hom.ChartPresented f) c}) (h : (Stacks.AlgebraicGeometry.Scheme.Hom.chartIndex f).Refines c'.val c.val)
    (p : ℕ) (a : Γ((Stacks.AlgebraicGeometry.Scheme.Hom.pullbackForms f p), c.val.val.2.val)) (t : Γ((Stacks.AlgebraicGeometry.Scheme.Hom.detNL f hf), c.val.val.2.val)) :
    letI := (Stacks.AlgebraicGeometry.Scheme.Hom.chartAlgebra f c.val.property)
    letI := (Stacks.AlgebraicGeometry.Scheme.Hom.chartAlgebra f c'.val.property)
    letI := (Stacks.AlgebraicGeometry.Scheme.restrictAlgebra X h.1.le)
    letI := (Stacks.AlgebraicGeometry.Scheme.restrictAlgebra Y h.2.le)
    letI := (Stacks.AlgebraicGeometry.Scheme.Hom.chartAlgebra f (h.2.le.trans c.val.property))
    haveI := (Stacks.AlgebraicGeometry.Scheme.Hom.isScalarTower_chartAlgebra_restrict f c.val.property c'.val.property h.1.le h.2.le)
    haveI := (Stacks.AlgebraicGeometry.Scheme.Hom.isScalarTower_restrict_chartAlgebra f c.val.property h.2.le)
    (Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv f hf c' p
        (((Stacks.AlgebraicGeometry.Scheme.Hom.twistedPullbackForms f ((Stacks.AlgebraicGeometry.Scheme.Hom.detNL f hf)) p)).presheaf.map (homOfLE h.2.le).op
          ((Stacks.AlgebraicGeometry.Scheme.Hom.twistedPullbackFormsTmul f ((Stacks.AlgebraicGeometry.Scheme.Hom.detNL f hf)) p c.val.val.2.val a t)))) =
      TensorProduct.map (Stacks.ExteriorAlgebra.powMapₛₗ p (algebraMap Γ(Y, c.val.val.2.val)
          Γ(Y, c'.val.val.2.val)) (Stacks.DeRham.formsBaseChangeMapₛₗ Γ(X, c.val.val.1.val)
            Γ(Y, c.val.val.2.val) Γ(X, c'.val.val.1.val) Γ(Y, c'.val.val.2.val)))
        ((Stacks.AlgebraicGeometry.Scheme.Hom.detNLChartRestrict f hf h))
        ((Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv f hf c p
            ((Stacks.AlgebraicGeometry.Scheme.Hom.twistedPullbackFormsTmul f ((Stacks.AlgebraicGeometry.Scheme.Hom.detNL f hf)) p c.val.val.2.val a t)))) := by
  let := (Stacks.AlgebraicGeometry.Scheme.Hom.chartAlgebra f c.val.property)
  let := (Stacks.AlgebraicGeometry.Scheme.Hom.chartAlgebra f c'.val.property)
  let := (Stacks.AlgebraicGeometry.Scheme.restrictAlgebra X h.1.le)
  let := (Stacks.AlgebraicGeometry.Scheme.restrictAlgebra Y h.2.le)
  let := (Stacks.AlgebraicGeometry.Scheme.Hom.chartAlgebra f (h.2.le.trans c.val.property))
  have := (Stacks.AlgebraicGeometry.Scheme.Hom.isScalarTower_chartAlgebra_restrict f c.val.property c'.val.property h.1.le h.2.le)
  have := (Stacks.AlgebraicGeometry.Scheme.Hom.isScalarTower_restrict_chartAlgebra f c.val.property h.2.le)
  refine (congrArg ((Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv f hf c' p))
    ((Stacks.AlgebraicGeometry.Scheme.Hom.twistedPullbackFormsTmul_restrict f ((Stacks.AlgebraicGeometry.Scheme.Hom.detNL f hf)) p h.2.le a t))).trans ?_
  refine ((Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv_tmul f hf c' p _ _)).trans ?_
  refine Eq.trans ?_ (congrArg _ ((Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv_tmul f hf c p a t))).symm
  refine Eq.trans ?_ (TensorProduct.map_tmul _ _ _ _).symm
  exact congrArg₂ (· ⊗ₜ ·)
    (Stacks.AlgebraicGeometry.Scheme.pullbackFormsSectionsEquiv_restrict_formsBaseChangeMapₛₗ c.val.val.2.property
        c'.val.val.2.property f
      c.val.val.1.property c'.val.val.1.property c.val.property c'.val.property h.1.le h.2.le p a)
    ((Stacks.AlgebraicGeometry.Scheme.Hom.detNLSectionsEquiv_restrict f hf h t))

variable {f} in
/-- `chartTwistedEquiv` is natural under restriction to a refinement of presented charts. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv_restrict
    (c c' : {c : (Stacks.AlgebraicGeometry.Scheme.Hom.chartIndex f).ι // (Stacks.AlgebraicGeometry.Scheme.Hom.ChartPresented f) c}) (h : (Stacks.AlgebraicGeometry.Scheme.Hom.chartIndex f).Refines c'.val c.val)
    (p : ℕ) (x : Γ((Stacks.AlgebraicGeometry.Scheme.Hom.twistedPullbackForms f ((Stacks.AlgebraicGeometry.Scheme.Hom.detNL f hf)) p), c.val.val.2.val)) :
    letI := (Stacks.AlgebraicGeometry.Scheme.Hom.chartAlgebra f c.val.property)
    letI := (Stacks.AlgebraicGeometry.Scheme.Hom.chartAlgebra f c'.val.property)
    letI := (Stacks.AlgebraicGeometry.Scheme.restrictAlgebra X h.1.le)
    letI := (Stacks.AlgebraicGeometry.Scheme.restrictAlgebra Y h.2.le)
    letI := (Stacks.AlgebraicGeometry.Scheme.Hom.chartAlgebra f (h.2.le.trans c.val.property))
    haveI := (Stacks.AlgebraicGeometry.Scheme.Hom.isScalarTower_chartAlgebra_restrict f c.val.property c'.val.property h.1.le h.2.le)
    haveI := (Stacks.AlgebraicGeometry.Scheme.Hom.isScalarTower_restrict_chartAlgebra f c.val.property h.2.le)
    (Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv f hf c' p
        (((Stacks.AlgebraicGeometry.Scheme.Hom.twistedPullbackForms f ((Stacks.AlgebraicGeometry.Scheme.Hom.detNL f hf)) p)).presheaf.map (homOfLE h.2.le).op x)) =
      TensorProduct.map (Stacks.ExteriorAlgebra.powMapₛₗ p (algebraMap Γ(Y, c.val.val.2.val)
          Γ(Y, c'.val.val.2.val)) (Stacks.DeRham.formsBaseChangeMapₛₗ Γ(X, c.val.val.1.val)
            Γ(Y, c.val.val.2.val) Γ(X, c'.val.val.1.val) Γ(Y, c'.val.val.2.val)))
        ((Stacks.AlgebraicGeometry.Scheme.Hom.detNLChartRestrict f hf h)) ((Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv f hf c p x)) := by
  let := (Stacks.AlgebraicGeometry.Scheme.Hom.chartAlgebra f c.val.property)
  let := (Stacks.AlgebraicGeometry.Scheme.Hom.chartAlgebra f c'.val.property)
  let := (Stacks.AlgebraicGeometry.Scheme.restrictAlgebra X h.1.le)
  let := (Stacks.AlgebraicGeometry.Scheme.restrictAlgebra Y h.2.le)
  let := (Stacks.AlgebraicGeometry.Scheme.Hom.chartAlgebra f (h.2.le.trans c.val.property))
  have := (Stacks.AlgebraicGeometry.Scheme.Hom.isScalarTower_chartAlgebra_restrict f c.val.property c'.val.property h.1.le h.2.le)
  have := (Stacks.AlgebraicGeometry.Scheme.Hom.isScalarTower_restrict_chartAlgebra f c.val.property h.2.le)
  suffices H : ∀ z, (Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv f hf c' p
      (((Stacks.AlgebraicGeometry.Scheme.Hom.twistedPullbackForms f ((Stacks.AlgebraicGeometry.Scheme.Hom.detNL f hf)) p)).presheaf.map (homOfLE h.2.le).op
        (((Stacks.AlgebraicGeometry.Scheme.Hom.twistedSectionsEquiv f c.val.val.2.property ((Stacks.AlgebraicGeometry.Scheme.Hom.detNL f hf)) p)).symm z))) =
      TensorProduct.map (Stacks.ExteriorAlgebra.powMapₛₗ p (algebraMap Γ(Y, c.val.val.2.val)
          Γ(Y, c'.val.val.2.val)) (Stacks.DeRham.formsBaseChangeMapₛₗ Γ(X, c.val.val.1.val)
            Γ(Y, c.val.val.2.val) Γ(X, c'.val.val.1.val) Γ(Y, c'.val.val.2.val)))
        ((Stacks.AlgebraicGeometry.Scheme.Hom.detNLChartRestrict f hf h)) ((Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv f hf c p
          (((Stacks.AlgebraicGeometry.Scheme.Hom.twistedSectionsEquiv f c.val.val.2.property ((Stacks.AlgebraicGeometry.Scheme.Hom.detNL f hf)) p)).symm z))) by
    simpa only [LinearEquiv.symm_apply_apply] using
      H ((Stacks.AlgebraicGeometry.Scheme.Hom.twistedSectionsEquiv f c.val.val.2.property ((Stacks.AlgebraicGeometry.Scheme.Hom.detNL f hf)) p x))
  intro z
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul a t => exact Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv_restrict_tmul hf c c' h p a t

/-- The maps of Remark 0FL9 on the sections over a presented chart:
`Γ(Ω^p_{Y/ℤ}, V) → Γ(f^*Ω^p_{X/ℤ} ⊗ det(NL_{Y/X}), V)`. -/
def _root_.Stacks.AlgebraicGeometry.Scheme.Hom.chartGarelSectionMap (c : {c : (Stacks.AlgebraicGeometry.Scheme.Hom.chartIndex f).ι // (Stacks.AlgebraicGeometry.Scheme.Hom.ChartPresented f) c}) (p : ℕ) :
    Γ(Stacks.AlgebraicGeometry.Scheme.absoluteDifferentialForms Y p, c.val.val.2.val) →ₗ[Γ(Y, c.val.val.2.val)]
      Γ((Stacks.AlgebraicGeometry.Scheme.Hom.twistedPullbackForms f ((Stacks.AlgebraicGeometry.Scheme.Hom.detNL f hf)) p), c.val.val.2.val) :=
  letI := (Stacks.AlgebraicGeometry.Scheme.Hom.chartAlgebra f c.val.property)
  ((Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv f hf c p)).symm.toLinearMap ∘ₗ (Stacks.AlgebraicGeometry.Scheme.Hom.chartGarelMap f) hf c p ∘ₗ
    (Stacks.AlgebraicGeometry.Scheme.absoluteFormsSectionsEquiv Y c.val.val.2.property p).toLinearMap

/-- `chartGarelSectionMap` read through `chartTwistedEquiv`. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv_chartGarelSectionMap (c : {c : (Stacks.AlgebraicGeometry.Scheme.Hom.chartIndex f).ι // (Stacks.AlgebraicGeometry.Scheme.Hom.ChartPresented f) c})
    (p : ℕ) (s : Γ(Stacks.AlgebraicGeometry.Scheme.absoluteDifferentialForms Y p, c.val.val.2.val)) :
    (Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv f hf c p ((Stacks.AlgebraicGeometry.Scheme.Hom.chartGarelSectionMap f hf c p s))) =
      (Stacks.AlgebraicGeometry.Scheme.Hom.chartGarelMap f hf c p (Stacks.AlgebraicGeometry.Scheme.absoluteFormsSectionsEquiv Y c.val.val.2.property p s)) := by
  let := (Stacks.AlgebraicGeometry.Scheme.Hom.chartAlgebra f c.val.property)
  unfold Stacks.AlgebraicGeometry.Scheme.Hom.chartGarelSectionMap
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply]

variable {f} in
/-- The maps on the sections over presented charts commute with the restriction maps. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.chartGarelSectionMap_restrict [LocallyQuasiFinite f]
    (c c' : {c : (Stacks.AlgebraicGeometry.Scheme.Hom.chartIndex f).ι // (Stacks.AlgebraicGeometry.Scheme.Hom.ChartPresented f) c}) (h : (Stacks.AlgebraicGeometry.Scheme.Hom.chartIndex f).Refines c'.val c.val)
    (p : ℕ) (s : Γ(Stacks.AlgebraicGeometry.Scheme.absoluteDifferentialForms Y p, c.val.val.2.val)) :
    (Stacks.AlgebraicGeometry.Scheme.Hom.chartGarelSectionMap f hf c' p
        ((Stacks.AlgebraicGeometry.Scheme.absoluteDifferentialForms Y p).presheaf.map (homOfLE h.2.le).op s)) =
      ((Stacks.AlgebraicGeometry.Scheme.Hom.twistedPullbackForms f ((Stacks.AlgebraicGeometry.Scheme.Hom.detNL f hf)) p)).presheaf.map (homOfLE h.2.le).op
        ((Stacks.AlgebraicGeometry.Scheme.Hom.chartGarelSectionMap f hf c p s)) := by
  let := (Stacks.AlgebraicGeometry.Scheme.Hom.chartAlgebra f c.val.property)
  let := (Stacks.AlgebraicGeometry.Scheme.Hom.chartAlgebra f c'.val.property)
  let := (Stacks.AlgebraicGeometry.Scheme.restrictAlgebra X h.1.le)
  let := (Stacks.AlgebraicGeometry.Scheme.restrictAlgebra Y h.2.le)
  let := (Stacks.AlgebraicGeometry.Scheme.Hom.chartAlgebra f (h.2.le.trans c.val.property))
  have := (Stacks.AlgebraicGeometry.Scheme.Hom.isScalarTower_chartAlgebra_restrict f c.val.property c'.val.property h.1.le h.2.le)
  have := (Stacks.AlgebraicGeometry.Scheme.Hom.isScalarTower_restrict_chartAlgebra f c.val.property h.2.le)
  refine ((Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv f hf c' p)).injective ?_
  refine ((Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv_chartGarelSectionMap f hf c' p _)).trans ?_
  refine Eq.trans ?_ (Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv_restrict hf c c' h p _).symm
  refine (congrArg ((Stacks.AlgebraicGeometry.Scheme.Hom.chartGarelMap f hf c' p))
    (Stacks.AlgebraicGeometry.Scheme.absoluteFormsSectionsEquiv_restrict_kaehlerMapₛₗ c.val.val.2.property
        c'.val.val.2.property h.2.le p
      s)).trans ?_
  refine (Stacks.AlgebraicGeometry.Scheme.Hom.chartGarelMap_restrict hf c c' h p _).trans ?_
  exact congrArg _ ((Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv_chartGarelSectionMap f hf c p s)).symm

/-! ### The glued maps -/

variable [LocallyQuasiFinite f]

/-- The maps of Section 0FL7 of a locally quasi-finite syntomic morphism, glued (Stacks 009U)
from the maps of Remark 0FL9 on the presented charts. -/
def _root_.Stacks.AlgebraicGeometry.Scheme.Hom.chartGarelMaps : (Stacks.AlgebraicGeometry.Scheme.Hom.GarelMaps f ((Stacks.AlgebraicGeometry.Scheme.Hom.detNL f hf))) := fun p =>
  (Stacks.AlgebraicGeometry.Scheme.Hom.chartIndex f).homOfCompatible (Stacks.AlgebraicGeometry.Scheme.Hom.ChartPresented f)
    (fun c _ hy => (Stacks.AlgebraicGeometry.Scheme.Hom.exists_refines_chartPresented f hf c hy)) (fun c =>
        c.val.val.2.val) (fun _ => rfl)
    (fun c => (Stacks.AlgebraicGeometry.Scheme.Hom.chartGarelSectionMap f hf c p))
    (fun c c' h i s => by
      obtain rfl : i = homOfLE h.2.le := Subsingleton.elim _ _
      have L := Stacks.AlgebraicGeometry.Scheme.Hom.chartGarelSectionMap_restrict hf c c' h p s
      refine Eq.trans ?_ (L.trans ?_)
      · exact congrArg ((Stacks.AlgebraicGeometry.Scheme.Hom.chartGarelSectionMap f hf c' p)) rfl
      · exact rfl)

/-- The glued maps on a presented chart are the maps of Remark 0FL9. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.chartGarelMaps_app (p : ℕ) (c : {c : (Stacks.AlgebraicGeometry.Scheme.Hom.chartIndex f).ι // (Stacks.AlgebraicGeometry.Scheme.Hom.ChartPresented f) c})
    (s : Γ(Stacks.AlgebraicGeometry.Scheme.absoluteDifferentialForms Y p, c.val.val.2.val)) :
    ((Stacks.AlgebraicGeometry.Scheme.Hom.chartGarelMaps f hf p)).app c.val.val.2.val s = (Stacks.AlgebraicGeometry.Scheme.Hom.chartGarelSectionMap f hf c p s) :=
  (Stacks.AlgebraicGeometry.Scheme.Hom.chartIndex f).homOfCompatible_app (Stacks.AlgebraicGeometry.Scheme.Hom.ChartPresented f) _ (fun c => c.val.val.2.val) (fun _ =>
      rfl) _ _ c s

/-- The glued maps on a presented chart, read through `chartTwistedEquiv`. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv_chartGarelMaps_app (p : ℕ)
    (c : {c : (Stacks.AlgebraicGeometry.Scheme.Hom.chartIndex f).ι // (Stacks.AlgebraicGeometry.Scheme.Hom.ChartPresented f) c})
    (s : Γ(Stacks.AlgebraicGeometry.Scheme.absoluteDifferentialForms Y p, c.val.val.2.val)) :
    (Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv f hf c p (((Stacks.AlgebraicGeometry.Scheme.Hom.chartGarelMaps f hf p)).val.app (op c.val.val.2.val) s)) =
      (Stacks.AlgebraicGeometry.Scheme.Hom.chartGarelMap f hf c p (Stacks.AlgebraicGeometry.Scheme.absoluteFormsSectionsEquiv Y c.val.val.2.property p s)) :=
  (congrArg ((Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv f hf c p)) ((Stacks.AlgebraicGeometry.Scheme.Hom.chartGarelMaps_app f hf p c s))).trans
    ((Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv_chartGarelSectionMap f hf c p s))

/-- Condition (0H9C) for the maps of Remark 0FL9 on a presented chart: the empty wedge goes
to `1 ⊗ δ(NL_{Γ(V)/Γ(U)})`. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.chartGarelMap_zero (c : {c : (Stacks.AlgebraicGeometry.Scheme.Hom.chartIndex f).ι // (Stacks.AlgebraicGeometry.Scheme.Hom.ChartPresented f) c}) :
    letI := (Stacks.AlgebraicGeometry.Scheme.Hom.chartAlgebra f c.val.property)
    (Stacks.AlgebraicGeometry.Scheme.Hom.chartGarelMap f hf c 0 (exteriorPower.ιMulti Γ(Y, c.val.val.2.val) 0 Fin.elim0)) =
      exteriorPower.ιMulti Γ(Y, c.val.val.2.val) 0 Fin.elim0 ⊗ₜ (Stacks.AlgebraicGeometry.Scheme.Hom.deltaNLChart f) hf c.val :=
  let := (Stacks.AlgebraicGeometry.Scheme.Hom.chartAlgebra f c.val.property)
  have := (Stacks.AlgebraicGeometry.Scheme.Hom.syntomic_chartAlgebra f hf c.val.val.1 c.val.val.2 c.val.property)
  have := (Stacks.AlgebraicGeometry.Scheme.Hom.quasiFinite_chartAlgebra f inferInstance c.val.val.1 c.val.val.2 c.val.property)
  (Stacks.DeRham.isFunnyMapFamily_presentationDetNLMap ((Stacks.AlgebraicGeometry.Scheme.Hom.chartPresentation f c)).2).map_zero

/-- Condition (0H9D) for the maps of Remark 0FL9 on a presented chart: they commute with
wedging on the left by base-changed forms on `Γ(U)`. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.chartGarelMap_wedge (c : {c : (Stacks.AlgebraicGeometry.Scheme.Hom.chartIndex f).ι // (Stacks.AlgebraicGeometry.Scheme.Hom.ChartPresented f) c}) (q p : ℕ)
    (ω : letI := (Stacks.AlgebraicGeometry.Scheme.Hom.chartAlgebra f c.val.property);
      ⋀[Γ(Y, c.val.val.2.val)]^q
          (Γ(Y, c.val.val.2.val) ⊗[Γ(X, c.val.val.1.val)] Ω[Γ(X, c.val.val.1.val)⁄ℤ]))
    (η : ⋀[Γ(Y, c.val.val.2.val)]^p Ω[Γ(Y, c.val.val.2.val)⁄ℤ]) :
    letI := (Stacks.AlgebraicGeometry.Scheme.Hom.chartAlgebra f c.val.property)
    (Stacks.AlgebraicGeometry.Scheme.Hom.chartGarelMap f hf c (q + p) (Stacks.exteriorPower.wedgeMul (R := Γ(Y, c.val.val.2.val)) q p
        (exteriorPower.map q (KaehlerDifferential.mapBaseChange ℤ Γ(X, c.val.val.1.val)
          Γ(Y, c.val.val.2.val)) ω) η)) =
      (Stacks.exteriorPower.wedgeMul (R := Γ(Y, c.val.val.2.val)) q p ω).rTensor _
        ((Stacks.AlgebraicGeometry.Scheme.Hom.chartGarelMap f hf c p η)) :=
  let := (Stacks.AlgebraicGeometry.Scheme.Hom.chartAlgebra f c.val.property)
  have := (Stacks.AlgebraicGeometry.Scheme.Hom.syntomic_chartAlgebra f hf c.val.val.1 c.val.val.2 c.val.property)
  have := (Stacks.AlgebraicGeometry.Scheme.Hom.quasiFinite_chartAlgebra f inferInstance c.val.val.1 c.val.val.2 c.val.property)
  (Stacks.DeRham.isFunnyMapFamily_presentationDetNLMap ((Stacks.AlgebraicGeometry.Scheme.Hom.chartPresentation f c)).2).map_wedge
    q p ω η

open Stacks.RingedSpace Stacks.PullbackTensorCoherence in
/-- A local pure tensor is additive in its second factor. -/
theorem _root_.Stacks.PullbackTensorCoherence.tmul_add_right {Z : RingedSpace.{u, u}}
    {A B : SheafOfModules.{u} (structureRingSheaf Z)} (U : (TopologicalSpace.Opens Z.carrier)ᵒᵖ)
    (a : A.val.obj U) (b b' : B.val.obj U) :
    tmul Z A B U a (b + b') = tmul Z A B U a b + tmul Z A B U a b' := by
  simp only [tmul, TensorProduct.tmul_add]
  exact LinearMap.map_add (((Stacks.PresheafOfModules.tensorSheafUnit A B).app U).hom) _ _

open Stacks.RingedSpace Stacks.PullbackTensorCoherence in
/-- A local pure tensor with second factor zero is zero. -/
theorem _root_.Stacks.PullbackTensorCoherence.tmul_zero_right {Z : RingedSpace.{u, u}}
    {A B : SheafOfModules.{u} (structureRingSheaf Z)} (U : (TopologicalSpace.Opens Z.carrier)ᵒᵖ)
    (a : A.val.obj U) : tmul Z A B U a 0 = 0 := by
  simp only [tmul, TensorProduct.tmul_zero]
  exact LinearMap.map_zero (((Stacks.PresheafOfModules.tensorSheafUnit A B).app U).hom)

omit [LocallyQuasiFinite f] in
open Stacks.PullbackTensorCoherence in
/-- The left action of pulled back forms on `f^*Ω^p_{X/ℤ} ⊗ det(NL_{Y/X})` on a presented chart,
on a local pure tensor. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv_twistedPullbackFormsMul_tmul
    (c : {c : (Stacks.AlgebraicGeometry.Scheme.Hom.chartIndex f).ι // (Stacks.AlgebraicGeometry.Scheme.Hom.ChartPresented f) c}) (q p : ℕ)
    (ω : Γ((Stacks.AlgebraicGeometry.Scheme.Hom.pullbackForms f q), c.val.val.2.val)) (a : Γ((Stacks.AlgebraicGeometry.Scheme.Hom.pullbackForms f p), c.val.val.2.val))
    (t : Γ((Stacks.AlgebraicGeometry.Scheme.Hom.detNL f hf), c.val.val.2.val)) :
    letI := (Stacks.AlgebraicGeometry.Scheme.Hom.chartAlgebra f c.val.property)
    (Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv f hf c (q + p)
        (((Stacks.AlgebraicGeometry.Scheme.Hom.twistedPullbackFormsMul f ((Stacks.AlgebraicGeometry.Scheme.Hom.detNL f hf)) q p)).val.app (op c.val.val.2.val)
          (tmul Y.toRingedSpace ((Stacks.AlgebraicGeometry.Scheme.Hom.pullbackForms f q)) ((Stacks.AlgebraicGeometry.Scheme.Hom.twistedPullbackForms f ((Stacks.AlgebraicGeometry.Scheme.Hom.detNL f hf)) p))
            (op c.val.val.2.val) ω
                ((Stacks.AlgebraicGeometry.Scheme.Hom.twistedPullbackFormsTmul f ((Stacks.AlgebraicGeometry.Scheme.Hom.detNL f hf)) p c.val.val.2.val a t))))) =
      (Stacks.exteriorPower.wedgeMul (R := Γ(Y, c.val.val.2.val)) q p
        (Stacks.AlgebraicGeometry.Scheme.pullbackFormsSectionsEquiv c.val.val.2.property f c.val.val.1.property
            c.val.property q ω)).rTensor _
        ((Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv f hf c p
            ((Stacks.AlgebraicGeometry.Scheme.Hom.twistedPullbackFormsTmul f ((Stacks.AlgebraicGeometry.Scheme.Hom.detNL f hf)) p c.val.val.2.val a t)))) := by
  let := (Stacks.AlgebraicGeometry.Scheme.Hom.chartAlgebra f c.val.property)
  have e₁ : eqToHom (congrArg ((Stacks.AlgebraicGeometry.Scheme.Hom.twistedPullbackForms f ((Stacks.AlgebraicGeometry.Scheme.Hom.detNL f hf)))) (Nat.cast_add q p).symm) =
      𝟙 _ := eqToHom_refl _ _
  have e₂ : eqToHom (congrArg (Stacks.AlgebraicGeometry.Scheme.Hom.pullbackForms f) (Nat.cast_add q p).symm) = 𝟙 _ :=
    eqToHom_refl _ _
  have hE : (eqToHom (congrArg ((Stacks.AlgebraicGeometry.Scheme.Hom.twistedPullbackForms f ((Stacks.AlgebraicGeometry.Scheme.Hom.detNL f hf))))
      (Nat.cast_add q p).symm)).val.app (op c.val.val.2.val)
        ((Stacks.AlgebraicGeometry.Scheme.Hom.twistedPullbackFormsTmul f ((Stacks.AlgebraicGeometry.Scheme.Hom.detNL f hf)) (q + p) c.val.val.2.val
          (((Stacks.AlgebraicGeometry.Scheme.Hom.pullbackFormsAlgebra f).mul q p).app (op c.val.val.2.val) ω a) t)) =
      (Stacks.AlgebraicGeometry.Scheme.Hom.twistedPullbackFormsTmul f ((Stacks.AlgebraicGeometry.Scheme.Hom.detNL f hf)) ((q + p : ℕ) : ℤ) c.val.val.2.val
        ((eqToHom (congrArg (Stacks.AlgebraicGeometry.Scheme.Hom.pullbackForms f) (Nat.cast_add q p).symm)).val.app (op c.val.val.2.val)
          (((Stacks.AlgebraicGeometry.Scheme.Hom.pullbackFormsAlgebra f).mul q p).app (op c.val.val.2.val) ω a)) t) := by
    rw [e₁, e₂]
    rfl
  refine (congrArg ((Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv f hf c (q + p)))
    (Stacks.AlgebraicGeometry.Scheme.Hom.twistedPullbackFormsMul_tmul f ((Stacks.AlgebraicGeometry.Scheme.Hom.detNL f hf)) q p c.val.val.2.val ω a t)).trans ?_
  refine (congrArg ((Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv f hf c (q + p))) hE).trans ?_
  refine ((Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv_tmul f hf c (q + p) _ t)).trans ?_
  refine (congrArg (· ⊗ₜ (Stacks.AlgebraicGeometry.Scheme.Hom.detNLSectionsEquiv f) hf c.val t)
    (Stacks.AlgebraicGeometry.Scheme.pullbackFormsSectionsEquiv_mul c.val.val.2.property f c.val.val.1.property
        c.val.property q p ω a)).trans ?_
  refine (LinearMap.rTensor_tmul _ _ _ _).symm.trans ?_
  exact congrArg _ ((Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv_tmul f hf c p a t)).symm

omit [LocallyQuasiFinite f] in
open Stacks.PullbackTensorCoherence in
/-- The left action of pulled back forms on `f^*Ω^p_{X/ℤ} ⊗ det(NL_{Y/X})` on a presented
chart is the wedge product on the first factor. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv_twistedPullbackFormsMul
    (c : {c : (Stacks.AlgebraicGeometry.Scheme.Hom.chartIndex f).ι // (Stacks.AlgebraicGeometry.Scheme.Hom.ChartPresented f) c}) (q p : ℕ)
    (ω : Γ((Stacks.AlgebraicGeometry.Scheme.Hom.pullbackForms f q), c.val.val.2.val))
    (x : Γ((Stacks.AlgebraicGeometry.Scheme.Hom.twistedPullbackForms f ((Stacks.AlgebraicGeometry.Scheme.Hom.detNL f hf)) p), c.val.val.2.val)) :
    letI := (Stacks.AlgebraicGeometry.Scheme.Hom.chartAlgebra f c.val.property)
    (Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv f hf c (q + p)
        (((Stacks.AlgebraicGeometry.Scheme.Hom.twistedPullbackFormsMul f ((Stacks.AlgebraicGeometry.Scheme.Hom.detNL f hf)) q p)).val.app (op c.val.val.2.val)
          (tmul Y.toRingedSpace ((Stacks.AlgebraicGeometry.Scheme.Hom.pullbackForms f q)) ((Stacks.AlgebraicGeometry.Scheme.Hom.twistedPullbackForms f ((Stacks.AlgebraicGeometry.Scheme.Hom.detNL f hf)) p))
            (op c.val.val.2.val) ω x))) =
      (Stacks.exteriorPower.wedgeMul (R := Γ(Y, c.val.val.2.val)) q p
        (Stacks.AlgebraicGeometry.Scheme.pullbackFormsSectionsEquiv c.val.val.2.property f c.val.val.1.property
            c.val.property q ω)).rTensor _
        ((Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv f hf c p x)) := by
  let := (Stacks.AlgebraicGeometry.Scheme.Hom.chartAlgebra f c.val.property)
  suffices H : ∀ z, (Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv f hf c (q + p)
        (((Stacks.AlgebraicGeometry.Scheme.Hom.twistedPullbackFormsMul f ((Stacks.AlgebraicGeometry.Scheme.Hom.detNL f hf)) q p)).val.app (op c.val.val.2.val)
          (tmul Y.toRingedSpace ((Stacks.AlgebraicGeometry.Scheme.Hom.pullbackForms f q)) ((Stacks.AlgebraicGeometry.Scheme.Hom.twistedPullbackForms f ((Stacks.AlgebraicGeometry.Scheme.Hom.detNL f hf)) p))
            (op c.val.val.2.val) ω
                (((Stacks.AlgebraicGeometry.Scheme.Hom.twistedSectionsEquiv f c.val.val.2.property ((Stacks.AlgebraicGeometry.Scheme.Hom.detNL f hf)) p)).symm z)))) =
      (Stacks.exteriorPower.wedgeMul (R := Γ(Y, c.val.val.2.val)) q p
        (Stacks.AlgebraicGeometry.Scheme.pullbackFormsSectionsEquiv c.val.val.2.property f c.val.val.1.property
            c.val.property q ω)).rTensor _
        ((Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv f hf c p
            (((Stacks.AlgebraicGeometry.Scheme.Hom.twistedSectionsEquiv f c.val.val.2.property ((Stacks.AlgebraicGeometry.Scheme.Hom.detNL f hf)) p)).symm z))) by
    simpa only [LinearEquiv.symm_apply_apply] using
      H ((Stacks.AlgebraicGeometry.Scheme.Hom.twistedSectionsEquiv f c.val.val.2.property ((Stacks.AlgebraicGeometry.Scheme.Hom.detNL f hf)) p x))
  intro z
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' =>
    refine (congrArg (fun y => (Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv f hf c (q + p)
        (((Stacks.AlgebraicGeometry.Scheme.Hom.twistedPullbackFormsMul f ((Stacks.AlgebraicGeometry.Scheme.Hom.detNL f hf)) q p)).val.app (op c.val.val.2.val)
          (tmul Y.toRingedSpace ((Stacks.AlgebraicGeometry.Scheme.Hom.pullbackForms f q)) ((Stacks.AlgebraicGeometry.Scheme.Hom.twistedPullbackForms f ((Stacks.AlgebraicGeometry.Scheme.Hom.detNL f hf)) p))
            (op c.val.val.2.val) ω y)))) (map_add _ _ _)).trans ?_
    refine (congrArg (fun y => (Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv f hf c (q + p)
        (((Stacks.AlgebraicGeometry.Scheme.Hom.twistedPullbackFormsMul f ((Stacks.AlgebraicGeometry.Scheme.Hom.detNL f hf)) q p)).val.app (op c.val.val.2.val) y)))
      (tmul_add_right _ ω _ _)).trans ?_
    refine (congrArg ((Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv f hf c (q + p))) (map_add _ _ _)).trans ?_
    refine (map_add _ _ _).trans ?_
    refine (congrArg₂ (· + ·) hz hz').trans ?_
    simp only [map_add]
  | tmul a t =>
    refine (congrArg (fun y => (Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv f hf c (q + p)
        (((Stacks.AlgebraicGeometry.Scheme.Hom.twistedPullbackFormsMul f ((Stacks.AlgebraicGeometry.Scheme.Hom.detNL f hf)) q p)).val.app (op c.val.val.2.val)
          (tmul Y.toRingedSpace ((Stacks.AlgebraicGeometry.Scheme.Hom.pullbackForms f q)) ((Stacks.AlgebraicGeometry.Scheme.Hom.twistedPullbackForms f ((Stacks.AlgebraicGeometry.Scheme.Hom.detNL f hf)) p))
            (op c.val.val.2.val) ω y))))
      ((Stacks.AlgebraicGeometry.Scheme.Hom.twistedSectionsEquiv_symm_tmul f c.val.val.2.property ((Stacks.AlgebraicGeometry.Scheme.Hom.detNL f hf)) p a t))).trans ?_
    refine ((Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv_twistedPullbackFormsMul_tmul f hf c q p ω a t)).trans ?_
    exact congrArg (fun y => (Stacks.exteriorPower.wedgeMul (R := Γ(Y, c.val.val.2.val)) q p
        (Stacks.AlgebraicGeometry.Scheme.pullbackFormsSectionsEquiv c.val.val.2.property f c.val.val.1.property
            c.val.property q ω)).rTensor _
        ((Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv f hf c p y)))
      ((Stacks.AlgebraicGeometry.Scheme.Hom.twistedSectionsEquiv_symm_tmul f c.val.val.2.property ((Stacks.AlgebraicGeometry.Scheme.Hom.detNL f hf)) p a t)).symm

include hf in
/-- Every point of `Y` lies in a presented chart. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.exists_chartPresented_mem (y : Y) :
    ∃ c : {c : (Stacks.AlgebraicGeometry.Scheme.Hom.chartIndex f).ι // (Stacks.AlgebraicGeometry.Scheme.Hom.ChartPresented f) c}, y ∈ c.val.val.2.val := by
  obtain ⟨c, hc⟩ := (Stacks.AlgebraicGeometry.Scheme.Hom.chartIndex f).exists_mem y
  obtain ⟨c', -, hK, hy⟩ := (Stacks.AlgebraicGeometry.Scheme.Hom.exists_refines_chartPresented f hf c hc)
  exact ⟨⟨c', hK⟩, hy⟩

/-- The glued maps satisfy condition (0H9C): `c^0(1) = δ(NL_{Y/X})`. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.chartGarelMaps_isNormalized : ((Stacks.AlgebraicGeometry.Scheme.Hom.chartGarelMaps f hf)).IsNormalized ((Stacks.AlgebraicGeometry.Scheme.Hom.deltaNL f hf)) := by
  refine (Stacks.AlgebraicGeometry.Scheme.Hom.GarelMaps.isNormalized_iff _ _).mpr ?_
  refine Stacks.BasisRestriction.moduleSheafSection_ext_of_cover _
    (fun c : {c : (Stacks.AlgebraicGeometry.Scheme.Hom.chartIndex f).ι // (Stacks.AlgebraicGeometry.Scheme.Hom.ChartPresented f) c} => c.val.val.2.val) (fun _ => le_top)
    (fun y _ => (Stacks.AlgebraicGeometry.Scheme.Hom.exists_chartPresented_mem f hf y)) _ _ fun c => ?_
  refine ((Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv f hf c 0)).injective ?_
  refine (congrArg ((Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv f hf c 0)) (PresheafOfModules.naturality_apply
    ((Stacks.AlgebraicGeometry.Scheme.Hom.chartGarelMaps f hf 0)).val (homOfLE (le_top : c.val.val.2.val ≤ ⊤)).op _).symm).trans ?_
  refine (congrArg (fun z => (Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv f hf c 0
    (((Stacks.AlgebraicGeometry.Scheme.Hom.chartGarelMaps f hf 0)).val.app (op c.val.val.2.val) z)))
    (?e₁ : _ = (Stacks.AlgebraicGeometry.Scheme.absoluteDifferentialFormsAlgebra Y).one.eval (op c.val.val.2.val))).trans ?_
  case e₁ =>
    exact Stacks.SheafOfModules.GradedAlgebra.one_eval_map (Stacks.AlgebraicGeometry.Scheme.absoluteDifferentialFormsAlgebra Y)
      (homOfLE (le_top : c.val.val.2.val ≤ ⊤)).op
  refine ((Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv_chartGarelMaps_app f hf 0 c _)).trans ?_
  refine (congrArg ((Stacks.AlgebraicGeometry.Scheme.Hom.chartGarelMap f hf c 0))
    (?e : _ = exteriorPower.ιMulti Γ(Y, c.val.val.2.val) 0 Fin.elim0)).trans ?_
  case e => exact Stacks.AlgebraicGeometry.Scheme.absoluteFormsSectionsEquiv_one Y c.val.val.2.property
  refine ((Stacks.AlgebraicGeometry.Scheme.Hom.chartGarelMap_zero f hf c)).trans ?_
  refine Eq.trans ?_ (congrArg ((Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv f hf c 0))
    ((Stacks.AlgebraicGeometry.Scheme.Hom.twistedPullbackFormsTmul_restrict f ((Stacks.AlgebraicGeometry.Scheme.Hom.detNL f hf)) 0 (le_top : c.val.val.2.val ≤ ⊤) _ _))).symm
  refine Eq.trans ?_ (congrArg (fun z => (Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv f hf c 0
    ((Stacks.AlgebraicGeometry.Scheme.Hom.twistedPullbackFormsTmul f ((Stacks.AlgebraicGeometry.Scheme.Hom.detNL f hf)) 0 c.val.val.2.val z
      (((Stacks.AlgebraicGeometry.Scheme.Hom.detNL f hf)).presheaf.map (homOfLE (le_top : c.val.val.2.val ≤ ⊤)).op ((Stacks.AlgebraicGeometry.Scheme.Hom.deltaNL f hf)))))))
    (?e₂ : _ = (Stacks.AlgebraicGeometry.Scheme.Hom.pullbackFormsAlgebra f).one.eval (op c.val.val.2.val))).symm
  case e₂ =>
    exact Stacks.SheafOfModules.GradedAlgebra.one_eval_map (Stacks.AlgebraicGeometry.Scheme.Hom.pullbackFormsAlgebra f)
      (homOfLE (le_top : c.val.val.2.val ≤ ⊤)).op
  refine Eq.trans ?_ ((Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv_tmul f hf c 0 _ _)).symm
  exact congrArg₂ (· ⊗ₜ ·)
    (Stacks.AlgebraicGeometry.Scheme.pullbackFormsSectionsEquiv_one c.val.val.2.property f c.val.val.1.property
        c.val.property).symm
    ((Stacks.AlgebraicGeometry.Scheme.Hom.detNLSectionsEquiv_deltaNL f hf c.val)).symm

/-- The glued maps satisfy condition (0H9D): `c^{q+p}(ω ∧ η) = ω ∧ c^p(η)`. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.chartGarelMaps_isMultiplicative : ((Stacks.AlgebraicGeometry.Scheme.Hom.chartGarelMaps f hf)).IsMultiplicative := by
  refine Stacks.AlgebraicGeometry.Scheme.Hom.GarelMaps.isMultiplicative_of_isBasis _
    ((Stacks.AlgebraicGeometry.Scheme.Hom.chartIndex f).isBasis_of_refines (Stacks.AlgebraicGeometry.Scheme.Hom.ChartPresented f)
      (fun c _ hy => (Stacks.AlgebraicGeometry.Scheme.Hom.exists_refines_chartPresented f hf c hy)) (fun c => c.val.val.2.val)
          (fun _ => rfl))
    (fun _ _ => Set.univ) (fun _ _ _ => Submodule.span_univ) ?_
  rintro q p _ ⟨c, rfl⟩ ω - η
  refine ((Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv f hf c (q + p))).injective ?_
  refine (congrArg (fun y => (Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv f hf c (q + p)
    (((Stacks.AlgebraicGeometry.Scheme.Hom.chartGarelMaps f hf (q + p))).val.app (op c.val.val.2.val) y)))
    (Stacks.AlgebraicGeometry.Scheme.Hom.absoluteFormsAction_tmul f q p c.val.val.2.val ω η)).trans ?_
  refine ((Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv_chartGarelMaps_app f hf (q + p) c _)).trans ?_
  refine (congrArg ((Stacks.AlgebraicGeometry.Scheme.Hom.chartGarelMap f hf c (q + p)))
    (?e₁ : _ = Stacks.exteriorPower.wedgeMul (R := Γ(Y, c.val.val.2.val)) q p
      (Stacks.AlgebraicGeometry.Scheme.absoluteFormsSectionsEquiv Y c.val.val.2.property q
        (((Stacks.AlgebraicGeometry.Scheme.Hom.absoluteFormsMap f q)).val.app (op c.val.val.2.val) ω))
      (Stacks.AlgebraicGeometry.Scheme.absoluteFormsSectionsEquiv Y c.val.val.2.property p η))).trans ?_
  case e₁ => exact Stacks.AlgebraicGeometry.Scheme.absoluteFormsSectionsEquiv_mul Y c.val.val.2.property q p _ η
  refine (congrArg (fun y => (Stacks.AlgebraicGeometry.Scheme.Hom.chartGarelMap f hf c (q + p)
    (Stacks.exteriorPower.wedgeMul (R := Γ(Y, c.val.val.2.val)) q p y
      (Stacks.AlgebraicGeometry.Scheme.absoluteFormsSectionsEquiv Y c.val.val.2.property p η))))
    (?e₂ : _ = (let := Stacks.AlgebraicGeometry.Scheme.Hom.chartAlgebra f c.val.property
      exteriorPower.map q
          (KaehlerDifferential.mapBaseChange ℤ Γ(X, c.val.val.1.val) Γ(Y, c.val.val.2.val))
        (Stacks.AlgebraicGeometry.Scheme.pullbackFormsSectionsEquiv c.val.val.2.property f c.val.val.1.property
            c.val.property q ω)))).trans ?_
  case e₂ =>
    exact Stacks.AlgebraicGeometry.Scheme.absoluteFormsSectionsEquiv_absoluteFormsMap c.val.val.2.property f
      c.val.val.1.property c.val.property q ω
  refine ((Stacks.AlgebraicGeometry.Scheme.Hom.chartGarelMap_wedge f hf c q p _ _)).trans ?_
  refine Eq.trans ?_ ((Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv_twistedPullbackFormsMul f hf c q p ω _)).symm
  exact congrArg _ ((Stacks.AlgebraicGeometry.Scheme.Hom.chartTwistedEquiv_chartGarelMaps_app f hf p c η)).symm

end ChartMaps

end AlgebraicGeometry.Scheme.Hom

end
