module

public import StacksFrontier.RingTheory.FormsTrace.ExistenceAlgebra
public import StacksFrontier.RingTheory.FormsTrace.ExistenceTransport
public import StacksFrontier.AlgebraicGeometry.DeRham.Comparison.Existence
public import StacksFrontier.AlgebraicGeometry.TateMap.TateMap
public import StacksFrontier.RingTheory.TraceElement.FiniteFlat
public import StacksFrontier.AlgebraicGeometry.ModuleLimits.EventualMapEq

/-!
# Existence of trace maps on forms, Noetherian case

Let `A → B` be a finite syntomic ring map with `A` Noetherian (so `B` is finite projective over
`A`). The proof of Stacks, Lemma 0FLB constructs maps `Θ^p : Ω^p_B → Ω^p_A` satisfying condition
(1) of that lemma from

* the canonical maps `c^p : Ω^p_B → Ω^p_A ⊗_A det(NL_{B/A})` of Lemma 0FLA, which carry a pulled
  back form `ω` to `ω ⊗ δ(NL_{B/A})`;
* the Tate map `det(NL_{B/A}) ≅ ω_{B/A}` of Proposition 0FKD, carrying `δ(NL_{B/A})` to the
  trace element `τ_{B/A}`;
* the identification `ω_{B/A} = Hom_A(B, A)` of a finite flat algebra, under which `τ_{B/A}` is
  `Trace_{B/A}` (Tag 0BT8).

All three exist in the library at the level of sheaves on schemes; this file reads them on an
affine chart `(U, V)` of a locally quasi-finite syntomic morphism `f : Y ⟶ X`, assembles them
with `Stacks.FormsTrace.exists_isFormsTrace_of_twisted`, and applies the result to
`Spec B → Spec A` and the chart `(⊤, ⊤)`, transporting along `Γ(Spec R, ⊤) ≅ R`.

## Main definitions

* `Stacks.FormsTrace.twistedChartMap`: the maps of Lemma 0FLA on an affine chart, as maps
  `Ω^p_B → ⋀^p_B(B ⊗_A Ω_A) ⊗_B det(NL_{B/A})`.

## Main results

* `Stacks.FormsTrace.twistedChartMap_pullback`: they carry a pulled back form `ω` to
  `ω ⊗ δ(NL_{B/A})`.
* `Stacks.FormsTrace.chartValue_tateIso_deltaNL`: the Tate map on an affine chart carries
  `δ(NL_{B/A})` to the trace element.
* `Stacks.FormsTrace.exists_tate_affineChart`: the Tate map on an affine chart, followed by
  `ω_{B/A} = Hom_A(B, A)`, carries `δ(NL_{B/A})` to `Trace_{B/A}`.
* `Stacks.FormsTrace.exists_isFormsTrace_affineChart`: condition (1) of Lemma 0FLB on a finite
  projective affine chart.
* `Stacks.FormsTrace.exists_isFormsTrace_of_isNoetherianRing`: condition (1) of Lemma 0FLB can be
  satisfied for every finite syntomic `A → B` with `A` Noetherian.

## References

* [Stacks Project, Tag 0FLB](https://stacks.math.columbia.edu/tag/0FLB)
* [Stacks Project, Tag 0FLA](https://stacks.math.columbia.edu/tag/0FLA)
* [Stacks Project, Tag 0FKD](https://stacks.math.columbia.edu/tag/0FKD)
* [Stacks Project, Tag 0BT8](https://stacks.math.columbia.edu/tag/0BT8)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped TensorProduct

universe u

namespace Stacks.FormsTrace

section Chart

variable {X Y : Scheme.{u}} (f : Y ⟶ X) (U : X.affineOpens) (V : Y.affineOpens)
  (hVU : V.val ≤ f ⁻¹ᵁ U.val)

attribute [local instance] AlgebraicGeometry.Scheme.Hom.isQuasicoherent_relativeDifferentialForms

/-- `Scheme.Modules.sectionsLinearMap` form of `Scheme.Hom.GarelMaps.app_absoluteFormsMap`:
maps satisfying (0H9C) and (0H9D) carry the image of a pulled back form `ζ` to `ζ ⊗ δ`. -/
theorem sectionsLinearMap_garelMaps_absoluteFormsMap {L : Y.Modules} {δ : Γ(L, ⊤)}
    {c : (AlgebraicGeometry.Scheme.Hom.GarelMaps f L)}
    (hn : c.IsNormalized δ) (hm : c.IsMultiplicative) (p : ℕ) (W : Y.Opens)
    (ζ : Γ((AlgebraicGeometry.Scheme.Hom.pullbackForms f p), W)) :
    AlgebraicGeometry.Scheme.Modules.sectionsLinearMap (c p) W (((AlgebraicGeometry.Scheme.Hom.absoluteFormsMap f p)).val.app (op W) ζ) =
      (AlgebraicGeometry.Scheme.Hom.twistedPullbackFormsTmul f L p W ζ (L.val.map (homOfLE le_top).op δ)) :=
  AlgebraicGeometry.Scheme.Hom.GarelMaps.app_absoluteFormsMap hn hm p W ζ

/-- The chart `(U, V)` of `f`, as an element of the chart index of `f`. -/
abbrev affineChart : (AlgebraicGeometry.Scheme.Hom.chartIndex f).ι := ⟨(U, V), hVU⟩

/-- **The maps of Lemma 0FLA on an affine chart**: for a locally quasi-finite syntomic
`f : Y ⟶ X` and affine opens `V ⊆ f⁻¹(U)`, with `A = Γ(X, U)` and `B = Γ(Y, V)`, the sections
over `V` of the glued maps `Scheme.Hom.chartGarelMaps`, read as `B`-linear maps
`Ω^p_B → ⋀^p_B(B ⊗_A Ω_A) ⊗_B det(NL_{B/A})`. -/
def twistedChartMap (hf : AlgebraicGeometry.Syntomic f) [LocallyQuasiFinite f] (p : ℕ) :=
  letI := (f.appLE U V hVU).hom.toAlgebra
  (TensorProduct.congr (AlgebraicGeometry.Scheme.pullbackFormsSectionsEquiv V.property f U.property hVU p)
      ((AlgebraicGeometry.Scheme.Hom.detNLSectionsEquiv f hf (affineChart f U V hVU)))).toLinearMap ∘ₗ
    ((AlgebraicGeometry.Scheme.Hom.twistedSectionsEquiv f V.property ((AlgebraicGeometry.Scheme.Hom.detNL f hf)) p)).toLinearMap ∘ₗ
      AlgebraicGeometry.Scheme.Modules.sectionsLinearMap ((AlgebraicGeometry.Scheme.Hom.chartGarelMaps f hf p)) V.val ∘ₗ
    (AlgebraicGeometry.Scheme.absoluteFormsSectionsEquiv Y V.property p).symm.toLinearMap

/-- `twistedChartMap` carries the image of a pulled back form `ζ` to `ζ ⊗ δ(NL_{B/A})`, read
through `Γ(f^*Ω^p_{X/ℤ}, V) ≃ ⋀^p_B(B ⊗_A Ω_A)`. -/
theorem twistedChartMap_pullback (hf : AlgebraicGeometry.Syntomic f) [LocallyQuasiFinite f] (p : ℕ)
    (ζ : Γ((AlgebraicGeometry.Scheme.Hom.pullbackForms f p), V.val)) :
    letI := (f.appLE U V hVU).hom.toAlgebra
    twistedChartMap f U V hVU hf p
        (exteriorPower.map p (KaehlerDifferential.mapBaseChange ℤ Γ(X, U.val) Γ(Y, V.val))
          (AlgebraicGeometry.Scheme.pullbackFormsSectionsEquiv V.property f U.property hVU p ζ)) =
      AlgebraicGeometry.Scheme.pullbackFormsSectionsEquiv V.property f U.property hVU p ζ ⊗ₜ
        (AlgebraicGeometry.Scheme.Hom.deltaNLChart f) hf (affineChart f U V hVU) := by
  have hA := (LinearEquiv.symm_apply_eq _).mpr
      (AlgebraicGeometry.Scheme.absoluteFormsSectionsEquiv_absoluteFormsMap V.property f U.property hVU p ζ).symm
  have hB := sectionsLinearMap_garelMaps_absoluteFormsMap f ((AlgebraicGeometry.Scheme.Hom.chartGarelMaps_isNormalized f hf))
    ((AlgebraicGeometry.Scheme.Hom.chartGarelMaps_isMultiplicative f hf)) p V.val ζ
  have hC := (congrArg ((AlgebraicGeometry.Scheme.Hom.twistedSectionsEquiv f V.property ((AlgebraicGeometry.Scheme.Hom.detNL f hf)) p))
    ((AlgebraicGeometry.Scheme.Hom.twistedSectionsEquiv_symm_tmul f V.property ((AlgebraicGeometry.Scheme.Hom.detNL f hf)) p ζ
      (((AlgebraicGeometry.Scheme.Hom.detNL f hf)).val.map (homOfLE le_top).op ((AlgebraicGeometry.Scheme.Hom.deltaNL f hf))))).symm).trans
    (((AlgebraicGeometry.Scheme.Hom.twistedSectionsEquiv f V.property ((AlgebraicGeometry.Scheme.Hom.detNL f hf)) p)).apply_symm_apply _)
  have hD :=
    (TensorProduct.congr_tmul (AlgebraicGeometry.Scheme.pullbackFormsSectionsEquiv V.property f U.property hVU p)
      ((AlgebraicGeometry.Scheme.Hom.detNLSectionsEquiv f hf (affineChart f U V hVU))) ζ
      (((AlgebraicGeometry.Scheme.Hom.detNL f hf)).val.map (homOfLE le_top).op ((AlgebraicGeometry.Scheme.Hom.deltaNL f hf)))).trans
    (congrArg (AlgebraicGeometry.Scheme.pullbackFormsSectionsEquiv V.property f U.property hVU p ζ ⊗ₜ ·)
      ((AlgebraicGeometry.Scheme.Hom.detNLSectionsEquiv_deltaNL f hf (affineChart f U V hVU))))
  simp only [twistedChartMap, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap]
  simp only [hA, hB, hC, hD]

end Chart

section Tate

open AlgebraicGeometry.TateMap

variable {X Y : Scheme.{u}} [IsLocallyNoetherian X] (f : Y ⟶ X) (hf : IsQuasiFiniteSyntomic f)
  (U : X.affineOpens) (V : Y.affineOpens) (hVU : V.val ≤ f ⁻¹ᵁ U.val)

/-- **The Tate map on an affine chart carries `δ(NL_{B/A})` to `τ_{B/A}`**: the chart value
of `AlgebraicGeometry.TateMap.tateIso` (Proposition 0FKD) on `(U, V)`, for any finite-open
factorization computing `ω_{B/A}`, carries `δ(NL_{B/A})` to the trace element. -/
theorem chartValue_tateIso_deltaNL
    (F : letI : Algebra Γ(X, U.val) Γ(Y, V.val) := (f.appLE U.val V.val hVU).hom.toAlgebra
      Stacks.Discriminant.FiniteOpenFactorization.{u, u, u} Γ(X, U.val) Γ(Y, V.val)) :
    letI : Algebra Γ(X, U.val) Γ(Y, V.val) := (f.appLE U.val V.val hVU).hom.toAlgebra
    haveI := AlgebraicGeometry.algebra_syntomic_appLE hf.2 U V hVU
    haveI := AlgebraicGeometry.quasiFinite_appLE hf.1 U V hVU
    haveI : IsNoetherianRing Γ(X, U.val) := IsLocallyNoetherian.component_noetherian U
    haveI : Module.Flat Γ(X, U.val) Γ(Y, V.val) :=
      haveI : Flat f := AlgebraicGeometry.flat hf.2
      RingHom.flat_algebraMap_iff.mp (f.flat_appLE U.property V.property hVU)
    haveI : Module.FinitePresentation Γ(X, U.val) F.middle :=
      Module.finitePresentation_of_finite _ _
    chartValue (tateIso f hf) U V hVU F (Stacks.TateMap.deltaNL Γ(X, U.val) Γ(Y, V.val)) =
      Stacks.Discriminant.dualizingModule.traceCandidate F := by
  let : Algebra Γ(X, U.val) Γ(Y, V.val) := (f.appLE U.val V.val hVU).hom.toAlgebra
  have := AlgebraicGeometry.algebra_syntomic_appLE hf.2 U V hVU
  have := AlgebraicGeometry.quasiFinite_appLE hf.1 U V hVU
  have := isLocallyNoetherian_source f hf
  have := hf.1
  have : Flat f := AlgebraicGeometry.flat hf.2
  have h1 := (LinearEquiv.symm_apply_eq _).mpr (detNLChartEquiv_deltaNL f hf U V hVU).symm
  have h2 := Stacks.AlgebraicGeometry.ModuleLimits.Hom_app_presheaf_map (tateIso f hf).hom
    (le_top : V.val ≤ ⊤) (deltaNL f hf)
  simp only [chartValue, LinearEquiv.trans_apply, AlgebraicGeometry.sectionsLinearEquiv_of_iso_apply]
  rw [h1, ← h2, tateIso_deltaNL f hf]
  exact Stacks.Discriminant.localEquiv_relativeTraceSection (omegaData f hf) U V hVU F

attribute [local instance] Stacks.Discriminant.algebraDualModule

include hf in
/-- **The Tate map on an affine chart, followed by `ω_{B/A} = Hom_A(B, A)`**: for a finite
projective affine chart `(U, V)` of a locally quasi-finite syntomic `f : Y ⟶ X` with `X` locally
Noetherian, `A = Γ(X, U)`, `B = Γ(Y, V)`, there is a `B`-linear map
`u : det(NL_{B/A}) → Hom_A(B, A)` (for `(b · φ)(x) = φ(bx)`) carrying `δ(NL_{B/A})` to
`Trace_{B/A}`: the chart value of the Tate map of Proposition 0FKD with `ω_{B/A}` computed by
`A → B → B`, followed by evaluation; `τ_{B/A}` is `Trace_{B/A}` by Tag 0BT8. -/
theorem exists_tate_affineChart :
    letI : Algebra Γ(X, U.val) Γ(Y, V.val) := (f.appLE U.val V.val hVU).hom.toAlgebra
    haveI := hf.1
    ∀ [Module.Finite Γ(X, U.val) Γ(Y, V.val)] [Module.Projective Γ(X, U.val) Γ(Y, V.val)],
      ∃ u : (AlgebraicGeometry.Scheme.Hom.detNLChart f hf.2 (affineChart f U V hVU)) →ₗ[Γ(Y, V.val)]
          Module.Dual Γ(X, U.val) Γ(Y, V.val),
        u ((AlgebraicGeometry.Scheme.Hom.deltaNLChart f hf.2 (affineChart f U V hVU))) = trace Γ(X, U.val) Γ(Y, V.val) := by
  let : Algebra Γ(X, U.val) Γ(Y, V.val) := (f.appLE U.val V.val hVU).hom.toAlgebra
  have := hf.1
  intro _ _
  have := AlgebraicGeometry.algebra_syntomic_appLE hf.2 U V hVU
  have := AlgebraicGeometry.quasiFinite_appLE hf.1 U V hVU
  have : IsNoetherianRing Γ(X, U.val) := IsLocallyNoetherian.component_noetherian U
  have : IsNoetherianRing Γ(Y, V.val) :=
    have := isLocallyNoetherian_source f hf
    IsLocallyNoetherian.component_noetherian V
  have : Module.FinitePresentation Γ(X, U.val) Γ(Y, V.val) :=
    Module.finitePresentation_of_finite _ _
  have hT := chartValue_tateIso_deltaNL f hf U V hVU
    (Stacks.Discriminant.selfFactorization Γ(X, U.val) Γ(Y, V.val))
  have hτ := (Stacks.Discriminant.isTraceElement_iff_eq_traceCandidate
    (Stacks.Discriminant.selfFactorization Γ(X, U.val) Γ(Y, V.val)) _).mp
    (Stacks.Discriminant.isTraceElement_finiteFlatTraceElement.{u, u, u, u, u}
      Γ(X, U.val) Γ(Y, V.val))
  refine ⟨(Stacks.Discriminant.selfFactorizationDualEquiv (A := Γ(X, U.val))
      (B := Γ(Y, V.val))).toLinearMap ∘ₗ
      (chartValue (tateIso f hf) U V hVU
        (Stacks.Discriminant.selfFactorization Γ(X, U.val) Γ(Y, V.val))).toLinearMap ∘ₗ
      detNLToTate Γ(X, U.val) Γ(Y, V.val), ?_⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
    detNLToTate_deltaNL, hT, ← hτ]
  exact selfFactorizationDualEquiv_finiteFlatTraceElement_eq_trace Γ(X, U.val) Γ(Y, V.val)

include hf in
/-- **Condition (1) of Lemma 0FLB on a finite projective affine chart.** Let `f : Y ⟶ X` be
locally quasi-finite syntomic with `X` locally Noetherian, and `(U, V)` an affine chart with
`B = Γ(Y, V)` finite projective over `A = Γ(X, U)`. Then there are maps `Θ^p : Ω^p_B → Ω^p_A`
satisfying condition (1) of Lemma 0FLB: they are built from the maps of Lemma 0FLA on the chart,
the Tate map of Proposition 0FKD on the chart and `ω_{B/A} = Hom_A(B, A)` (Tag 0BT8). -/
theorem exists_isFormsTrace_affineChart :
    letI : Algebra Γ(X, U.val) Γ(Y, V.val) := (f.appLE U.val V.val hVU).hom.toAlgebra
    ∀ [Module.Finite Γ(X, U.val) Γ(Y, V.val)] [Module.Projective Γ(X, U.val) Γ(Y, V.val)],
      ∃ Θ : ∀ p : ℕ, ⋀[Γ(Y, V.val)]^p Ω[Γ(Y, V.val)⁄ℤ] →ₗ[Γ(X, U.val)] ⋀[Γ(X, U.val)]^p Ω[Γ(X,
          U.val)⁄ℤ],
        IsFormsTrace Γ(X, U.val) Γ(Y, V.val) Θ := by
  intro _ _
  have := hf.1
  obtain ⟨u, hu⟩ := exists_tate_affineChart f hf U V hVU
  exact @exists_isFormsTrace_of_twisted _ _ _ _ (f.appLE U.val V.val hVU).hom.toAlgebra _ _ _ _ _
    (twistedChartMap f U V hVU hf.2) ((AlgebraicGeometry.Scheme.Hom.deltaNLChart f hf.2 (affineChart f U V hVU))) _
    (fun p => AlgebraicGeometry.Scheme.pullbackFormsSectionsEquiv V.property f U.property hVU p)
    (fun p => (AlgebraicGeometry.Scheme.pullbackFormsSectionsEquiv V.property f U.property hVU p).surjective)
    (twistedChartMap_pullback f U V hVU hf.2) u hu

end Tate

/-- **Condition (1) of Stacks, Lemma 0FLB can be satisfied, Noetherian case.** For a finite
syntomic ring map `A → B` with `A` Noetherian (`B` finite projective over `A`) there are
`A`-linear maps `Θ^p : Ω^p_B → Ω^p_A` with `Θ^p(b · ω) = Trace_{B/A}(b) · ω` for `b ∈ B` and every
form `ω` of `A`. They are read off `Spec B → Spec A` on the chart `(⊤, ⊤)`
(`Stacks.FormsTrace.exists_isFormsTrace_affineChart`) and transported along
`Γ(Spec R, ⊤) ≅ R`. -/
theorem exists_isFormsTrace_of_isNoetherianRing (A B : Type u) [CommRing A] [CommRing B]
    [Algebra A B] [IsNoetherianRing A] [Module.Finite A B] [Module.Projective A B]
    [Algebra.Syntomic A B] :
    ∃ Θ : ∀ p : ℕ, ⋀[B]^p Ω[B⁄ℤ] →ₗ[A] ⋀[A]^p Ω[A⁄ℤ], IsFormsTrace A B Θ := by
  have hf := AlgebraicGeometry.TateMap.isQuasiFiniteSyntomic_specMap A B
  set f : Spec (.of B) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (algebraMap A B))
  let U : (Spec (.of A)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let V : (Spec (.of B)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  have hVU : V.val ≤ f ⁻¹ᵁ U.val := fun _ _ => trivial
  let eA : A ≃+* Γ(Spec (.of A), U.val) :=
    (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv.symm
  let eB : B ≃+* Γ(Spec (.of B), V.val) :=
    (Scheme.ΓSpecIso (.of B)).commRingCatIsoToRingEquiv.symm
  have h : ∀ a, eB (algebraMap A B a) = (f.appLE U.val V.val hVU).hom (eA a) := fun a => by
    rw [show f.appLE U.val V.val hVU = f.appTop from f.appLE_eq_app]
    exact congrArg (fun g => g.hom a)
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap A B)))
  have hfin : let := (f.appLE U.val V.val hVU).hom.toAlgebra
      Module.Finite Γ(Spec (.of A), U.val) Γ(Spec (.of B), V.val) := by
    let := (f.appLE U.val V.val hVU).hom.toAlgebra
    exact Module.Finite.of_equiv_equiv eA eB (RingHom.ext fun a => (h a).symm)
  have hproj : let := (f.appLE U.val V.val hVU).hom.toAlgebra
      Module.Projective Γ(Spec (.of A), U.val) Γ(Spec (.of B), V.val) := by
    let := (f.appLE U.val V.val hVU).hom.toAlgebra
    have : Flat f := AlgebraicGeometry.flat hf.2
    have : Module.Flat Γ(Spec (.of A), U.val) Γ(Spec (.of B), V.val) :=
      RingHom.flat_algebraMap_iff.mp (f.flat_appLE U.property V.property hVU)
    have : IsNoetherianRing Γ(Spec (.of A), U.val) :=
      IsLocallyNoetherian.component_noetherian U
    have := hfin
    have : Module.FinitePresentation Γ(Spec (.of A), U.val) Γ(Spec (.of B), V.val) :=
      Module.finitePresentation_of_finite _ _
    exact Module.Flat.projective_of_finitePresentation
  exact @exists_isFormsTrace_of_ringEquiv _ _ _ _ _ _ _ _ _
    (f.appLE U.val V.val hVU).hom.toAlgebra eA eB h _ _ hfin hproj
    (@exists_isFormsTrace_affineChart _ _ _ f hf U V hVU hfin hproj)

end Stacks.FormsTrace

end
