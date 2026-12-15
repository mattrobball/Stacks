module

public import StacksFrontier.AlgebraicGeometry.Spaces.ProjectiveBundle.SectionConormalChartNaturality
public import StacksFrontier.AlgebraicGeometry.Spaces.ProjectiveBundle.SectionConormalSchemeBaseChange

/-!
# Base change of the identification of the section of `𝐏(ℰ)` at a point with the fibre section

Let `σ` be a section of `π : 𝐏(ℰ) ⟶ X`, `x : T ⟶ X` a scheme point and `h : T' ⟶ T` a morphism
of test objects.  At `x` the section `s_x` of `𝐏((x^*ℰ)_Zar) ⟶ T` is the section `k_x` of the
fibre `T ×_X 𝐏(ℰ)` of Stacks 084B followed by the identification of the fibre with
`𝐏((x^*ℰ)_Zar)`, and the conormal sheaves of `s_x` and `k_x` are identified accordingly
(`AlgebraicGeometry.Space.sectionPointConormalFibreIso`).  This file proves that the comparison of
fibres of Stacks 084B (3) is the base-change morphism of projective bundles under these
identifications, and deduces that the identifications of conormal sheaves at `x` and at `x ∘ h`
are intertwined by the base-change maps of conormal sheaves.

## Main results

* `AlgebraicGeometry.Space.fibreComparison_eq_projComparison`: the comparison of fibres is the
  comparison morphism of Stacks 084B (3).
* `AlgebraicGeometry.Space.toScheme_map_fibreComparison_comp_pointFibreProjectiveBundleIso`: the
  comparison of fibres is the base change of projective bundles.
* `AlgebraicGeometry.Space.sectionPointConormalFibreIso_baseChange`: the base change of the
  identification of conormal sheaves.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) (E : SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X))
  (hE : (Stacks.SheafOfModules.IsQuasicoherentOnSite E)) (hb : Stacks.AlgebraicGeometry.Space.SymmetricAlgebraBounded X E)
  {T T' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (x : yoneda.obj T ⟶ X.obj) (h : T' ⟶ T)

/-- **The comparison of fibres is the comparison morphism of Stacks 084B (3)**: both lie over
`h` and over the morphism of the fibres to `𝐏(ℰ)`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.fibreComparison_eq_projComparison :
    (Stacks.AlgebraicGeometry.Space.projectiveBundleSituation X E hE hb).relativeProjPoints.fibreComparison T x h =
      (Stacks.AlgebraicGeometry.Space.projectiveBundleSituation X E hE hb).quadrupleRestriction.projComparison
        (Stacks.AlgebraicGeometry.Space.projectiveBundleSituation X E hE hb).shrink.contains_relativeProj_pointAlgebra x h := by
  have hP := (Stacks.AlgebraicGeometry.Space.projectiveBundleSituation X E hE hb).isPullback_projComparison x h
  apply Yoneda.fullyFaithful.map_injective
  refine ((Stacks.AlgebraicGeometry.Space.projectiveBundleSituation X E hE hb).relativeProjPoints.isPullback T x).hom_ext ?_ ?_
  · exact (Stacks.AlgebraicGeometry.Space.RelativeProjPoints.map_fibreComparison_comp_fibreToSpace _ T x h).trans hP.2.1.symm
  · exact ((yoneda.map_comp _ _).symm.trans ((congrArg yoneda.map
      (Stacks.AlgebraicGeometry.Space.RelativeProjPoints.fibreComparison_comp_fibreHom _ T x h)).trans
        ((congrArg yoneda.map hP.1.w).symm))).trans (yoneda.map_comp _ _)

/-- **The comparison of fibres is the base-change morphism of projective bundles**, through the
identifications `pointFibreProjectiveBundleIso` of the fibres with `𝐏((x^*ℰ)_Zar)` and
`𝐏(((x ∘ h)^*ℰ)_Zar)`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.toScheme_map_fibreComparison_comp_pointFibreProjectiveBundleIso :
    haveI := Stacks.AlgebraicGeometry.Space.isQuasicoherent_pointZariskiModule X E hE T x
    haveI := Stacks.AlgebraicGeometry.Space.isQuasicoherent_pointZariskiModule X E hE T' (yoneda.map h ≫ x)
    (Stacks.AlgebraicGeometry.Space.pointFibreProjectiveBundleIso X E hE hb T' (yoneda.map h ≫ x)).hom ≫
        Stacks.RelativeProj.projectiveBundleBaseChange ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h)
          (Stacks.AlgebraicGeometry.Space.pointZariskiModule X E T x) (Stacks.AlgebraicGeometry.Space.pointZariskiModule X E T' (yoneda.map h ≫ x))
          (Stacks.AlgebraicGeometry.Space.pointZariskiModuleBaseChangeIso X E hE x h) =
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map
          ((Stacks.AlgebraicGeometry.Space.projectiveBundleSituation X E hE hb).relativeProjPoints.fibreComparison T x h) ≫
        (Stacks.AlgebraicGeometry.Space.pointFibreProjectiveBundleIso X E hE hb T x).hom := by
  have := Stacks.AlgebraicGeometry.Space.isQuasicoherent_pointZariskiModule X E hE T x
  have := Stacks.AlgebraicGeometry.Space.isQuasicoherent_pointZariskiModule X E hE T' (yoneda.map h ≫ x)
  have h1 := Stacks.AlgebraicGeometry.Space.situationProjectiveBundleIso_hom_comp_projectiveBundleBaseChange
    ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h) (Stacks.AlgebraicGeometry.Space.pointZariskiModule X E T x)
    (Stacks.AlgebraicGeometry.Space.pointZariskiModule X E T' (yoneda.map h ≫ x)) (Stacks.AlgebraicGeometry.Space.pointZariskiModuleBaseChangeIso X E hE x h)
  have h2 := Stacks.AlgebraicGeometry.Space.toScheme_map_projComparison_comp_pointProjIso X E hE hb x h
  rw [Stacks.AlgebraicGeometry.Space.fibreComparison_eq_projComparison]
  simp only [Stacks.AlgebraicGeometry.Space.pointFibreProjectiveBundleIso, Iso.trans_hom, Category.assoc, Stacks.AlgebraicGeometry.Space.pointProjIso] at h2 ⊢
  rw [h1]
  simp only [← Category.assoc]
  refine congrArg (· ≫ _) ?_
  simp only [Category.assoc]
  exact (Category.id_comp _).trans (h2.symm.trans (congrArg (_ ≫ ·) (Category.id_comp _).symm))

/-- The base-change maps of conormal sheaves of two stacked squares agree, read through
identifications `𝒞_τ ≅ 𝒞_σ` given by the base-change maps of squares with an identity edge
(`Stacks.Conormal.conormalBaseChangeMap_comp_unit_square` with the identifications named). -/
theorem _root_.Stacks.Conormal.conormalUnitSquareIso_baseChange {X X' P P' Q Q' : Scheme.{u}}
    (g : X' ⟶ X) {σ : X ⟶ P} {σ' : X' ⟶ P'} {τ : X ⟶ Q} {τ' : X' ⟶ Q'}
    [AlgebraicGeometry.IsImmersion σ] [AlgebraicGeometry.IsImmersion σ']
    [AlgebraicGeometry.IsImmersion τ] [AlgebraicGeometry.IsImmersion τ']
    {a : P ⟶ Q} {a' : P' ⟶ Q'} [IsIso a] [IsIso a'] {kp : P' ⟶ P} {kb : Q' ⟶ Q}
    (S : σ ≫ a = 𝟙 X ≫ τ) (S' : σ' ≫ a' = 𝟙 X' ≫ τ') (cb : τ' ≫ kb = g ≫ τ)
    (c : σ' ≫ kp = g ≫ σ) (hk : a' ≫ kb = kp ≫ a) :
    Stacks.Conormal.conormalBaseChangeMap cb ≫ (Stacks.Conormal.conormalUnitSquareIso S').hom =
      (Scheme.Modules.pullback g).map (Stacks.Conormal.conormalUnitSquareIso S).hom ≫
        Stacks.Conormal.conormalBaseChangeMap c :=
  (Stacks.Conormal.conormalBaseChangeMap_comp_unit_square g S S' cb c hk).trans
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) ((Scheme.Modules.pullback g).map_comp _ _).symm))

variable (σ : X ⟶ Stacks.AlgebraicGeometry.Space.relativeProjSymmetricAlgebra X E hE hb)
  (hσ : σ ≫ Stacks.AlgebraicGeometry.Space.projectiveBundleπ X E hE hb = 𝟙 X)

/-- The section of the fibre is compatible with the comparison of fibres, on schemes. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.toScheme_map_sectionFibreLift_comp_fibreComparison :
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (Stacks.AlgebraicGeometry.Space.sectionFibreLift X E hE hb σ hσ T' (yoneda.map h ≫ x)) ≫
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map
          ((Stacks.AlgebraicGeometry.Space.projectiveBundleSituation X E hE hb).relativeProjPoints.fibreComparison T x h) =
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h ≫
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (Stacks.AlgebraicGeometry.Space.sectionFibreLift X E hE hb σ hσ T x) :=
  ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map_comp _ _).symm.trans
    ((congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map
      (Stacks.AlgebraicGeometry.Space.sectionFibreLift_comp_fibreComparison X E hE hb σ hσ h x)).trans
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map_comp _ _))

/-- `AlgebraicGeometry.Space.sectionPointConormalFibreIso` is the identification of conormal
sheaves of its unit square, at the spelling of the statements.

Read off the definition, the objects of that square spell the containment proof of the base of
the site by an auxiliary theorem (`pointFibreProjectiveBundleIso._proof_1`), while every statement
spells it `(projectiveBundleSituation X E hE hb).containsBase`; the kernel compares the two
spellings under the projection `RelativeProjPoints.fibre` by evaluating the fibre. Rewriting with
this lemma compares them once. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.sectionPointConormalFibreIso_eq :
    haveI := Stacks.AlgebraicGeometry.Space.isQuasicoherent_pointZariskiModule X E hE T x
    haveI := Stacks.RelativeProj.isClosedImmersion_of_section_projectiveBundleToBase _ _
      (Stacks.AlgebraicGeometry.Space.sectionPointBundleSection X E hE hb σ hσ T x).val
      (Stacks.AlgebraicGeometry.Space.sectionPointBundleSection X E hE hb σ hσ T x).property
    haveI := Stacks.AlgebraicGeometry.Space.isClosedImmersion_sectionFibreLift X E hE hb σ hσ T x
    Stacks.AlgebraicGeometry.Space.sectionPointConormalFibreIso X E hE hb σ hσ T x =
      Stacks.Conormal.conormalUnitSquareIso (a := (Stacks.AlgebraicGeometry.Space.pointFibreProjectiveBundleIso X E hE hb T x).hom)
        ((Stacks.AlgebraicGeometry.Space.sectionPointBundleSection_eq X E hE hb σ hσ T x).symm.trans (Category.id_comp _).symm) :=
  rfl

/-- **The identifications of the conormal sheaves of `s_x` and `k_x` are compatible with base
change**: along `h`, the base-change maps of conormal sheaves of the squares of sections
`s_{x ∘ h}, s_x` and `k_{x ∘ h}, k_x` intertwine `sectionPointConormalFibreIso` at `x` and at
`x ∘ h`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.sectionPointConormalFibreIso_baseChange :
    haveI := Stacks.AlgebraicGeometry.Space.isQuasicoherent_pointZariskiModule X E hE T x
    haveI := Stacks.AlgebraicGeometry.Space.isQuasicoherent_pointZariskiModule X E hE T' (yoneda.map h ≫ x)
    haveI := Stacks.RelativeProj.isClosedImmersion_of_section_projectiveBundleToBase _ _
      (Stacks.AlgebraicGeometry.Space.sectionPointBundleSection X E hE hb σ hσ T x).val
      (Stacks.AlgebraicGeometry.Space.sectionPointBundleSection X E hE hb σ hσ T x).property
    haveI := Stacks.RelativeProj.isClosedImmersion_of_section_projectiveBundleToBase _ _
      (Stacks.AlgebraicGeometry.Space.sectionPointBundleSection X E hE hb σ hσ T' (yoneda.map h ≫ x)).val
      (Stacks.AlgebraicGeometry.Space.sectionPointBundleSection X E hE hb σ hσ T' (yoneda.map h ≫ x)).property
    haveI := Stacks.AlgebraicGeometry.Space.isClosedImmersion_sectionFibreLift X E hE hb σ hσ T x
    haveI := Stacks.AlgebraicGeometry.Space.isClosedImmersion_sectionFibreLift X E hE hb σ hσ T' (yoneda.map h ≫ x)
    Stacks.Conormal.conormalBaseChangeMap
        (Stacks.AlgebraicGeometry.Space.sectionPointBundleSection_baseChange X E hE hb σ hσ x h) ≫
        (Stacks.AlgebraicGeometry.Space.sectionPointConormalFibreIso X E hE hb σ hσ T' (yoneda.map h ≫ x)).hom =
      (Scheme.Modules.pullback ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h)).map
          (Stacks.AlgebraicGeometry.Space.sectionPointConormalFibreIso X E hE hb σ hσ T x).hom ≫
        Stacks.Conormal.conormalBaseChangeMap
          (Stacks.AlgebraicGeometry.Space.toScheme_map_sectionFibreLift_comp_fibreComparison X E hE hb x h σ hσ) := by
  have := Stacks.AlgebraicGeometry.Space.isQuasicoherent_pointZariskiModule X E hE T x
  have := Stacks.AlgebraicGeometry.Space.isQuasicoherent_pointZariskiModule X E hE T' (yoneda.map h ≫ x)
  have := Stacks.RelativeProj.isClosedImmersion_of_section_projectiveBundleToBase _ _
    (Stacks.AlgebraicGeometry.Space.sectionPointBundleSection X E hE hb σ hσ T x).val
    (Stacks.AlgebraicGeometry.Space.sectionPointBundleSection X E hE hb σ hσ T x).property
  have := Stacks.RelativeProj.isClosedImmersion_of_section_projectiveBundleToBase _ _
    (Stacks.AlgebraicGeometry.Space.sectionPointBundleSection X E hE hb σ hσ T' (yoneda.map h ≫ x)).val
    (Stacks.AlgebraicGeometry.Space.sectionPointBundleSection X E hE hb σ hσ T' (yoneda.map h ≫ x)).property
  have := Stacks.AlgebraicGeometry.Space.isClosedImmersion_sectionFibreLift X E hE hb σ hσ T x
  have := Stacks.AlgebraicGeometry.Space.isClosedImmersion_sectionFibreLift X E hE hb σ hσ T' (yoneda.map h ≫ x)
  rw [Stacks.AlgebraicGeometry.Space.sectionPointConormalFibreIso_eq, Stacks.AlgebraicGeometry.Space.sectionPointConormalFibreIso_eq]
  exact Stacks.Conormal.conormalUnitSquareIso_baseChange _ _ _ _ _
    (Stacks.AlgebraicGeometry.Space.toScheme_map_fibreComparison_comp_pointFibreProjectiveBundleIso X E hE hb x h)

end AlgebraicGeometry.Space

end
