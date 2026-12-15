module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-!
# The locally closed subscheme cut out by two ideals

For a scheme `X` and ideals `I, J` of its global sections, `V(I) ∩ D(J)` carries a natural
structure of locally closed subscheme: the open subscheme over `D(J) = ⋃_{f ∈ J} D(f)` of the
closed subscheme cut out by `I`. When `X` is affine, a morphism `g : T ⟶ X` from an affine
scheme factors through it exactly when `I` maps to zero and `J` generates the unit ideal in
`Γ(T, 𝒪_T)`.

## Main definitions

* `AlgebraicGeometry.Scheme.idealBasicOpen J` is the open `D(J)` of `X`.
* `AlgebraicGeometry.Scheme.cutOut I J` and `AlgebraicGeometry.Scheme.cutOutι I J` are the
  locally closed subscheme `V(I) ∩ D(J)` and its inclusion into `X`.

## Main results

* `AlgebraicGeometry.Scheme.exists_comp_cutOutι_iff_of_isAffine`: the factorization criterion
  over an affine scheme.
* `AlgebraicGeometry.Scheme.isClosedImmersion_cutOutι_top`: for `J = ⊤` the inclusion is a
  closed immersion.
* `AlgebraicGeometry.Scheme.locallyOfFinitePresentation_cutOutι` and
  `AlgebraicGeometry.Scheme.quasiCompact_cutOutι`: for finitely generated ideals over an affine
  scheme the inclusion is locally of finite presentation and quasi-compact.
-/

namespace Stacks
@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme
open scoped _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

variable {X : AlgebraicGeometry.Scheme.{u}}

/-- The open `D(J) = ⋃_{f ∈ J} D(f)` of a scheme `X`, for an ideal `J` of `Γ(X, 𝒪_X)`: the
complement of the zero locus of `J`. -/
def idealBasicOpen (J : Ideal Γ(X, ⊤)) : X.Opens :=
  ⟨(X.zeroLocus (U := ⊤) (J : Set Γ(X, ⊤)))ᶜ, (X.zeroLocus_isClosed _).isOpen_compl⟩

/-- A point lies in `D(J)` exactly when it lies in `D(f)` for some `f ∈ J`. -/
theorem mem_idealBasicOpen {J : Ideal Γ(X, ⊤)} {x : X} :
    x ∈ (AlgebraicGeometry.Scheme.idealBasicOpen (X := X) J) ↔ ∃ f ∈ J, x ∈ X.basicOpen f := by
  change x ∈ (X.zeroLocus (U := ⊤) (J : Set Γ(X, ⊤)))ᶜ ↔ _
  rw [Set.mem_compl_iff, AlgebraicGeometry.Scheme.mem_zeroLocus_iff]
  push Not
  rfl

/-- `D(⊤)` is the whole scheme. -/
theorem idealBasicOpen_top : (AlgebraicGeometry.Scheme.idealBasicOpen (X := X) (⊤ : Ideal Γ(X, ⊤))) = ⊤ := by
  ext x
  simp only [Opens.coe_top, Set.mem_univ, iff_true, SetLike.mem_coe]
  exact mem_idealBasicOpen.2 ⟨1, Submodule.mem_top, by simp⟩

/-- On an affine scheme, the ideal sheaves of two ideals of global sections compare as the
ideals do. -/
theorem ofIdealTop_le_ofIdealTop_iff [AlgebraicGeometry.IsAffine X] (I K : Ideal Γ(X, ⊤)) :
    AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop I ≤ AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop K ↔ I ≤ K := by
  simpa using map_le_map_iff (AlgebraicGeometry.Scheme.IdealSheafData.equivOfIsAffine (X := X)).symm (a := I) (b := K)

variable (I J : Ideal Γ(X, ⊤))

/-- The locally closed subscheme `V(I) ∩ D(J)` of `X`: the open subscheme over `D(J)` of the
closed subscheme cut out by `I`. -/
noncomputable abbrev cutOut : AlgebraicGeometry.Scheme.{u} :=
  (AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop I).subschemeι ⁻¹ᵁ (AlgebraicGeometry.Scheme.idealBasicOpen (X := X)) J

/-- The inclusion of `V(I) ∩ D(J)` into `X`. -/
noncomputable def cutOutι : cutOut I J ⟶ X :=
  AlgebraicGeometry.Scheme.Opens.ι _ ≫ (AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop I).subschemeι

/-- The inclusion of `V(I) ∩ D(J)` is an immersion. -/
instance : AlgebraicGeometry.IsImmersion (cutOutι I J) := by
  unfold cutOutι; infer_instance

/-- The image of `V(I) ∩ D(J)` lies in `D(J)`. -/
theorem range_cutOutι_subset : Set.range (cutOutι I J).base ⊆ (AlgebraicGeometry.Scheme.idealBasicOpen (X := X) J) := by
  rintro _ ⟨x, rfl⟩
  exact x.property

/-- Over an affine `X`, a morphism `g` is a morphism into `V(I)` on the level of ideals iff `g`
kills `I` on global sections. -/
private theorem ker_subschemeι_le_ker_iff [AlgebraicGeometry.IsAffine X] {T : AlgebraicGeometry.Scheme.{u}} (g : T ⟶ X) :
    (AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop I).subschemeι.ker ≤ g.ker ↔
      I ≤ RingHom.ker g.appTop.hom := by
  rw [AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι, AlgebraicGeometry.Scheme.ker_of_isAffine]
  exact ofIdealTop_le_ofIdealTop_iff _ _

/-- Over an affine `X`, a morphism that factors through `V(I) ∩ D(J)` kills `I` on global
sections. -/
theorem le_ker_appTop_of_comp_cutOutι [AlgebraicGeometry.IsAffine X] {T : AlgebraicGeometry.Scheme.{u}} {g : T ⟶ X} {h : T ⟶ cutOut I J}
    (hg : h ≫ cutOutι I J = g) : I ≤ RingHom.ker g.appTop.hom := by
  refine (ker_subschemeι_le_ker_iff I g).1 ?_
  rw [← hg, cutOutι, ← Category.assoc]
  exact AlgebraicGeometry.Scheme.Hom.le_ker_comp _ _

/-- **Factorization through `V(I) ∩ D(J)`**, over an affine `X` and for an arbitrary source: a
morphism factors through the locally closed subscheme exactly when it kills `I` on global
sections and lands in `D(J)`. -/
theorem exists_comp_cutOutι_iff [AlgebraicGeometry.IsAffine X] {T : AlgebraicGeometry.Scheme.{u}} (g : T ⟶ X) :
    (∃ h, h ≫ cutOutι I J = g) ↔
      I ≤ RingHom.ker g.appTop.hom ∧ Set.range g.base ⊆ (AlgebraicGeometry.Scheme.idealBasicOpen (X := X) J) := by
  refine ⟨fun ⟨h, hg⟩ => ⟨le_ker_appTop_of_comp_cutOutι I J hg, ?_⟩, fun ⟨hI, hJ⟩ => ?_⟩
  · rintro _ ⟨t, rfl⟩
    rw [← hg]
    exact range_cutOutι_subset I J ⟨h.base t, rfl⟩
  · set C := AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop I
    set g' := AlgebraicGeometry.IsClosedImmersion.lift C.subschemeι g ((ker_subschemeι_le_ker_iff I g).2 hI)
    have hg' : g' ≫ C.subschemeι = g := AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
    have hrange : Set.range g'.base ⊆
        Set.range (AlgebraicGeometry.Scheme.Opens.ι (C.subschemeι ⁻¹ᵁ (AlgebraicGeometry.Scheme.idealBasicOpen (X := X)) J)).base := by
      rintro _ ⟨t, rfl⟩
      rw [AlgebraicGeometry.Scheme.Opens.range_ι]
      change C.subschemeι.base (g'.base t) ∈ (AlgebraicGeometry.Scheme.idealBasicOpen (X := X) J)
      rw [← AlgebraicGeometry.Scheme.Hom.comp_apply, hg']
      exact hJ ⟨t, rfl⟩
    refine ⟨AlgebraicGeometry.IsOpenImmersion.lift _ g' hrange, ?_⟩
    rw [cutOutι, ← Category.assoc, AlgebraicGeometry.IsOpenImmersion.lift_fac, hg']

/-- Over an affine source, landing in `D(J)` is the condition that `J` generates the unit
ideal of the global sections of the source. -/
theorem range_subset_idealBasicOpen_iff {T : AlgebraicGeometry.Scheme.{u}} [AlgebraicGeometry.IsAffine T] (g : T ⟶ X) :
    Set.range g.base ⊆ (AlgebraicGeometry.Scheme.idealBasicOpen (X := X) J) ↔ J.map g.appTop.hom = ⊤ := by
  rw [Ideal.map, ← (AlgebraicGeometry.isAffineOpen_top T).self_le_iSup_basicOpen_iff]
  constructor
  · intro h t _
    obtain ⟨f, hfJ, hf⟩ := mem_idealBasicOpen.1 (h ⟨t, rfl⟩)
    have ht : t ∈ g ⁻¹ᵁ X.basicOpen f := hf
    rw [AlgebraicGeometry.Scheme.preimage_basicOpen_top] at ht
    exact Opens.mem_iSup.2 ⟨⟨_, Set.mem_image_of_mem _ hfJ⟩, ht⟩
  · rintro h _ ⟨t, rfl⟩
    obtain ⟨⟨_, ⟨f, hfJ, rfl⟩⟩, ht⟩ := Opens.mem_iSup.1 (h (Set.mem_univ t))
    refine mem_idealBasicOpen.2 ⟨f, hfJ, ?_⟩
    change t ∈ g ⁻¹ᵁ X.basicOpen f
    rwa [AlgebraicGeometry.Scheme.preimage_basicOpen_top]

/-- **Factorization through `V(I) ∩ D(J)` between affine schemes**: a morphism `g : T ⟶ X` of
affine schemes factors through the locally closed subscheme exactly when `I` maps to zero and
`J` generates the unit ideal in `Γ(T, 𝒪_T)`. -/
theorem exists_comp_cutOutι_iff_of_isAffine [AlgebraicGeometry.IsAffine X] {T : AlgebraicGeometry.Scheme.{u}} [AlgebraicGeometry.IsAffine T]
    (g : T ⟶ X) :
    (∃ h, h ≫ cutOutι I J = g) ↔ I.map g.appTop.hom = ⊥ ∧ J.map g.appTop.hom = ⊤ := by
  rw [exists_comp_cutOutι_iff, range_subset_idealBasicOpen_iff, Ideal.map_eq_bot_iff_le_ker]

/-- For `J = ⊤` the locally closed subscheme is the closed subscheme `V(I)`. -/
theorem isClosedImmersion_cutOutι_top : AlgebraicGeometry.IsClosedImmersion (cutOutι I ⊤) := by
  have hrange : Set.range (cutOutι I ⊤).base =
      Set.range (AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop I).subschemeι.base := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact ⟨_, rfl⟩
    · rintro _ ⟨x, rfl⟩
      have hx : x ∈ (AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop I).subschemeι ⁻¹ᵁ
          (AlgebraicGeometry.Scheme.idealBasicOpen (X := X)) (⊤ : Ideal Γ(X, ⊤)) := by
        rw [idealBasicOpen_top]; trivial
      exact ⟨⟨x, hx⟩, rfl⟩
  refine AlgebraicGeometry.IsClosedImmersion.of_isPreimmersion _ ?_
  rw [hrange]
  exact (AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop I).subschemeι.isClosedEmbedding.isClosed_range

/-- Over an affine scheme, the closed subscheme cut out by a finitely generated ideal is
locally of finite presentation. -/
theorem locallyOfFinitePresentation_subschemeι_ofIdealTop [AlgebraicGeometry.IsAffine X] (hI : I.FG) :
    AlgebraicGeometry.LocallyOfFinitePresentation (AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop I).subschemeι := by
  have h := AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι_app (AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop I)
    ⟨⊤, AlgebraicGeometry.isAffineOpen_top X⟩
  simp only [AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop_ideal] at h
  have : AlgebraicGeometry.IsAffine (AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop I).subscheme :=
    AlgebraicGeometry.isAffine_of_isAffineHom (AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop I).subschemeι
  rw [AlgebraicGeometry.HasRingHomProperty.iff_of_isAffine (P := @AlgebraicGeometry.LocallyOfFinitePresentation)]
  have hsurj : Function.Surjective (AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop I).subschemeι.appTop :=
    (AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop I).subschemeι.app_surjective ⊤ (AlgebraicGeometry.isAffineOpen_top X)
  have hker : (RingHom.ker (AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop I).subschemeι.appTop.hom).FG := by
    change (RingHom.ker ((AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop I).subschemeι.app ⊤).hom).FG
    rw [h]
    exact hI.map _
  exact RingHom.FinitePresentation.of_surjective _ hsurj hker

/-- Over an affine scheme, `V(I) ∩ D(J)` is locally of finite presentation over `X` as soon as
`I` is finitely generated. -/
theorem locallyOfFinitePresentation_cutOutι [AlgebraicGeometry.IsAffine X] (hI : I.FG) :
    AlgebraicGeometry.LocallyOfFinitePresentation (cutOutι I J) := by
  have := locallyOfFinitePresentation_subschemeι_ofIdealTop I hI
  unfold cutOutι; infer_instance

/-- For a finitely generated ideal `J` of the global sections of an affine scheme, the open
`D(J)` is quasi-compact. -/
theorem isCompact_idealBasicOpen [AlgebraicGeometry.IsAffine X] (hJ : J.FG) :
    IsCompact ((AlgebraicGeometry.Scheme.idealBasicOpen (X := X) J) : Set X) := by
  obtain ⟨s, rfl⟩ := hJ
  have heq : ((AlgebraicGeometry.Scheme.idealBasicOpen (X := X) (Ideal.span (s : Set Γ(X, ⊤)))) : Set X) =
      ⋃ f ∈ s, (X.basicOpen f : Set X) := by
    change (X.zeroLocus (U := ⊤) (Ideal.span (s : Set Γ(X, ⊤)) : Set Γ(X, ⊤)))ᶜ = _
    rw [AlgebraicGeometry.Scheme.zeroLocus_span, AlgebraicGeometry.Scheme.zeroLocus_def, Set.compl_iInter₂]
    simp
  rw [heq]
  exact s.isCompact_biUnion fun f _ => AlgebraicGeometry.isCompact_basicOpen X isCompact_univ f

/-- Over an affine scheme, `V(I) ∩ D(J)` is quasi-compact over `X` as soon as `J` is finitely
generated. -/
theorem quasiCompact_cutOutι [AlgebraicGeometry.IsAffine X] (hJ : J.FG) : AlgebraicGeometry.QuasiCompact (cutOutι I J) := by
  rw [AlgebraicGeometry.quasiCompact_iff_compactSpace]
  exact isCompact_iff_compactSpace.mp <| AlgebraicGeometry.QuasiCompact.isCompact_preimage
    (f := (AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop I).subschemeι)
    _ ((AlgebraicGeometry.Scheme.idealBasicOpen (X := X) J)).isOpen (isCompact_idealBasicOpen J hJ)

end AlgebraicGeometry.Scheme

end
end Stacks
