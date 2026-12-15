module

public import Mathlib.Data.Finsupp.Encodable
public import StacksFrontier.AlgebraicGeometry.Quot.C1590Private.FibreHilbertLocus
public import StacksFrontier.AlgebraicGeometry.Quot.C1590Private.ProjectiveSpaceHilbertQuotRepresentable
public import StacksFrontier.AlgebraicGeometry.Quot.HilbertQuotFunctorEquality
public import StacksFrontier.AlgebraicGeometry.Quot.QuotFunctorFpqcSheaf
public import StacksFrontier.AlgebraicGeometry.Quot.QuotSitePresheafCanonicalModel
public import StacksFrontier.AlgebraicGeometry.Descent.SectionsPullbackComparison.Comparison
public import StacksFrontier.AlgebraicGeometry.Sites.OverLocalRepresentability
public import StacksFrontier.AlgebraicGeometry.Spaces.CoproductCountable
public import StacksFrontier.AlgebraicGeometry.Spaces.Immersions
public import StacksFrontier.AlgebraicGeometry.Spaces.OpenCoverAlgebraic

/-!
# The Hilbert presheaf of `ℙⁿ_U ⟶ U` has a model which is an algebraic space

Let `U` be an object of the big fppf site over `Spec ℤ`. The Quot presheaf `Quot` of
`𝒪_{ℙⁿ_U}/ℙⁿ_U/U` is the union of its subfunctors `Quot^P`, `P ∈ ℚ[t]`: over a scheme `T` a
section reads as a quotient of `𝒪_{ℙⁿ_T}` flat over `T`, and the locus `T_P` of the points of
`T` over which its Hilbert polynomial is `P` is open, the `T_P` covering `T`
(`AlgebraicGeometry.C1590Private.isOpen_fibreHilbertLocus`). So each `Quot^P ⊆ Quot` is
representable by open immersions, and the induced morphism from the coproduct of the `Quot^P` is
locally surjective. Each `Quot^P` is represented by an object of the site
(`AlgebraicGeometry.C1590Private.exists_iso_hilbertSubfunctor`), and `ℚ[t]` is countable, so the
coproduct is an algebraic space (Stacks 02WQ), and hence so is `Quot` (Stacks 02WR). By Stacks 0D00
the Hilbert presheaf of `ℙⁿ_U ⟶ U` is `Quot`, which gives the model.

## Main definitions

* `AlgebraicGeometry.C1590Private.ProjectiveSpaceHilbertModels`: for every affine `U` and every
  `n`, the Hilbert presheaf of `ℙⁿ_U ⟶ U` has a model which is an algebraic space.

## Main results

* `AlgebraicGeometry.C1590Private.isAlgebraicSpace_projectiveSpaceQuotModel`: the canonical model
  of the Quot presheaf of `𝒪_{ℙⁿ_U}/ℙⁿ_U/U` is an algebraic space.
* `AlgebraicGeometry.C1590Private.projectiveSpaceHilbertModels`: the proposition
  `ProjectiveSpaceHilbertModels` holds for every big fppf site `B` containing `Spec ℤ`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.C1590Private

open _root_.Stacks.AlgebraicGeometry.ProjectiveQuot _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace

universe u

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} (n : ℕ) (U : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase)

local notation "𝒯" => Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase

/-- The canonical model of the Quot presheaf of `𝒪_{ℙⁿ_U}/ℙⁿ_U/U`. -/
abbrev _root_.Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceQuotModel : Stacks.AlgebraicGeometry.Space.QuotSitePresheafModel (Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceQuotSituation n U) :=
  (Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceQuotSituation n U).quotSitePresheafModel

/-- The subfunctor of the model corresponding to `Quot^P`. -/
def _root_.Stacks.AlgebraicGeometry.C1590Private.hilbertModelSubfunctor (P : Polynomial ℚ) :
    Subfunctor (Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceQuotModel n U).presheaf where
  obj T := {z | (Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceQuotModel n U).iso.hom.app T ⟨z⟩ ∈
    (hilbertSubfunctor (Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceFrame n U) P).obj T}
  map {T T'} g z hz := by
    have h := types_congr_hom ((Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceQuotModel n U).iso.hom.naturality g) ⟨z⟩
    change (Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceQuotModel n U).iso.hom.app T' ⟨_⟩ ∈
      (hilbertSubfunctor (Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceFrame n U) P).obj T'
    exact h ▸ (hilbertSubfunctor (Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceFrame n U) P).map g hz

/-- The subfunctor of the model corresponding to `Quot^P` is a model of `Quot^P`. -/
def _root_.Stacks.AlgebraicGeometry.C1590Private.hilbertModelSubfunctorIso (P : Polynomial ℚ) :
    (Stacks.AlgebraicGeometry.C1590Private.hilbertModelSubfunctor n U P).toFunctor ⋙ uliftFunctor.{u + 1} ≅
      (hilbertSubfunctor (Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceFrame n U) P).toFunctor :=
  NatIso.ofComponents (fun T => Equiv.toIso
    { toFun := fun z => ⟨(Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceQuotModel n U).iso.hom.app T ⟨z.down.val⟩, z.down.property⟩
      invFun := fun x => ⟨⟨((Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceQuotModel n U).iso.inv.app T x.val).down, by
        change (Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceQuotModel n U).iso.hom.app T
          ((Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceQuotModel n U).iso.inv.app T x.val) ∈
            (hilbertSubfunctor (Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceFrame n U) P).obj T
        rw [Iso.inv_hom_id_app_apply]
        exact x.property⟩⟩
      left_inv := fun z => ULift.ext (Subtype.ext (congrArg ULift.down
        (Iso.hom_inv_id_app_apply (Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceQuotModel n U).iso T ⟨z.down.val⟩)))
      right_inv := fun x => Subtype.ext
        (Iso.inv_hom_id_app_apply (Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceQuotModel n U).iso T x.val) }) fun {T T'} g => by
    ext z
    exact Subtype.ext (types_congr_hom ((Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceQuotModel n U).iso.hom.naturality g)
      ⟨z.down.val⟩)

/-- **The subfunctor of the model corresponding to `Quot^P` is an algebraic space**, being
represented by an object of the site. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.isAlgebraicSpace_hilbertModelSubfunctor (P : Polynomial ℚ) :
    Stacks.AlgebraicGeometry.IsAlgebraicSpace B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
      (Stacks.AlgebraicGeometry.C1590Private.hilbertModelSubfunctor n U P).toFunctor := by
  obtain ⟨V, ⟨e⟩⟩ := Stacks.AlgebraicGeometry.C1590Private.exists_iso_hilbertSubfunctor (n := n) (U := U) P
  have e' := ((Functor.FullyFaithful.ofFullyFaithful uliftFunctor.{u + 1, u}).whiskeringRight
    (Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase)ᵒᵖ).preimageIso
      (Stacks.AlgebraicGeometry.C1590Private.hilbertModelSubfunctorIso n U P ≪≫ e)
  exact (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase V).of_iso e'.symm

/-- The member of `Quot_{𝒪/ℙⁿ/ℤ}(T)` a section of the model reads as. -/
abbrev _root_.Stacks.AlgebraicGeometry.C1590Private.modelQuotient {T : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase}
    (s : (Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceQuotModel n U).presheaf.obj (op T)) : families n 1 ((𝒯).obj T) :=
  ((Stacks.AlgebraicGeometry.C1590Private.quotPairsIso (n := n) (U := U)).hom.app (op T)
    ((Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceQuotModel n U).iso.hom.app (op T) ⟨s⟩)).2

/-- **The restriction of a section lies in `Quot^P` exactly when the morphism lands in the
Hilbert-polynomial locus of `P`.** -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.map_mem_hilbertModelSubfunctor_iff (P : Polynomial ℚ)
    {T T' : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase} (e : T' ⟶ T)
    (s : (Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceQuotModel n U).presheaf.obj (op T)) :
    haveI := (Stacks.AlgebraicGeometry.C1590Private.modelQuotient n U s).property.1
    (Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceQuotModel n U).presheaf.map e.op s ∈
        (Stacks.AlgebraicGeometry.C1590Private.hilbertModelSubfunctor n U P).obj (op T') ↔
      Set.range ((𝒯).map e) ⊆ Stacks.AlgebraicGeometry.C1590Private.fibreHilbertLocus P (quotient (Stacks.AlgebraicGeometry.C1590Private.modelQuotient n U s).val) := by
  have := (Stacks.AlgebraicGeometry.C1590Private.modelQuotient n U s).property.1
  have h₁ := types_congr_hom ((Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceQuotModel n U).iso.hom.naturality e.op) ⟨s⟩
  have h₂ := congrArg (fun q => q.2.val)
    (types_congr_hom ((Stacks.AlgebraicGeometry.C1590Private.quotPairsIso (n := n) (U := U)).hom.naturality e.op)
      ((Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceQuotModel n U).iso.hom.app (op T) ⟨s⟩))
  have key : ((Stacks.AlgebraicGeometry.C1590Private.quotPairsIso (n := n) (U := U)).hom.app (op T')
      ((Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceQuotModel n U).iso.hom.app (op T')
        ⟨(Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceQuotModel n U).presheaf.map e.op s⟩)).2.val =
      baseChange ((𝒯).map e) (Stacks.AlgebraicGeometry.C1590Private.modelQuotient n U s).val :=
    (congrArg (fun y => ((Stacks.AlgebraicGeometry.C1590Private.quotPairsIso (n := n) (U := U)).hom.app (op T') y).2.val) h₁).trans h₂
  refine (Stacks.AlgebraicGeometry.C1590Private.mem_hilbertSubfunctor_iff_quotPairsIso P (op T') _).trans ?_
  rw [key]
  exact Stacks.AlgebraicGeometry.C1590Private.baseChange_mem_hilbertFamilies_iff P _ (Stacks.AlgebraicGeometry.C1590Private.modelQuotient n U s).property

/-- The Hilbert-polynomial locus of a section of the model, as an open of its scheme. -/
def _root_.Stacks.AlgebraicGeometry.C1590Private.modelLocus (P : Polynomial ℚ) {T : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase}
    (s : (Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceQuotModel n U).presheaf.obj (op T)) : ((𝒯).obj T).Opens :=
  haveI := (Stacks.AlgebraicGeometry.C1590Private.modelQuotient n U s).property.1
  ⟨Stacks.AlgebraicGeometry.C1590Private.fibreHilbertLocus P (quotient (Stacks.AlgebraicGeometry.C1590Private.modelQuotient n U s).val),
    Stacks.AlgebraicGeometry.C1590Private.isOpen_fibreHilbertLocus P (Stacks.AlgebraicGeometry.C1590Private.modelQuotient n U s).property⟩

/-- The inclusion of an open subobject of an object of the site is an open immersion. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.isOpenImmersion_openSubHom {T : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase}
    (V : T.left.obj.Opens) :
    IsOpenImmersion ((𝒯).map (Stacks.AlgebraicGeometry.BigFppfOver.openSubHom B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase T V)) :=
  inferInstanceAs (IsOpenImmersion V.ι)

/-- The inclusion of an open subobject of an object of the site is a monomorphism. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.mono_openSubHom {T : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase}
    (V : T.left.obj.Opens) :
    Mono (Stacks.AlgebraicGeometry.BigFppfOver.openSubHom B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase T V) :=
  (𝒯).mono_of_mono_map (inferInstanceAs (Mono V.ι))

/-- The range of the inclusion of an open subobject is the open. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.range_openSubHom {T : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase}
    (V : T.left.obj.Opens) :
    Set.range ((𝒯).map (Stacks.AlgebraicGeometry.BigFppfOver.openSubHom B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase T V)) =
      (V : Set T.left.obj) :=
  Scheme.Opens.range_ι V

/-- A morphism of the site factors through an open subobject exactly when it lands in it. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.exists_comp_openSubHom_iff {T T' : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase}
    (V : T.left.obj.Opens) (e : T' ⟶ T) :
    (∃ l : T' ⟶ Stacks.AlgebraicGeometry.BigFppfOver.openSubObj B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase T V,
      l ≫ Stacks.AlgebraicGeometry.BigFppfOver.openSubHom B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase T V = e) ↔
      Set.range ((𝒯).map e) ⊆ (V : Set T.left.obj) := by
  refine ⟨?_, fun h => Stacks.AlgebraicGeometry.BigFppfOver.exists_factor_of_range_le _ (Stacks.AlgebraicGeometry.C1590Private.isOpenImmersion_openSubHom V) e
    ((Stacks.AlgebraicGeometry.C1590Private.range_openSubHom V).symm ▸ h)⟩
  rintro ⟨l, rfl⟩
  rw [← Stacks.AlgebraicGeometry.C1590Private.range_openSubHom V, Functor.map_comp, Scheme.Hom.comp_base, TopCat.coe_comp]
  exact Set.range_comp_subset_range _ _

/-- **`Quot^P ⊆ Quot` is representable by open immersions.** -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.isOpenImmersion_hilbertModelSubfunctor_ι (P : Polynomial ℚ) :
    Stacks.AlgebraicGeometry.Space.IsOpenImmersion B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
      (Stacks.AlgebraicGeometry.C1590Private.hilbertModelSubfunctor n U P).ι := by
  refine Stacks.Sites.presheaf_subfunctor_ι_of_factor _ _ fun T s => ?_
  refine ⟨Stacks.AlgebraicGeometry.BigFppfOver.openSubObj B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase T (Stacks.AlgebraicGeometry.C1590Private.modelLocus n U P s),
    Stacks.AlgebraicGeometry.BigFppfOver.openSubHom B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase T (Stacks.AlgebraicGeometry.C1590Private.modelLocus n U P s),
    Stacks.AlgebraicGeometry.C1590Private.mono_openSubHom _, Stacks.AlgebraicGeometry.C1590Private.isOpenImmersion_openSubHom _, fun T' e => ?_⟩
  rw [Stacks.AlgebraicGeometry.C1590Private.exists_comp_openSubHom_iff]
  exact Stacks.AlgebraicGeometry.C1590Private.map_mem_hilbertModelSubfunctor_iff n U P e s

/-- `ℚ[t]` is countable. -/
instance _root_.Stacks.AlgebraicGeometry.C1590Private.countable_polynomial_rat : Countable (Polynomial ℚ) :=
  haveI : Countable (ℕ →₀ ℚ) := inferInstance
  AddMonoidAlgebra.coeff_injective.countable

/-- **The model of the Quot presheaf is a sheaf** (Stacks 09TT). -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.isSheaf_projectiveSpaceQuotModel :
    Presheaf.IsSheaf (Stacks.AlgebraicGeometry.BigFppfOver.topology B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase)
      (Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceQuotModel n U).presheaf := by
  have h : Presheaf.IsSheaf (Stacks.AlgebraicGeometry.BigFppfOver.topology B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase)
      ((Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceQuotModel n U).presheaf ⋙ uliftFunctor.{u + 1}) :=
    (Presheaf.isSheaf_of_iso_iff (Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceQuotModel n U).iso).2
      (Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceQuotSituation n U).quotSitePresheaf_isSheaf_fppf
  rw [isSheaf_iff_isSheaf_of_type] at h ⊢
  exact (Presieve.isSheaf_comp_uliftFunctor_iff _).1 h

/-- The subfunctors `Quot^P`, as sheaves. -/
abbrev _root_.Stacks.AlgebraicGeometry.C1590Private.hilbertModelSheaf (P : Polynomial ℚ) :
    Sheaf (Stacks.AlgebraicGeometry.BigFppfOver.topology B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase) (Type u) :=
  ⟨(Stacks.AlgebraicGeometry.C1590Private.hilbertModelSubfunctor n U P).toFunctor,
    (Stacks.AlgebraicGeometry.C1590Private.isAlgebraicSpace_hilbertModelSubfunctor n U P).isSheaf⟩

/-- The subfunctors `Quot^P`, as sheaves indexed by `ULift ℚ[t]` (a type in the universe of the
site, as the bounded coproduct of Stacks 02WQ wants). -/
abbrev _root_.Stacks.AlgebraicGeometry.C1590Private.hilbertModelSheaves (P : ULift.{u} (Polynomial ℚ)) :
    Sheaf (Stacks.AlgebraicGeometry.BigFppfOver.topology B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase) (Type u) :=
  Stacks.AlgebraicGeometry.C1590Private.hilbertModelSheaf n U P.down

/-- The model of the Quot presheaf, as a sheaf. -/
abbrev _root_.Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceQuotModelSheaf :
    Sheaf (Stacks.AlgebraicGeometry.BigFppfOver.topology B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase) (Type u) :=
  ⟨(Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceQuotModel n U).presheaf, Stacks.AlgebraicGeometry.C1590Private.isSheaf_projectiveSpaceQuotModel n U⟩

/-- The morphism from the coproduct of the `Quot^P` to `Quot`. -/
abbrev _root_.Stacks.AlgebraicGeometry.C1590Private.hilbertModelCoproductDesc :
    ∐ Stacks.AlgebraicGeometry.C1590Private.hilbertModelSheaves n U ⟶ Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceQuotModelSheaf n U :=
  Limits.Sigma.desc fun P => ObjectProperty.homMk (Stacks.AlgebraicGeometry.C1590Private.hilbertModelSubfunctor n U P.down).ι

/-- The morphism from the coproduct of the `Quot^P` restricts on the summand `Quot^P` to the
inclusion `Quot^P ⊆ Quot`. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.ι_hilbertModelCoproductDesc (P : ULift.{u} (Polynomial ℚ)) :
    (Sigma.ι (Stacks.AlgebraicGeometry.C1590Private.hilbertModelSheaves n U) P).hom ≫ (Stacks.AlgebraicGeometry.C1590Private.hilbertModelCoproductDesc n U).hom =
      (Stacks.AlgebraicGeometry.C1590Private.hilbertModelSubfunctor n U P.down).ι :=
  congrArg (fun f : Stacks.AlgebraicGeometry.C1590Private.hilbertModelSheaves n U P ⟶ Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceQuotModelSheaf n U => f.hom)
    (Sigma.ι_comp_desc (fun P => (ObjectProperty.homMk (Stacks.AlgebraicGeometry.C1590Private.hilbertModelSubfunctor n U P.down).ι :
      Stacks.AlgebraicGeometry.C1590Private.hilbertModelSheaves n U P ⟶ Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceQuotModelSheaf n U)) P)

/-- **`Quot` is covered by the `Quot^P`**: the morphism from their coproduct is locally
surjective. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.isLocallySurjective_hilbertModelCoproductDesc :
    Presheaf.IsLocallySurjective (Stacks.AlgebraicGeometry.BigFppfOver.topology B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase)
      (Stacks.AlgebraicGeometry.C1590Private.hilbertModelCoproductDesc n U).hom := by
  refine ⟨@fun T s => ?_⟩
  have hcov := Stacks.AlgebraicGeometry.BigFppfOver.ofArrows_mem_topology_of_isOpenImmersion B Stacks.AlgebraicGeometry.integerBase
    B.contains_integerBase
    (fun P => Stacks.AlgebraicGeometry.BigFppfOver.openSubHom B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase T (Stacks.AlgebraicGeometry.C1590Private.modelLocus n U P s))
    (fun P => Stacks.AlgebraicGeometry.C1590Private.isOpenImmersion_openSubHom _) fun x => by
      have := (Stacks.AlgebraicGeometry.C1590Private.modelQuotient n U s).property.1
      obtain ⟨P, hP⟩ := Stacks.AlgebraicGeometry.C1590Private.exists_mem_fibreHilbertLocus (quotient (Stacks.AlgebraicGeometry.C1590Private.modelQuotient n U s).val) x
      exact ⟨P, by rwa [Stacks.AlgebraicGeometry.C1590Private.range_openSubHom]⟩
  refine (Stacks.AlgebraicGeometry.BigFppfOver.topology B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase).superset_covering ?_ hcov
  rintro Y f ⟨Z, a, g', ⟨P⟩, rfl⟩
  refine (Presheaf.imageSieve (Stacks.AlgebraicGeometry.C1590Private.hilbertModelCoproductDesc n U).hom s).downward_closed ?_ a
  have hmem := (Stacks.AlgebraicGeometry.C1590Private.map_mem_hilbertModelSubfunctor_iff n U P
    (Stacks.AlgebraicGeometry.BigFppfOver.openSubHom B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase T (Stacks.AlgebraicGeometry.C1590Private.modelLocus n U P s)) s).2
    ((Stacks.AlgebraicGeometry.C1590Private.exists_comp_openSubHom_iff _ _).1 ⟨𝟙 _, Category.id_comp _⟩)
  exact ⟨(Sigma.ι (Stacks.AlgebraicGeometry.C1590Private.hilbertModelSheaves n U) ⟨P⟩).hom.app _ ⟨_, hmem⟩,
    types_congr_hom (congrArg (fun φ => NatTrans.app φ _) (Stacks.AlgebraicGeometry.C1590Private.ι_hilbertModelCoproductDesc n U ⟨P⟩)) _⟩

/-- **The model of the Quot presheaf of `𝒪_{ℙⁿ_U}/ℙⁿ_U/U` is an algebraic space** (Stacks 02WQ and
02WR). -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.isAlgebraicSpace_projectiveSpaceQuotModel :
    Stacks.AlgebraicGeometry.IsAlgebraicSpace B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
      (Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceQuotModel n U).presheaf := by
  choose A a hsurj hetale using fun P : ULift.{u} (Polynomial ℚ) =>
    (Stacks.AlgebraicGeometry.C1590Private.isAlgebraicSpace_hilbertModelSubfunctor n U P.down).exists_atlas
  have hG : Stacks.AlgebraicGeometry.IsAlgebraicSpace B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (∐ Stacks.AlgebraicGeometry.C1590Private.hilbertModelSheaves n U).obj :=
    Stacks.AlgebraicGeometry.isAlgebraicSpace_coproduct B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
      (fun P : ULift.{u} (Polynomial ℚ) => (Stacks.AlgebraicGeometry.C1590Private.hilbertModelSubfunctor n U P.down).toFunctor)
      (fun P => Stacks.AlgebraicGeometry.C1590Private.isAlgebraicSpace_hilbertModelSubfunctor n U P.down) _
      (Sigma.ι (Stacks.AlgebraicGeometry.C1590Private.hilbertModelSheaves n U))
      (coproductIsCoproduct _) A a hsurj hetale (∐ A) (Sigma.ι A) (coproductIsCoproduct A)
  refine Stacks.AlgebraicGeometry.isAlgebraicSpace_of_open_cover B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase _
    (Stacks.AlgebraicGeometry.C1590Private.isSheaf_projectiveSpaceQuotModel n U) (ULift.{u} (Polynomial ℚ)) (Stacks.AlgebraicGeometry.C1590Private.hilbertModelSheaves n U)
    (fun P => Stacks.AlgebraicGeometry.C1590Private.isAlgebraicSpace_hilbertModelSubfunctor n U P.down) _
    (Sigma.ι (Stacks.AlgebraicGeometry.C1590Private.hilbertModelSheaves n U))
    (coproductIsCoproduct _) (Stacks.AlgebraicGeometry.C1590Private.hilbertModelCoproductDesc n U).hom (fun P => ?_)
    (Stacks.AlgebraicGeometry.C1590Private.isLocallySurjective_hilbertModelCoproductDesc n U) hG
  rw [Stacks.AlgebraicGeometry.C1590Private.ι_hilbertModelCoproductDesc]
  exact Stacks.AlgebraicGeometry.C1590Private.isOpenImmersion_hilbertModelSubfunctor_ι n U P.down

/-- **The Hilbert presheaf of `ℙⁿ_U ⟶ U` has a model which is an algebraic space.** The model is
the canonical model of the Quot presheaf of `𝒪_{ℙⁿ_U}/ℙⁿ_U/U`, identified with the Hilbert
presheaf by Stacks 0D00. -/
def _root_.Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceHilbertModel : Stacks.AlgebraicGeometry.Space.HilbertPresheafModel (Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceMap n U) where
  presheaf := (Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceQuotModel n U).presheaf
  iso := (Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceQuotModel n U).iso ≪≫
    (Stacks.AlgebraicGeometry.Space.hilbertPresheafIsoQuotSitePresheaf (Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceMap n U)
      (Stacks.AlgebraicGeometry.C1590Private.isFinitePresentation_projectiveSpaceMap n U)).symm

/-- The model `projectiveSpaceHilbertModel` of the Hilbert presheaf of `ℙⁿ_U ⟶ U` is an
algebraic space. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.isAlgebraicSpace_projectiveSpaceHilbertModel :
    Stacks.AlgebraicGeometry.IsAlgebraicSpace B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
      (Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceHilbertModel n U).presheaf :=
  Stacks.AlgebraicGeometry.C1590Private.isAlgebraicSpace_projectiveSpaceQuotModel n U

variable (B) in
/-- **Hilbert models of projective spaces.** For every object `U` of the big fppf site over
`Spec ℤ` and every `n`, the Hilbert presheaf of `ℙⁿ_U ⟶ U` (Stacks 0CZY) has a model in the
universe of the site which is an algebraic space. (Route: 0D00 `Hilb = Quot_{𝒪}`, the decomposition
into the open and closed `Quot^P`, and site-level `Quot^P_{𝒪/U × ℙⁿ/U}` from base's scheme-level
`ProjectiveQuot.exists_isProper_iso_hilbertFunctor`.) The source of the statement only needs it
for affine `U`. -/
def _root_.Stacks.AlgebraicGeometry.C1590Private.ProjectiveSpaceHilbertModels (hZ : B.Contains Stacks.AlgebraicGeometry.integerBase) : Prop :=
  ∀ (U : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ),
    IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ).obj U) →
    ∀ n : ℕ, ∃ M : Stacks.AlgebraicGeometry.Space.HilbertPresheafModel
        (Stacks.AlgebraicGeometry.schemeSpaceMap (projectiveSiteStructure B n U)),
      Stacks.AlgebraicGeometry.IsAlgebraicSpace B Stacks.AlgebraicGeometry.integerBase hZ M.presheaf

variable (B) in
/-- **The Hilbert presheaf of `ℙⁿ_U ⟶ U` has an algebraic model, for every `U` and `n`.** -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceHilbertModels (hZ : B.Contains Stacks.AlgebraicGeometry.integerBase) :
    Stacks.AlgebraicGeometry.C1590Private.ProjectiveSpaceHilbertModels B hZ := fun U _ n =>
  ⟨Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceHilbertModel n U, Stacks.AlgebraicGeometry.C1590Private.isAlgebraicSpace_projectiveSpaceHilbertModel n U⟩

end AlgebraicGeometry.C1590Private

end
