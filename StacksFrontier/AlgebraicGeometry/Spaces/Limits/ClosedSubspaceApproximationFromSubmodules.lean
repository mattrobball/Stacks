module

public import StacksFrontier.AlgebraicGeometry.Spaces.FiniteTypeQuasicoherentSubobjectsSmall
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ModuleTypesUnderEquivalence
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ULiftUnit
public import StacksFrontier.AlgebraicGeometry.Spaces.AdmissibleBlowupDominating
public import StacksFrontier.AlgebraicGeometry.Spaces.ChartRestriction
public import StacksFrontier.AlgebraicGeometry.Spaces.ClosedSubspaceFromQuasicoherentIdeal
public import StacksFrontier.AlgebraicGeometry.Spaces.ConormalAlgebraDegreeZero
public import StacksFrontier.AlgebraicGeometry.Spaces.ClosedSubspaceIdealQuasicoherent
public import StacksFrontier.AlgebraicGeometry.Spaces.EffectiveCartierEtaleCharts
public import StacksFrontier.AlgebraicGeometry.Spaces.LargestQuasicoherentSubmodule
public import StacksFrontier.AlgebraicGeometry.Spaces.Limits.ClosedSubspaceApproximation
public import StacksFrontier.AlgebraicGeometry.Topologies.FiniteTypeOnSiteKernel
public import StacksFrontier.AlgebraicGeometry.Spaces.FiniteTypeChartSections
public import StacksFrontier.AlgebraicGeometry.Spaces.FiniteTypeQuasicoherentSubobjectsDirected

/-!
# Closed subspaces as limits of finitely presented closed subspaces, from Stacks 0829

Let `Y` be an algebraic space over a scheme `S` and `X ⊆ Y` a closed subspace.  Stacks 0A0U writes
`X` as a directed inverse limit of closed subspaces of `Y` of finite presentation over `Y`, the
transition morphisms and the projections being closed immersions.  Its proof: the ideal sheaf
`𝓘 ⊆ 𝒪_Y` of `X` is the filtered colimit of its finite type quasi-coherent submodules `𝓘_i`
(Stacks 0829), each `𝓘_i` cuts out a closed subspace `X_i` of finite presentation over `Y`, and
`X = lim X_i`.  This file carries that proof out with the conclusion of Stacks 0829 for `Y` as the
one hypothesis; quasi-compactness and quasi-separatedness of `Y` enter only through it.

## Main results

* `AlgebraicGeometry.Space.mem_localClosure_subobjectUnion`: when a quasi-coherent module is the
  colimit of its finite type quasi-coherent submodules, each of its sections lies locally in one
  of them.
* `AlgebraicGeometry.Space.exists_mem_range_of_isAffine`: over an affine étale chart each section
  lies in a single one: a finite affine refinement with jointly faithfully flat restrictions, a
  common upper bound in the directed system, and descent of membership in the range of a map of
  modules cartesian on affine charts.
* `AlgebraicGeometry.Space.definingIdealAt_chartOpens_eq`: the defining ideal of a closed subspace
  at the chart cut out by an affine open of an étale chart is the chart ideal sheaf restricted to
  that open.
* `AlgebraicGeometry.Space.isFinitePresentation_subobjectStage`: the closed subspace cut out by a
  finite type quasi-coherent submodule of the ideal sheaf is of finite presentation over `Y`.
* `hasClosedSubspaceApproximation_of_isColimit_finiteTypeQuasicoherentSubobjectCocone`: **the
  source's proof of Stacks 0A0U**, from the conclusion of Stacks 0829 for `Y`.

## Implementation notes

The index of the approximation is a small model of the directed system of finite type
quasi-coherent submodules of `𝓘`, preordered by inclusion of the submodules it names: the
conclusion asks for an index in `Type u`, and those submodules form only an essentially small
category.

No `stacks` attribute is carried: the hypothesis is the conclusion of Stacks 0829, which on a
quasi-compact and quasi-separated space is not yet available here unconditionally.

## References

* [Stacks Project, Tag 0A0U](https://stacks.math.columbia.edu/tag/0A0U)
* [Stacks Project, Tag 0829](https://stacks.math.columbia.edu/tag/0829)
* [Stacks Project, Tag 084Q](https://stacks.math.columbia.edu/tag/084Q)
* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
-/

attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_hasWeakSheafify_over
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective_over

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {F : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S hS F}

section Union

variable (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS F hF) [(Stacks.SheafOfModules.IsQuasicoherentOnSite M)]

omit [(Stacks.SheafOfModules.IsQuasicoherentOnSite M)] in
/-- A finite type quasi-coherent submodule contained in another has its range contained in the
range of the other. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.range_arrow_le_range_arrow_of_hom {G G' : Stacks.AlgebraicGeometry.Space.FiniteTypeQuasicoherentSubobject B S hS F hF M}
    (f : G ⟶ G') (X : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS F)ᵒᵖ) :
    LinearMap.range (G.obj.arrow.val.app X).hom ≤ LinearMap.range (G'.obj.arrow.val.app X).hom := by
  rintro _ ⟨x, rfl⟩
  refine ⟨(Subobject.underlying.map f.hom).val.app X x, ?_⟩
  rw [← Subobject.underlying_arrow f.hom]
  rfl

/-- The sections of `M` lying in the range of some finite type quasi-coherent submodule. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.subobjectUnion : M.val.Submodule where
  obj X :=
    { carrier := {s | ∃ G : Stacks.AlgebraicGeometry.Space.FiniteTypeQuasicoherentSubobject B S hS F hF M,
        s ∈ LinearMap.range (G.obj.arrow.val.app X).hom}
      zero_mem' := by
        have := Stacks.AlgebraicGeometry.Space.isFiltered_finiteTypeQuasicoherentSubobject B S hS F hF M
        exact ⟨(IsFiltered.nonempty (C := Stacks.AlgebraicGeometry.Space.FiniteTypeQuasicoherentSubobject B S hS F hF M)).some,
          Submodule.zero_mem _⟩
      add_mem' := by
        rintro a b ⟨G₁, h₁⟩ ⟨G₂, h₂⟩
        have := Stacks.AlgebraicGeometry.Space.isFiltered_finiteTypeQuasicoherentSubobject B S hS F hF M
        exact ⟨IsFiltered.max G₁ G₂, Submodule.add_mem _
          (Stacks.AlgebraicGeometry.Space.range_arrow_le_range_arrow_of_hom M (IsFiltered.leftToMax G₁ G₂) _ h₁)
          (Stacks.AlgebraicGeometry.Space.range_arrow_le_range_arrow_of_hom M (IsFiltered.rightToMax G₁ G₂) _ h₂)⟩
      smul_mem' := by
        rintro r a ⟨G, h⟩
        exact ⟨G, Submodule.smul_mem _ r h⟩ }
  map {X Y} g := by
    rintro _ ⟨G, x, rfl⟩
    exact ⟨G, _, PresheafOfModules.naturality_apply G.obj.arrow.val g x⟩

/-- **Every section of `M` lies locally in a finite type quasi-coherent submodule**, as soon as
`M` is the colimit of the canonical diagram of those submodules. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.mem_localClosure_subobjectUnion
    (hc : IsColimit (Stacks.AlgebraicGeometry.Space.finiteTypeQuasicoherentSubobjectCocone B S hS F hF M))
    (X : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS F)ᵒᵖ) (s : M.val.obj X) :
    s ∈ (Stacks.SheafOfModules.localClosure M (Stacks.AlgebraicGeometry.Space.subobjectUnion M)).obj X := by
  let P := Stacks.SheafOfModules.localClosure M (Stacks.AlgebraicGeometry.Space.subobjectUnion M)
  have hmem : ∀ (G : Stacks.AlgebraicGeometry.Space.FiniteTypeQuasicoherentSubobject B S hS F hF M) (Y) (m),
      G.obj.arrow.val.app Y m ∈ P.obj Y := fun G Y m => by
    rw [Stacks.SheafOfModules.mem_localClosure_obj]
    refine GrothendieckTopology.superset_covering _ (fun Z g _ => ?_)
      (GrothendieckTopology.top_mem _ Y.unop)
    exact ⟨G, _, PresheafOfModules.naturality_apply G.obj.arrow.val g.op m⟩
  let lift : ∀ G : Stacks.AlgebraicGeometry.Space.FiniteTypeQuasicoherentSubobject B S hS F hF M,
      (G.obj : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS F hF) ⟶ P.toSheafOfModules := fun G =>
    Stacks.SheafOfModules.sheafFactorThruSubmodule G.obj.arrow P (hmem G)
  let c : Cocone (Stacks.AlgebraicGeometry.Space.finiteTypeQuasicoherentSubobjectFunctor B S hS F hF M) :=
    { pt := P.toSheafOfModules
      ι :=
        { app := lift
          naturality := fun G G' f => by
            rw [← cancel_mono P.ι]
            simp only [Functor.const_obj_obj, Functor.const_obj_map, lift]
            exact Subobject.underlying_arrow f.hom } }
  have hr : hc.desc c ≫ P.ι = 𝟙 M := by
    refine hc.hom_ext fun G => ?_
    rw [← Category.assoc, hc.fac]
    change lift G ≫ P.ι = G.obj.arrow ≫ 𝟙 M
    rw [Category.comp_id]
    exact Stacks.SheafOfModules.sheafFactorThruSubmodule_ι G.obj.arrow P (hmem G)
  have e : (P.ι.val.app X) ((hc.desc c).val.app X s) = s :=
    congrArg (fun φ : M ⟶ M => φ.val.app X s) hr
  rw [← e]
  exact ((hc.desc c).val.app X s).property

/-- **Over an affine étale chart, every section of `M` lies in a single finite type
quasi-coherent submodule**, when `M` is the colimit of those submodules.  Locally the section
lies in one; a finite affine refinement with jointly faithfully flat restrictions picks finitely
many of them, a common upper bound contains all of those local memberships, and membership in the
range of a map of modules cartesian on affine charts descends along the refinement. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.exists_mem_range_of_isAffine
    (hc : IsColimit (Stacks.AlgebraicGeometry.Space.finiteTypeQuasicoherentSubobjectCocone B S hS F hF M))
    {W : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS F}
    (hW : IsAffine ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS F ⋙ Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj W))
    (s : M.val.obj (op W)) :
    ∃ G : Stacks.AlgebraicGeometry.Space.FiniteTypeQuasicoherentSubobject B S hS F hF M,
      s ∈ LinearMap.range (G.obj.arrow.val.app (op W)).hom := by
  classical
  have := Stacks.AlgebraicGeometry.Space.isFiltered_finiteTypeQuasicoherentSubobject B S hS F hF M
  have hs := Stacks.AlgebraicGeometry.Space.mem_localClosure_subobjectUnion M hc (op W) s
  obtain ⟨n, z, φ, hzaff, hzT, hff⟩ :=
    Stacks.AlgebraicGeometry.Space.exists_finite_affine_faithfullyFlat_pi_le B S hS F hF hW
      (T := (Stacks.AlgebraicGeometry.Space.subobjectUnion M).toSubfunctor.sieveOfSection s) hs
  have hloc : ∀ i, ∃ G : Stacks.AlgebraicGeometry.Space.FiniteTypeQuasicoherentSubobject B S hS F hF M,
      M.val.map (φ i).op s ∈ LinearMap.range (G.obj.arrow.val.app (op (z i))).hom :=
    fun i => hzT i
  choose Gi hGi using hloc
  let O : Finset (Stacks.AlgebraicGeometry.Space.FiniteTypeQuasicoherentSubobject B S hS F hF M) := Finset.univ.image Gi
  let G := IsFiltered.sup O ∅
  have hto : ∀ i, Gi i ⟶ G := fun i =>
    IsFiltered.toSup O ∅ (Finset.mem_image_of_mem Gi (Finset.mem_univ i))
  refine ⟨G, ?_⟩
  let A := Stacks.AlgebraicGeometry.Space.chartRing B S hS F hF W
  let Bi : Fin n → Type u := fun i => Stacks.AlgebraicGeometry.Space.chartRing B S hS F hF (z i)
  let algI : ∀ i, Algebra A (Bi i) := fun i => Stacks.AlgebraicGeometry.Space.chartAlgebra (hF := hF) (φ i)
  let NG : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS F hF := (G.obj : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS F hF)
  let modP : ∀ i, Module A (NG.val.obj (op (z i))) := fun i => Stacks.AlgebraicGeometry.Space.chartSectionsModule NG (φ i)
  let modN : ∀ i, Module A (M.val.obj (op (z i))) := fun i => Stacks.AlgebraicGeometry.Space.chartSectionsModule M (φ i)
  have towP : ∀ i, IsScalarTower A (Bi i) (NG.val.obj (op (z i))) :=
    fun i => Stacks.AlgebraicGeometry.Space.chartSections_isScalarTower NG (φ i)
  have towN : ∀ i, IsScalarTower A (Bi i) (M.val.obj (op (z i))) :=
    fun i => Stacks.AlgebraicGeometry.Space.chartSections_isScalarTower M (φ i)
  have hFF : Module.FaithfullyFlat A (∀ i, Bi i) := hff
  let bT : NG.val.obj (op W) →ₗ[A] M.val.obj (op W) := (G.obj.arrow.val.app (op W)).hom
  let bW : ∀ i, NG.val.obj (op (z i)) →ₗ[Bi i] M.val.obj (op (z i)) :=
    fun i => (G.obj.arrow.val.app (op (z i))).hom
  let rP : ∀ i, NG.val.obj (op W) →ₗ[A] NG.val.obj (op (z i)) :=
    fun i => Stacks.AlgebraicGeometry.Space.chartRestrictLinear NG (φ i)
  let rN : ∀ i, M.val.obj (op W) →ₗ[A] M.val.obj (op (z i)) :=
    fun i => Stacks.AlgebraicGeometry.Space.chartRestrictLinear M (φ i)
  have hsq : ∀ (i) (q : NG.val.obj (op W)), rN i (bT q) = bW i (rP i q) := fun i q =>
    (PresheafOfModules.naturality_apply G.obj.arrow.val (φ i).op q).symm
  have hP : ∀ i, Function.Surjective ((rP i).liftBaseChange (Bi i)) := fun i =>
    (Stacks.AlgebraicGeometry.Space.isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS F hF NG G.property.1 W (z i) hW
      (hzaff i) (φ i)).2
  have hN : ∀ i, Function.Injective ((rN i).liftBaseChange (Bi i)) := fun i =>
    (Stacks.AlgebraicGeometry.Space.isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS F hF M ‹_› W (z i) hW
      (hzaff i) (φ i)).1
  have hn : ∀ i, rN i s ∈ LinearMap.range (bW i) := fun i =>
    Stacks.AlgebraicGeometry.Space.range_arrow_le_range_arrow_of_hom M (hto i) _ (hGi i)
  exact Stacks.Module.BaseChange.mem_range_of_forall_mem_range_of_liftBaseChange A Bi bT bW rP rN hsq
    hP hN hn

end Union

/-! ### Ideal sheaves on a chart, read on its affine opens -/

section IdealSheaf

/-- A property of an affine open transfers along an equality of the underlying opens. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.affineOpens_property_of_eq {V : Scheme.{u}} {P : V.affineOpens → Prop}
    {A A' : V.affineOpens} (h : A'.val = A.val) (hA : P A') : P A := by
  obtain rfl : A' = A := Subtype.ext h
  exact hA

/-- An inclusion of ideal sheaves on a scheme can be tested after restriction to the affine
opens, on global sections there. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.IdealSheafData.le_of_forall_comap_ι_le {V : Scheme.{u}}
    {I J : V.IdealSheafData}
    (h : ∀ A : V.affineOpens,
      (I.comap A.val.ι).ideal ⟨⊤, @isAffineOpen_top _ A.property⟩ ≤
        (J.comap A.val.ι).ideal ⟨⊤, @isAffineOpen_top _ A.property⟩) : I ≤ J := by
  intro A
  have hA := h A
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Ideal.comap_le_comap_iff_of_surjective _
      (ConcreteCategory.bijective_of_isIso (A.val.ι.appIso ⊤).inv).2] at hA
  exact Stacks.AlgebraicGeometry.Space.affineOpens_property_of_eq (P := fun A => I.ideal A ≤ J.ideal A) A.val.ι_image_top hA

/-- Finite generation of an ideal sheaf on an affine open can be read after restriction to that
open, on global sections there. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.IdealSheafData.fg_ideal_of_fg_comap_ι {V : Scheme.{u}}
    (I : V.IdealSheafData) (A : V.affineOpens)
    (h : ((I.comap A.val.ι).ideal ⟨⊤, @isAffineOpen_top _ A.property⟩).FG) : (I.ideal A).FG := by
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion] at h
  have h' := h.map (A.val.ι.appIso ⊤).inv.hom
  rw [Ideal.map_comap_of_surjective _
    (ConcreteCategory.bijective_of_isIso (A.val.ι.appIso ⊤).inv).2] at h'
  exact Stacks.AlgebraicGeometry.Space.affineOpens_property_of_eq (P := fun A => (I.ideal A).FG) A.val.ι_image_top h'

variable (B S hS)

/-- **The defining ideal of a closed subspace at the chart cut out by an affine open of an
étale chart** is the chart ideal sheaf restricted to that open, on its global sections. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.definingIdealAt_chartOpens_eq (Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (Z : Stacks.AlgebraicGeometry.Space.ClosedSubspaces B S hS Y.obj) (U : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj)
    (A : (Stacks.AlgebraicGeometry.Space.etaleChartScheme B S hS U).affineOpens) :
    Stacks.AlgebraicGeometry.Space.definingIdealAt B S hS Y Z (op ((Stacks.AlgebraicGeometry.Space.chartOpens B S hS U).obj A.val)) =
      ((Stacks.AlgebraicGeometry.Space.etaleChartKer B S hS Y Z U).comap A.val.ι).ideal ⟨⊤, @isAffineOpen_top _ A.property⟩ := by
  have : IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj ((Stacks.AlgebraicGeometry.Space.chartOpens B S hS U).obj A.val).obj.left) :=
    A.property
  have h1 := Stacks.AlgebraicGeometry.Space.ker_rep_snd_eq_ofIdealTop_definingIdealAt B S hS Y Z ((Stacks.AlgebraicGeometry.Space.chartOpens B S hS U).obj A.val)
  have h2 := Stacks.AlgebraicGeometry.Space.comap_chartKer B S hS Y Z U.obj.hom (Stacks.AlgebraicGeometry.Space.chartOpenOverι B S hS U A.val)
    ((Stacks.AlgebraicGeometry.Space.chartOpens B S hS U).obj A.val).obj.hom rfl
  have h3 : (Stacks.AlgebraicGeometry.Space.etaleChartKer B S hS Y Z U).comap A.val.ι =
      Scheme.IdealSheafData.ofIdealTop
        (Stacks.AlgebraicGeometry.Space.definingIdealAt B S hS Y Z (op ((Stacks.AlgebraicGeometry.Space.chartOpens B S hS U).obj A.val))) :=
    h2.trans ((Stacks.AlgebraicGeometry.Space.chartKer_eq B S hS Y Z _).trans h1)
  rw [h3]
  have : IsAffine (A.val : Scheme.{u}) := A.property
  exact (Scheme.IdealSheafData.equivOfIsAffine (X := (A.val : Scheme.{u})).apply_symm_apply _).symm

end IdealSheaf

/-! ### The approximation -/

section Approximation

variable (B S hS)
variable (Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) (X : Stacks.AlgebraicGeometry.Space.ClosedSubspaces B S hS Y.obj)

/-- The defining ideal sheaf of `X`, as an `𝒪_Y`-module. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.Space.definingIdealModule : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS Y.obj Y.property :=
  (Stacks.AlgebraicGeometry.Space.definingIdealSheaf B S hS Y X).toSheafOfModules

/-- The defining ideal sheaf of `X` is quasi-coherent. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_definingIdealModule :
    (Stacks.SheafOfModules.IsQuasicoherentOnSite (Stacks.AlgebraicGeometry.Space.definingIdealModule B S hS Y X)) :=
  Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_definingIdealSheaf B S hS Y X

attribute [local instance] Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_definingIdealModule

variable {B S hS Y X}

/-- The inclusion of a finite type quasi-coherent submodule of the defining ideal sheaf of `X`
into `𝒪_Y` is a monomorphism. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.mono_arrow_comp_ι
    (G : Stacks.AlgebraicGeometry.Space.FiniteTypeQuasicoherentSubobject B S hS Y.obj Y.property
        (Stacks.AlgebraicGeometry.Space.definingIdealModule B S hS Y X)) :
    Mono (G.obj.arrow ≫ (Stacks.AlgebraicGeometry.Space.definingIdealSheaf B S hS Y X).ι) := by
  have h : Mono (Stacks.AlgebraicGeometry.Space.definingIdealSheaf B S hS Y X).ι := inferInstance
  exact @mono_comp _ _ _ _ _ _ inferInstance _ h

/-- The sheaf of ideals of `𝒪_Y` which a finite type quasi-coherent submodule of the defining
ideal sheaf of `X` is, as a submodule of `𝒪_Y`: the range of its inclusion into `𝒪_Y`. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.Space.subobjectIdeal
    (G : Stacks.AlgebraicGeometry.Space.FiniteTypeQuasicoherentSubobject B S hS Y.obj Y.property
        (Stacks.AlgebraicGeometry.Space.definingIdealModule B S hS Y X)) :
    (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Y)).Submodule :=
  @Stacks.SheafOfModules.monoRangeSubmodule _ _ _ _ _ _
    (G.obj.arrow ≫ (Stacks.AlgebraicGeometry.Space.definingIdealSheaf B S hS Y X).ι) (Stacks.AlgebraicGeometry.Space.mono_arrow_comp_ι G)

/-- `G` is isomorphic to the sheaf of ideals it defines. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.isoSubobjectIdeal
    (G : Stacks.AlgebraicGeometry.Space.FiniteTypeQuasicoherentSubobject B S hS Y.obj Y.property
        (Stacks.AlgebraicGeometry.Space.definingIdealModule B S hS Y X)) :
    (G.obj : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS Y.obj Y.property) ≅ (Stacks.AlgebraicGeometry.Space.subobjectIdeal G).toSheafOfModules :=
  @Stacks.SheafOfModules.isoMonoRangeSubmodule _ _ _ _ _ _
    (G.obj.arrow ≫ (Stacks.AlgebraicGeometry.Space.definingIdealSheaf B S hS Y X).ι) (Stacks.AlgebraicGeometry.Space.mono_arrow_comp_ι G)

/-- The sheaf of ideals defined by `G` is quasi-coherent. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_subobjectIdeal
    (G : Stacks.AlgebraicGeometry.Space.FiniteTypeQuasicoherentSubobject B S hS Y.obj Y.property
        (Stacks.AlgebraicGeometry.Space.definingIdealModule B S hS Y X)) :
    (Stacks.SheafOfModules.IsQuasicoherentOnSite (Stacks.AlgebraicGeometry.Space.subobjectIdeal G).toSheafOfModules) :=
  Stacks.SheafOfModules.IsQuasicoherentOnSite.of_iso (Stacks.AlgebraicGeometry.Space.isoSubobjectIdeal G) G.property.1

/-- The sheaf of ideals defined by `G` is of finite type. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isFiniteTypeOnSite_subobjectIdeal
    (G : Stacks.AlgebraicGeometry.Space.FiniteTypeQuasicoherentSubobject B S hS Y.obj Y.property
        (Stacks.AlgebraicGeometry.Space.definingIdealModule B S hS Y X)) :
    Stacks.SheafOfModules.IsFiniteTypeOnSite (Stacks.AlgebraicGeometry.Space.subobjectIdeal G).toSheafOfModules :=
  Stacks.SheafOfModules.isFiniteTypeOnSite_of_isFiniteType _
    (Stacks.SheafOfModules.Intrinsic.isFiniteType_of_iso (Stacks.AlgebraicGeometry.Space.isoSubobjectIdeal G) G.property.2)

/-- The closed subspace of `Y` cut out by a finite type quasi-coherent submodule of the defining
ideal sheaf of `X`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.subobjectStage
    (G : Stacks.AlgebraicGeometry.Space.FiniteTypeQuasicoherentSubobject B S hS Y.obj Y.property
        (Stacks.AlgebraicGeometry.Space.definingIdealModule B S hS Y X)) :
    Stacks.AlgebraicGeometry.Space.ClosedSubspaces B S hS Y.obj :=
  (Stacks.AlgebraicGeometry.Space.exists_definingIdealSheaf_eq_of_isQuasicoherentOnSite B S hS Y (Stacks.AlgebraicGeometry.Space.subobjectIdeal G)
    (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_subobjectIdeal G)).choose

/-- The defining ideal sheaf of the closed subspace cut out by `G` is the sheaf of ideals defined
by `G`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.definingIdealSheaf_subobjectStage
    (G : Stacks.AlgebraicGeometry.Space.FiniteTypeQuasicoherentSubobject B S hS Y.obj Y.property
        (Stacks.AlgebraicGeometry.Space.definingIdealModule B S hS Y X)) :
    Stacks.AlgebraicGeometry.Space.definingIdealSheaf B S hS Y (Stacks.AlgebraicGeometry.Space.subobjectStage G) = Stacks.AlgebraicGeometry.Space.subobjectIdeal G :=
  (Stacks.AlgebraicGeometry.Space.exists_definingIdealSheaf_eq_of_isQuasicoherentOnSite B S hS Y (Stacks.AlgebraicGeometry.Space.subobjectIdeal G)
    (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_subobjectIdeal G)).choose_spec

/-- A section of `𝒪_Y` lies in the sheaf of ideals defined by `G` if and only if it is the image
of a section of `G`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.mem_subobjectIdeal_iff
    (G : Stacks.AlgebraicGeometry.Space.FiniteTypeQuasicoherentSubobject B S hS Y.obj Y.property (Stacks.AlgebraicGeometry.Space.definingIdealModule B S hS Y X))
    (U : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj)ᵒᵖ)
    (x : (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Y)).val.obj U) :
    x ∈ (Stacks.AlgebraicGeometry.Space.subobjectIdeal G).obj U ↔
      ∃ m, (G.obj.arrow ≫ (Stacks.AlgebraicGeometry.Space.definingIdealSheaf B S hS Y X).ι).val.app U m = x :=
  Iff.rfl

/-- If `G` is contained in `G'`, a section of the defining ideal sheaf of `X` in the range of `G`
lies, as a section of `𝒪_Y`, in the sheaf of ideals defined by `G'`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.mem_subobjectIdeal
    {G G' : Stacks.AlgebraicGeometry.Space.FiniteTypeQuasicoherentSubobject B S hS Y.obj Y.property (Stacks.AlgebraicGeometry.Space.definingIdealModule B
        S hS Y X)}
    (f : G ⟶ G') (U : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj)ᵒᵖ)
    (m : (Stacks.AlgebraicGeometry.Space.definingIdealModule B S hS Y X).val.obj U)
    (hm : m ∈ LinearMap.range (G.obj.arrow.val.app U).hom) :
    (Stacks.AlgebraicGeometry.Space.definingIdealSheaf B S hS Y X).ι.val.app U m ∈ (Stacks.AlgebraicGeometry.Space.subobjectIdeal G').obj U := by
  obtain ⟨m', hm'⟩ := Stacks.AlgebraicGeometry.Space.range_arrow_le_range_arrow_of_hom _ f U hm
  exact (Stacks.AlgebraicGeometry.Space.mem_subobjectIdeal_iff G' U _).2 ⟨m', by rw [← hm']; rfl⟩

/-- The sheaf of ideals defined by `G` is monotone in `G`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.subobjectIdeal_mono
    {G G' : Stacks.AlgebraicGeometry.Space.FiniteTypeQuasicoherentSubobject B S hS Y.obj Y.property (Stacks.AlgebraicGeometry.Space.definingIdealModule B
        S hS Y X)}
    (f : G ⟶ G') : Stacks.AlgebraicGeometry.Space.subobjectIdeal G ≤ Stacks.AlgebraicGeometry.Space.subobjectIdeal G' := by
  intro U x hx
  obtain ⟨m, rfl⟩ := (Stacks.AlgebraicGeometry.Space.mem_subobjectIdeal_iff G U x).1 hx
  exact Stacks.AlgebraicGeometry.Space.mem_subobjectIdeal f U _ ⟨m, rfl⟩

/-- The sheaf of ideals defined by `G` is contained in the defining ideal sheaf of `X`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.subobjectIdeal_le
    (G : Stacks.AlgebraicGeometry.Space.FiniteTypeQuasicoherentSubobject B S hS Y.obj Y.property
        (Stacks.AlgebraicGeometry.Space.definingIdealModule B S hS Y X)) :
    Stacks.AlgebraicGeometry.Space.subobjectIdeal G ≤ Stacks.AlgebraicGeometry.Space.definingIdealSheaf B S hS Y X := by
  intro U x hx
  obtain ⟨m, rfl⟩ := (Stacks.AlgebraicGeometry.Space.mem_subobjectIdeal_iff G U x).1 hx
  exact ((G.obj.arrow.val.app U) m).property

/-- The closed subspace cut out by a finite type quasi-coherent submodule of the defining ideal
sheaf is of finite presentation over `Y`: its ideal is of finite type, so finitely generated
over every affine open of a chart. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isFinitePresentation_subobjectStage
    (G : Stacks.AlgebraicGeometry.Space.FiniteTypeQuasicoherentSubobject B S hS Y.obj Y.property
        (Stacks.AlgebraicGeometry.Space.definingIdealModule B S hS Y X)) :
    Stacks.AlgebraicGeometry.Space.IsFinitePresentation B S hS (Stacks.AlgebraicGeometry.Space.subobjectStage G).val.ι := by
  refine (Stacks.AlgebraicGeometry.Space.isFinitePresentation_ι_iff_fg_chartKer Y (Stacks.AlgebraicGeometry.Space.subobjectStage G)).2 fun A => ?_
  let U0 : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj :=
    ⟨CostructuredArrow.mk (Stacks.AlgebraicGeometry.Space.atlasHom B S hS Y), Stacks.AlgebraicGeometry.Space.atlasHom_etale B S hS Y⟩
  refine Stacks.AlgebraicGeometry.Scheme.IdealSheafData.fg_ideal_of_fg_comap_ι
    (Stacks.AlgebraicGeometry.Space.etaleChartKer B S hS Y (Stacks.AlgebraicGeometry.Space.subobjectStage G) U0) A ?_
  rw [← Stacks.AlgebraicGeometry.Space.definingIdealAt_chartOpens_eq B S hS Y (Stacks.AlgebraicGeometry.Space.subobjectStage G) U0 A]
  let W := (Stacks.AlgebraicGeometry.Space.chartOpens B S hS U0).obj A.val
  have hW : IsAffine ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS Y.obj ⋙ Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj
      W) := A.property
  change ((Stacks.AlgebraicGeometry.Space.definingIdealSheaf B S hS Y (Stacks.AlgebraicGeometry.Space.subobjectStage G)).obj (op W)).FG
  rw [Stacks.AlgebraicGeometry.Space.definingIdealSheaf_subobjectStage]
  exact Module.Finite.iff_fg.1 (Stacks.AlgebraicGeometry.Space.module_finite_sections_of_isFiniteTypeOnSite
    (Stacks.AlgebraicGeometry.Space.subobjectIdeal G).toSheafOfModules (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_subobjectIdeal G)
    (Stacks.AlgebraicGeometry.Space.isFiniteTypeOnSite_subobjectIdeal G) W hW)

variable (hc : IsColimit (Stacks.AlgebraicGeometry.Space.finiteTypeQuasicoherentSubobjectCocone B S hS Y.obj Y.property
  (Stacks.AlgebraicGeometry.Space.definingIdealModule B S hS Y X)))
include hc

/-- The defining ideal of `X` on the chart cut out by an affine open of an étale chart is
contained in the supremum of those of the stages. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.definingIdealAt_le_iSup_subobjectStage {ι : Type*}
    (Gs : ι →
        Stacks.AlgebraicGeometry.Space.FiniteTypeQuasicoherentSubobject B S hS Y.obj Y.property (Stacks.AlgebraicGeometry.Space.definingIdealModule B S hS Y X))
    (hGs : ∀ G, ∃ i, Nonempty (G ⟶ Gs i)) (W : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj)
    (hW : IsAffine ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS Y.obj ⋙ Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj W)) :
    Stacks.AlgebraicGeometry.Space.definingIdealAt B S hS Y X (op W) ≤
      ⨆ i, Stacks.AlgebraicGeometry.Space.definingIdealAt B S hS Y (Stacks.AlgebraicGeometry.Space.subobjectStage (Gs i)) (op W) := by
  intro x hx
  obtain ⟨G, hG⟩ := Stacks.AlgebraicGeometry.Space.exists_mem_range_of_isAffine (Stacks.AlgebraicGeometry.Space.definingIdealModule B S hS Y X) hc hW ⟨x, hx⟩
  obtain ⟨i, ⟨f⟩⟩ := hGs G
  refine Submodule.mem_iSup_of_mem i ?_
  change x ∈ (Stacks.AlgebraicGeometry.Space.definingIdealSheaf B S hS Y (Stacks.AlgebraicGeometry.Space.subobjectStage (Gs i))).obj (op W)
  rw [Stacks.AlgebraicGeometry.Space.definingIdealSheaf_subobjectStage]
  exact Stacks.AlgebraicGeometry.Space.mem_subobjectIdeal f (op W) ⟨x, hx⟩ hG

omit hc in
/-- **The approximation of Stacks 0A0U**, built from the finite type quasi-coherent submodules of
the defining ideal sheaf of `X`: the stages are the closed subspaces they cut out, indexed by a
small model of the directed system of those submodules. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.closedSubspaceApproximationOfIsColimit :
    Stacks.AlgebraicGeometry.Space.ClosedSubspaceApproximation B S hS Y X := by
  classical
  let C := Stacks.AlgebraicGeometry.Space.FiniteTypeQuasicoherentSubobject B S hS Y.obj Y.property (Stacks.AlgebraicGeometry.Space.definingIdealModule B S hS Y X)
  have hfil : IsFiltered C := Stacks.AlgebraicGeometry.Space.isFiltered_finiteTypeQuasicoherentSubobject B S hS Y.obj Y.property _
  have : EssentiallySmall.{u} C :=
    Stacks.AlgebraicGeometry.Space.essentiallySmall_finiteTypeQuasicoherentSubobject B S hS Y.obj Y.property _
  let e := equivSmallModel.{u} C
  let Gs : SmallModel.{u} C → C := fun a => e.inverse.obj a
  let pre : Preorder (SmallModel.{u} C) := Preorder.lift fun a => (Gs a).obj
  have hle : ∀ G : C, G.obj ≤ (Gs (e.functor.obj G)).obj := fun G =>
    leOfHom (e.unitIso.hom.app G).hom
  have hdir : IsDirected (SmallModel.{u} C) (· ≤ ·) := ⟨fun a b =>
    ⟨e.functor.obj (IsFiltered.max (Gs a) (Gs b)),
      (leOfHom (IsFiltered.leftToMax (Gs a) (Gs b)).hom).trans (hle _),
      (leOfHom (IsFiltered.rightToMax (Gs a) (Gs b)).hom).trans (hle _)⟩⟩
  let Z : SmallModel.{u} C → Stacks.AlgebraicGeometry.Space.ClosedSubspaces B S hS Y.obj := fun a => Stacks.AlgebraicGeometry.Space.subobjectStage (Gs a)
  have hanti : ∀ ⦃i j : SmallModel.{u} C⦄, i ≤ j → (Z j).val ≤ (Z i).val := fun i j hij =>
    Stacks.AlgebraicGeometry.Space.le_of_definingIdealSheaf_le B S hS Y (Z j) (Z i) (by
      rw [Stacks.AlgebraicGeometry.Space.definingIdealSheaf_subobjectStage, Stacks.AlgebraicGeometry.Space.definingIdealSheaf_subobjectStage]
      exact Stacks.AlgebraicGeometry.Space.subobjectIdeal_mono (ObjectProperty.homMk (homOfLE hij)))
  have hXle : ∀ i, X.val ≤ (Z i).val := fun i =>
    Stacks.AlgebraicGeometry.Space.le_of_definingIdealSheaf_le B S hS Y X (Z i) (by
      rw [Stacks.AlgebraicGeometry.Space.definingIdealSheaf_subobjectStage]
      exact Stacks.AlgebraicGeometry.Space.subobjectIdeal_le _)
  have hsup : ∀ U, Stacks.AlgebraicGeometry.Space.etaleChartKer B S hS Y X U ≤ ⨆ i, Stacks.AlgebraicGeometry.Space.etaleChartKer B S hS Y (Z i) U := by
    intro U
    refine Stacks.AlgebraicGeometry.Scheme.IdealSheafData.le_of_forall_comap_ι_le fun A => ?_
    rw [← Stacks.AlgebraicGeometry.Space.definingIdealAt_chartOpens_eq B S hS Y X U A]
    refine (Stacks.AlgebraicGeometry.Space.definingIdealAt_le_iSup_subobjectStage hc Gs
      (fun G => ⟨e.functor.obj G, ⟨e.unitIso.hom.app G⟩⟩) ((Stacks.AlgebraicGeometry.Space.chartOpens B S hS U).obj A.val)
      A.property).trans (iSup_le fun i => ?_)
    rw [Stacks.AlgebraicGeometry.Space.definingIdealAt_chartOpens_eq]
    exact Scheme.IdealSheafData.comap_mono A.val.ι
      (le_iSup (fun i => Stacks.AlgebraicGeometry.Space.etaleChartKer B S hS Y (Z i) U) i) _
  let i₀ : SmallModel.{u} C := e.functor.obj hfil.nonempty.some
  exact
    { index := SmallModel.{u} C
      indexPreorder := pre
      point := i₀
      indexDirected := hdir
      stage := Z
      stage_antitone := hanti
      le_stage := hXle
      stage_isFinitePresentation := fun i => Stacks.AlgebraicGeometry.Space.isFinitePresentation_subobjectStage _
      isLimit := Stacks.AlgebraicGeometry.Space.isLimitClosedSubspaceCone B S hS i₀ (fun i => (Z i).val) hanti X.val hXle
        (Stacks.AlgebraicGeometry.Space.iInf_le_of_etaleChartKer_le_iSup B S hS Y Z X hsup) }

end Approximation

attribute [local instance] Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_definingIdealModule

variable (B S hS) in
/-- **Stacks 0A0U from Stacks 0829.**  Let `Y` be an algebraic space over a scheme `S` on which
every quasi-coherent module is the colimit of its finite type quasi-coherent submodules (the
conclusion of Stacks 0829, which holds when `Y` is quasi-compact and quasi-separated).  Then every
closed subspace `X ⊆ Y` is a directed inverse limit of closed subspaces of `Y` of finite
presentation over `Y`, the transition morphisms and the projections being closed immersions.

This is the source's proof: the ideal sheaf `𝓘` of `X` is the colimit of its finite type
quasi-coherent submodules `𝓘_i`, each cuts out a closed subspace `X_i = V(𝓘_i)` whose inclusion
is of finite presentation, and `X = lim X_i` because, on every affine étale chart, every section
of `𝓘` lies in some `𝓘_i`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.hasClosedSubspaceApproximation_of_isColimit_finiteTypeQuasicoherentSubobjectCocone
    (Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (h0829 : ∀ G : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS Y.obj Y.property, (Stacks.SheafOfModules.IsQuasicoherentOnSite G) →
      Nonempty (IsColimit (Stacks.AlgebraicGeometry.Space.finiteTypeQuasicoherentSubobjectCocone B S hS Y.obj Y.property G)))
    (X : Stacks.AlgebraicGeometry.Space.ClosedSubspaces B S hS Y.obj) : Stacks.AlgebraicGeometry.Space.HasClosedSubspaceApproximation B S hS Y X :=
  ⟨Stacks.AlgebraicGeometry.Space.closedSubspaceApproximationOfIsColimit
    (h0829 _ (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_definingIdealSheaf B S hS Y X)).some⟩

end AlgebraicGeometry.Space

end
