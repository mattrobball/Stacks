module

public import StacksFrontier.AlgebraicGeometry.Spaces.GrothendieckExistence.EquivalencePort.ChartDirectImageTransport
public import StacksFrontier.AlgebraicGeometry.Spaces.ChartBaseChangeOpenInterchange
public import StacksFrontier.AlgebraicGeometry.Spaces.ChartBasicOpenLocalization
public import StacksFrontier.AlgebraicGeometry.Spaces.CoherentIrreducibleIdealInjection
public import StacksFrontier.AlgebraicGeometry.Spaces.ComplementChartDiagramCofinal
public import StacksFrontier.AlgebraicGeometry.Spaces.FactorThroughOpenSubspace
public import StacksFrontier.AlgebraicGeometry.Spaces.SubspacePreimage

/-!
# An isomorphism over the complement of `V(𝒦)`, read on an étale chart

Let `f : X ⟶ Y` be a representable morphism of algebraic spaces, `𝒦 ⊆ 𝒪_Y` the ideal of a closed
subspace `Z`, and suppose `f` is an isomorphism over the open complement `Y ∖ Z`.  Over an étale
chart `V` of `Y` with chart scheme `T`, the base change `f_V : V ×_Y X ⟶ T` is then an isomorphism
over the complement of `V(𝒦(V))` in `T`
(`AlgebraicGeometry.Space.C1573.isIso_chartBaseChangeSchemeHom_restrict_compl_support`).

For `g ∈ 𝒦(V)` the basic-open chart `D(g)` of `V` carries the unit ideal, so it maps into the unit
locus of `𝒦`, which is the point set of `Y ∖ Z`; it factors through `Y ∖ Z` by Stacks 03IE, and
the base change of `f` to it is a base change of the isomorphism over `Y ∖ Z`.  By the interchange
of chart base change and Zariski opens this base change is the restriction of `f_V` over `D(g)`,
and these opens cover the complement of `V(𝒦(V))`.
-/

namespace Stacks
namespace AlgebraicGeometry.Space.C1573
open scoped _root_.AlgebraicGeometry
end AlgebraicGeometry.Space.C1573

@[expose] public noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite

universe u

namespace AlgebraicGeometry.Space
open scoped _root_.AlgebraicGeometry

open _root_.Stacks.AlgebraicGeometry.Space.C1573
variable (B : BigFppfSite.{u}) (S : AlgebraicGeometry.Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : yoneda.relativelyRepresentable f.hom)
  (K : (SheafOfModules.unit
    ((Stacks.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS Y.obj Y.property).O))).Submodule)
  (Z : ClosedSubspaces B S hS Y.obj) (hZ : definingIdealSheaf B S hS Y Z = K)
  (hiso : IsIso ((openComplement B S hS Z.val).fromPreimage f.hom))
  (V : SmallEtale B S hS Y.obj) [AlgebraicGeometry.IsAffine (chartScheme V)]

include hZ hiso in
/-- If an étale chart of `Y` carries the unit ideal of `𝒦`, the base change of `f` to it is an
isomorphism. -/
theorem C1573.isIso_chartBaseChangeSchemeHom_of_eq_top (W : SmallEtale B S hS Y.obj)
    (hW : K.obj (op W) = ⊤) : IsIso (chartBaseChangeSchemeHom B S hS f hf W) := by
  have hpts : Set.range (pointsMap B S hS (yoneda.obj W.obj.left) W.obj.hom) ⊆
      Set.range (pointsMap B S hS (openComplement B S hS Z.val).toFunctor
        (openComplement B S hS Z.val).ι) := by
    rw [range_pointsMap_ι_openComplement_eq_idealUnitLocus, hZ]
    exact range_subset_idealUnitLocus_of_eq_top B S hS Y K W hW
  obtain ⟨ℓ, hℓ⟩ := (factorsThrough_openSubspace_iff_points B S hS Y.property
    (isAlgebraicSpace_yoneda B S hS W.obj.left) (openComplement B S hS Z.val)
    (isOpenSubspace_openComplement B S hS Y.property Z.val Z.property) W.obj.hom).2 hpts
  have hs : IsPullback (hf.fst W.obj.hom) (yoneda.map (hf.snd W.obj.hom)) f.hom
      (ℓ ≫ (openComplement B S hS Z.val).ι) := hℓ.symm ▸ hf.isPullback W.obj.hom
  have ht := (CategoryTheory.Subfunctor.isPullback_preimage f.hom (openComplement B S hS Z.val)).flip
  have hleft := IsPullback.of_right' hs ht
  have : IsIso (yoneda.map (hf.snd W.obj.hom)) := hleft.isIso_snd_of_isIso
  have : IsIso (hf.snd W.obj.hom) := isIso_of_reflects_iso _ yoneda
  exact Functor.map_isIso (BigFppfOver.toScheme B S hS) (hf.snd W.obj.hom)

omit [AlgebraicGeometry.IsAffine (chartScheme V)] in
/-- If the base change of `f` to the chart cut out by a Zariski open `O` of the chart scheme of
`V` is an isomorphism, so is the restriction of `f_V` over `O`. -/
theorem C1573.isIso_morphismRestrict_of_isIso_openChart (O : (chartScheme V).Opens)
    (h : IsIso (chartBaseChangeSchemeHom B S hS f hf (openChart B S hS Y.obj V O))) :
    IsIso (chartBaseChangeSchemeHom B S hS f hf V ∣_ O) := by
  have h1 := congrArg (BigFppfOver.toScheme B S hS).map
    (smallBaseChangeOpenChartLeftIso_hom_comp_projection B S hS f hf V O)
  rw [Functor.map_comp] at h1
  have h2 : (BigFppfOver.toScheme B S hS).map (openChartSmallBaseChangeProjection B S hS f hf V O) =
      chartBaseChangeSchemeHom B S hS f hf V ∣_ O := rfl
  rw [h2] at h1
  have h3 : IsIso ((BigFppfOver.toScheme B S hS).map
      (smallBaseChangeOpenChartLeftIso B S hS f hf V O).hom ≫
        chartBaseChangeSchemeHom B S hS f hf V ∣_ O) :=
    (congrArg (fun k => IsIso k) h1).mpr h
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _
    ((BigFppfOver.toScheme B S hS).mapIso
      (smallBaseChangeOpenChartLeftIso B S hS f hf V O)).isIso_hom h3

include hZ hiso in
/-- `f_V` is an isomorphism over the complement of `V(𝒦(V))`. -/
theorem C1573.isIso_chartBaseChangeSchemeHom_restrict_compl_support :
    IsIso (chartBaseChangeSchemeHom B S hS f hf V ∣_
      (AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop (chartTopIdeal B S hS V K)).support.compl) := by
  have hsupp : ∀ x : chartScheme V, x ∈ (AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop
      (chartTopIdeal B S hS V K)).support ↔
        ∀ g ∈ chartTopIdeal B S hS V K, x ∉ (chartScheme V).basicOpen g := fun x => by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨⊤, AlgebraicGeometry.isAffineOpen_top _⟩) trivial,
      Stacks.Coherent.ofIdealTop_ideal_top, AlgebraicGeometry.Scheme.mem_zeroLocus_iff]
    rfl
  have hD : ∀ g ∈ chartTopIdeal B S hS V K, (chartScheme V).basicOpen g ≤
      (AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop (chartTopIdeal B S hS V K)).support.compl :=
    fun g hg y hy hys => (hsupp y).1 hys g hg hy
  have hDiso : ∀ g ∈ chartTopIdeal B S hS V K,
      IsIso (chartBaseChangeSchemeHom B S hS f hf V ∣_ (chartScheme V).basicOpen g) := by
    intro g hg
    refine isIso_morphismRestrict_of_isIso_openChart B S hS f hf V _ ?_
    refine isIso_chartBaseChangeSchemeHom_of_eq_top B S hS f hf K Z hZ hiso _ ?_
    exact Ideal.eq_top_of_isUnit_mem _ (K.map_mem (openChartInclusion B S hS Y.obj V _).op hg)
      (isUnit_chartRestrict_openChartInclusion_basicOpen B S hS Y.property V ‹_› g)
  rw [← MorphismProperty.isomorphisms.iff]
  refine AlgebraicGeometry.IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict fun x => ?_
  obtain ⟨g, hg, hx⟩ : ∃ g ∈ chartTopIdeal B S hS V K, x.val ∈ (chartScheme V).basicOpen g := by
    by_contra hcon
    push Not at hcon
    exact x.property ((hsupp x.val).2 hcon)
  refine ⟨(AlgebraicGeometry.Scheme.Opens.ι _) ⁻¹ᵁ (chartScheme V).basicOpen g, hx, ?_⟩
  have hU : AlgebraicGeometry.Scheme.Opens.ι (X := chartScheme V)
      (AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop (chartTopIdeal B S hS V K)).support.compl ''ᵁ
      (AlgebraicGeometry.Scheme.Opens.ι (X := chartScheme V)
        (AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop (chartTopIdeal B S hS V K)).support.compl ⁻¹ᵁ
        (chartScheme V).basicOpen g) = (chartScheme V).basicOpen g := by
    rw [AlgebraicGeometry.Scheme.Hom.image_preimage_eq_opensRange_inf, AlgebraicGeometry.Scheme.Opens.opensRange_ι]
    exact inf_eq_right.2 (hD g hg)
  refine ((MorphismProperty.isomorphisms AlgebraicGeometry.Scheme).arrow_mk_iso_iff
    (AlgebraicGeometry.morphismRestrictRestrict _ _ _ ≪≫ AlgebraicGeometry.morphismRestrictEq _ hU)).2 ?_
  exact (MorphismProperty.isomorphisms.iff _).2 (hDiso g hg)

end AlgebraicGeometry.Space

end
end Stacks
