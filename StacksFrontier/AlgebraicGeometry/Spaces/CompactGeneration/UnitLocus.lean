module

public import StacksFrontier.AlgebraicGeometry.Spaces.ChartBasicOpenLocalization
public import StacksFrontier.AlgebraicGeometry.Spaces.ChartPushBaseChange
public import StacksFrontier.AlgebraicGeometry.Spaces.ChartSectionsKernel
public import StacksFrontier.AlgebraicGeometry.Spaces.CompactGeneration.AffineGenerator
public import StacksFrontier.AlgebraicGeometry.Spaces.FactorThroughOpenSubspace
public import StacksFrontier.AlgebraicGeometry.Spaces.FittingIdealGeometricStalk
public import StacksFrontier.AlgebraicGeometry.Spaces.FpqcOpenSubspaceDescent
public import StacksFrontier.AlgebraicGeometry.Spaces.MapDescent
public import StacksFrontier.AlgebraicGeometry.Spaces.OpenSubspaceCorrespondence
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.MayerVietoris
public import StacksFrontier.AlgebraicGeometry.Spaces.QuasiCompactSupport
public import StacksFrontier.AlgebraicGeometry.Spaces.SectionsWithSupportEtaleLocalHigher
public import StacksFrontier.AlgebraicGeometry.Spaces.SubspacePreimage
public import StacksFrontier.AlgebraicGeometry.Spaces.SupportedSectionsSubsheaf

/-!
# The intersection of an elementary distinguished square as a unit locus

Let `(U ⊆ W, f : V ⟶ W)` be an elementary distinguished square of algebraic spaces with `V`
affine, `U` quasi-compact and `W` quasi-separated, and let `P = U ×_W V`, an open subspace of `V`.
There are finitely many global functions `a₁, …, a_r` on `V` such that an étale chart of `V` lies
over `P` as soon as one of the `aᵢ` is a unit on it, and every étale chart of `P` is covered by
charts on which one of the `aᵢ` is a unit: `P` is the union of the loci `D(aᵢ)`.

The preimage of `U` in `V` is an open subspace whose inclusion is quasi-compact, so on the
terminal affine chart of `V` its complement is the zero locus of a finitely generated ideal
(Stacks 0859, part (1)); the `aᵢ` are generators of that ideal.

## Main results

* `AlgebraicGeometry.Space.exists_list_globalRing_unitLocus`: the list of global functions.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] Stacks.AlgebraicGeometry.Space.pointTopology

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Pullbacks of presheaves on `BigFppfOver B S hS`, given directly: instance search for them
times out under Lean v4.35.0. -/
local instance (priority := high) _root_.Stacks.AlgebraicGeometry.Space.hasPullbacks_presheaf_UnitLocus :
    HasPullbacks ((Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :=
  Limits.functorCategoryHasLimitsOfShape

local instance (priority := high) _root_.Stacks.AlgebraicGeometry.Space.hasPullback_presheaf_UnitLocus
    {X Y Z : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  (Stacks.AlgebraicGeometry.Space.hasPullbacks_presheaf_UnitLocus B S hS).has_limit _

/-- The ring of global functions on an algebraic space: compatible families of sections of the
structure sheaf of its small étale site. -/
local notation "globalRing" hX:max =>
  Stacks.Cohomology.SiteModules.GlobalSectionRing
    (Stacks.SheafOfModules.Tensor.ringSheaf
      (Stacks.AlgebraicGeometry.RingedSite.O (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite _ _ _ _ hX)))

/-- The global function on an algebraic space with a terminal étale chart `T` attached to a
regular function on `T`: its value on a chart is the restriction along the unique chart morphism
to `T`. -/
def _root_.Stacks.AlgebraicGeometry.Space.globalRingOfTerminal {F : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S hS F)
    {T : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS F} (hT : IsTerminal T) (x : Stacks.AlgebraicGeometry.Space.chartRing B S hS F hF T) :
    globalRing hF :=
  ⟨fun j => Stacks.AlgebraicGeometry.Space.chartRestrict (hF := hF) (hT.from (j.unop : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS F)) x,
    fun {j j'} g => by
    have h : (g.unop : (j'.unop : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS F) ⟶ j.unop) ≫
        hT.from (j.unop : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS F) = hT.from (j'.unop : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS F) :=
      hT.hom_ext _ _
    change Stacks.AlgebraicGeometry.Space.chartRestrict (hF := hF) (g.unop : (j'.unop : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS F) ⟶ j.unop)
      (Stacks.AlgebraicGeometry.Space.chartRestrict (hF := hF) (hT.from (j.unop : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS F)) x) =
      Stacks.AlgebraicGeometry.Space.chartRestrict (hF := hF) (hT.from (j'.unop : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS F)) x
    rw [← h]
    exact (RingHom.congr_fun (Stacks.AlgebraicGeometry.Space.chartRestrict_comp (hF := hF)
      (hT.from (j.unop : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS F))
      (g.unop : (j'.unop : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS F) ⟶ j.unop)) x).symm⟩

/-- The value of `globalRingOfTerminal` on a chart is the restriction along the morphism to the
terminal chart. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.globalRingOfTerminal_apply {F : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S hS F) {T : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS F} (hT : IsTerminal T)
    (x : Stacks.AlgebraicGeometry.Space.chartRing B S hS F hF T) (U : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS F) :
    (Stacks.AlgebraicGeometry.Space.globalRingOfTerminal B S hS hF hT x).val (op U) = Stacks.AlgebraicGeometry.Space.chartRestrict (hF := hF) (hT.from U) x :=
  rfl

section Square

variable {W : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} {V : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor W.obj} {fV : V ⟶ W.obj}
  (hsq : Stacks.AlgebraicGeometry.Space.IsElementaryDistinguishedSquare B S hS W.property Uo fV)

/-- The sieve on an étale chart `U'` of the intersection `U ×_W V` of an elementary distinguished
square of the charts over `U'` on which one of the global functions of a list on `V` is a unit. -/
def _root_.Stacks.AlgebraicGeometry.Space.unitLocusSieve (l : List (globalRing hsq.isAlgebraicSpace))
    (U' : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (Stacks.AlgebraicGeometry.Space.edsInter B S hS hsq).obj) : Sieve U' where
  arrows Y _ := ∃ a ∈ l, IsUnit (a.val (op ((Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS (Stacks.AlgebraicGeometry.Space.edsSnd B S hS hsq)
    (Stacks.AlgebraicGeometry.Space.isEtale_edsSnd B S hS hsq)).obj Y)))
  downward_closed := by
    rintro Y Z - ⟨a, ha, hu⟩ g
    refine ⟨a, ha, ?_⟩
    have h := a.property ((Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS (Stacks.AlgebraicGeometry.Space.edsSnd B S hS hsq)
        (Stacks.AlgebraicGeometry.Space.isEtale_edsSnd B S hS hsq)).map
      g).op
    exact h ▸ hu.map (((Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS V
      hsq.isAlgebraicSpace).O)).obj.map ((Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS (Stacks.AlgebraicGeometry.Space.edsSnd B S hS hsq)
        (Stacks.AlgebraicGeometry.Space.isEtale_edsSnd B S hS hsq)).map g).op).hom

variable (hZ : B.Contains (⊤_ Scheme.{u}))

/-- **The intersection of an elementary distinguished square is a finite union of unit loci of
global functions on the affine member.** Let `(U ⊆ W, f : V ⟶ W)` be an elementary distinguished
square with `V` affine, `U` quasi-compact and `W` quasi-separated, and `P = U ×_W V`. There is a
finite list of global functions on `V` such that
(a) an étale chart of `V` on which one of them is a unit lies over `P`, and
(b) every étale chart of `P` is covered by the charts over it on which one of them is a unit. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.exists_list_globalRing_unitLocus (hV : Stacks.AlgebraicGeometry.Space.IsAffineSpace B S hS V)
    (hU : Stacks.AlgebraicGeometry.Space.IsQuasiCompactSpace B S hS Uo.toFunctor)
    (hW : Stacks.AlgebraicGeometry.Space.IsAbsolutelyQuasiSeparated B S hS hZ W.obj) :
    ∃ l : List (globalRing hsq.isAlgebraicSpace),
      (∀ U : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS V, (∃ a ∈ l, IsUnit (a.val (op U))) →
        ∃ U' : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (Stacks.AlgebraicGeometry.Space.edsInter B S hS hsq).obj,
          Nonempty ((Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS (Stacks.AlgebraicGeometry.Space.edsSnd B S hS hsq)
            (Stacks.AlgebraicGeometry.Space.isEtale_edsSnd B S hS hsq)).obj U' ≅ U)) ∧
      ∀ U' : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (Stacks.AlgebraicGeometry.Space.edsInter B S hS hsq).obj,
        Stacks.AlgebraicGeometry.Space.unitLocusSieve B S hS hsq l U' ∈
          Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (Stacks.AlgebraicGeometry.Space.edsInter B S hS hsq).obj U' := by
  classical
  have hValg := hsq.isAlgebraicSpace
  let O := Uo.preimage fV
  have hO : Stacks.AlgebraicGeometry.Space.IsOpenSubspace B S hS O :=
    Stacks.AlgebraicGeometry.Space.isOpenSubspace_preimage B S hS fV Uo W.property hValg hsq.isOpenSubspace
  have hOqc : Stacks.AlgebraicGeometry.Space.IsQuasiCompact B S hS O.ι :=
    Stacks.AlgebraicGeometry.Space.isQuasiCompact_of_isPullback B S hS (Stacks.CategoryTheory.Subfunctor.isPullback_preimage fV Uo)
      (Stacks.AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace B S hS hZ W.property hW hU Uo.ι)
  let T := (Set.range (Stacks.AlgebraicGeometry.Space.pointsMap B S hS O.toFunctor O.ι))ᶜ
  have hT : IsClosed T :=
    (Stacks.AlgebraicGeometry.Space.isOpen_range_pointsMap_of_isOpenImmersion B S hS O.ι hO.2).isClosed_compl
  obtain ⟨T₀, hT₀, ⟨i⟩⟩ := hV
  let W₀ := Stacks.AlgebraicGeometry.Space.chartOfIso B S hS T₀ i
  have hW₀ : IsTerminal W₀ := Stacks.AlgebraicGeometry.Space.isTerminalChartOfIso T₀ i
  obtain ⟨I, ⟨gens, hgens⟩, hI⟩ := Stacks.AlgebraicGeometry.Space.exists_fg_ideal_zeroLocus_eq_preimage_chartPointsMap hValg hT
    hO (compl_compl _).symm hOqc W₀ hT₀
  let toG := Stacks.AlgebraicGeometry.Space.globalRingOfTerminal B S hS hValg hW₀
  let l := gens.toList.map toG
  have key : ∀ (U : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS V) (x : Stacks.AlgebraicGeometry.Space.chartScheme U),
      Stacks.AlgebraicGeometry.Space.chartPointsMap U x ∈ Set.range (Stacks.AlgebraicGeometry.Space.pointsMap B S hS O.toFunctor O.ι) ↔
        ∃ f ∈ gens, x ∈ (Stacks.AlgebraicGeometry.Space.chartScheme U).basicOpen ((toG f).val (op U)) := by
    intro U x
    rw [Stacks.AlgebraicGeometry.Space.chartPointsMap_comp (g := hW₀.from U) (x := x), ← Set.notMem_compl_iff]
    change ¬ (_ ∈ Stacks.AlgebraicGeometry.Space.chartPointsMap W₀ ⁻¹' T) ↔ _
    rw [hI, ← hgens, Scheme.zeroLocus_span, Scheme.mem_zeroLocus_iff]
    push Not
    refine exists_congr fun f => and_congr Iff.rfl ?_
    change _ ↔ x ∈ (Stacks.AlgebraicGeometry.Space.chartScheme U).basicOpen (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map
      ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS V).map (hW₀.from U))).appTop f)
    exact SetLike.ext_iff.1 (Scheme.preimage_basicOpen _ f) x
  refine ⟨l, ?_, fun U' => ?_⟩
  · rintro U ⟨a, ha, hu⟩
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ha
    have hbo := (Stacks.AlgebraicGeometry.Space.chartScheme U).basicOpen_of_isUnit hu
    have hpts : ∀ x, Stacks.AlgebraicGeometry.Space.chartPointsMap U x ∈ Set.range (Stacks.AlgebraicGeometry.Space.pointsMap B S hS O.toFunctor O.ι) :=
      fun x => (key U x).2 ⟨f, Finset.mem_toList.1 hf, by rw [hbo]; trivial⟩
    obtain ⟨g, hg⟩ := (Stacks.AlgebraicGeometry.Space.factorsThrough_openSubspace_iff_points B S hS hValg
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS _) O hO U.obj.hom).2 (by
        rintro _ ⟨y, rfl⟩
        have := hpts (Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph B S hS _ y)
        simpa [Stacks.AlgebraicGeometry.Space.chartPointsMap] using this)
    let ψ : yoneda.obj U.obj.left ⟶ (Stacks.AlgebraicGeometry.Space.edsInter B S hS hsq).obj :=
      pullback.lift (f := (Stacks.AlgebraicGeometry.Space.edsOpenHom B S hS hsq).hom) (g := (Stacks.AlgebraicGeometry.Space.edsEtaleHom B S hS hsq).hom)
        (g ≫ Uo.fromPreimage fV) U.obj.hom (by
          change (g ≫ Uo.fromPreimage fV) ≫ Uo.ι = U.obj.hom ≫ fV
          rw [Category.assoc, Subfunctor.fromPreimage_ι, ← Category.assoc, hg])
    have hψ : ψ ≫ (Stacks.AlgebraicGeometry.Space.edsSnd B S hS hsq).hom = U.obj.hom := pullback.lift_snd _ _ _
    let U' : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (Stacks.AlgebraicGeometry.Space.edsInter B S hS hsq).obj :=
      ⟨CostructuredArrow.mk ψ, Stacks.AlgebraicGeometry.Space.isEtaleChart_of_comp_etale B S hS (Stacks.AlgebraicGeometry.Space.edsSnd B S hS hsq)
        (Stacks.AlgebraicGeometry.Space.isEtale_edsSnd B S hS hsq) ψ (by rw [hψ]; exact U.property)⟩
    exact ⟨U', ⟨ObjectProperty.isoMk _ (CostructuredArrow.isoMk (Iso.refl _) (by
      change 𝟙 _ ≫ U.obj.hom = ψ ≫ (Stacks.AlgebraicGeometry.Space.edsSnd B S hS hsq).hom
      rw [hψ, Category.id_comp]))⟩⟩
  · let U := (Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS (Stacks.AlgebraicGeometry.Space.edsSnd B S hS hsq) (Stacks.AlgebraicGeometry.Space.isEtale_edsSnd B S hS hsq)).obj U'
    let r : (Stacks.AlgebraicGeometry.Space.edsInter B S hS hsq).obj ⟶ O.toFunctor :=
      (Stacks.CategoryTheory.Subfunctor.isPullback_preimage fV Uo).lift (pullback.fst _ _) (pullback.snd _ _)
        pullback.condition
    have hr : r ≫ O.ι = pullback.snd _ _ := IsPullback.lift_snd _ _ _ _
    have hfac : (U'.obj.hom ≫ r) ≫ O.ι = U.obj.hom := by
      rw [Category.assoc, hr]
      rfl
    have hrange := (Stacks.AlgebraicGeometry.Space.factorsThrough_openSubspace_iff_points B S hS hValg
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS _) O hO U.obj.hom).1 ⟨U'.obj.hom ≫ r, hfac⟩
    let Ω : gens → (Stacks.AlgebraicGeometry.Space.chartScheme U').Opens := fun f =>
      (Stacks.AlgebraicGeometry.Space.chartScheme U').basicOpen ((toG f.val).val (op U))
    have hΩ : ⨆ f, Ω f = ⊤ := by
      refine top_unique fun x _ => ?_
      obtain ⟨f, hf, hx⟩ := (key U x).1 (hrange ⟨_, rfl⟩)
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨f, hf⟩, hx⟩
    refine GrothendieckTopology.superset_covering _ ?_
      (Stacks.AlgebraicGeometry.Space.ofArrows_openChartInclusion_mem_topology B S hS _ U' Ω hΩ)
    rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
    intro f
    refine ⟨toG f.val, List.mem_map.2 ⟨f.val, Finset.mem_toList.2 f.property, rfl⟩, ?_⟩
    have hfrom : hW₀.from ((Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS (Stacks.AlgebraicGeometry.Space.edsSnd B S hS hsq)
        (Stacks.AlgebraicGeometry.Space.isEtale_edsSnd B S hS hsq)).obj (Stacks.AlgebraicGeometry.Space.openChart B S hS _ U' (Ω f))) =
        (Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS (Stacks.AlgebraicGeometry.Space.edsSnd B S hS hsq) (Stacks.AlgebraicGeometry.Space.isEtale_edsSnd B S hS hsq)).map
          (Stacks.AlgebraicGeometry.Space.openChartInclusion B S hS _ U' (Ω f)) ≫ hW₀.from U := hW₀.hom_ext _ _
    change IsUnit (Stacks.AlgebraicGeometry.Space.chartRestrict (hF := hValg) (hW₀.from ((Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS
      (Stacks.AlgebraicGeometry.Space.edsSnd B S hS hsq) (Stacks.AlgebraicGeometry.Space.isEtale_edsSnd B S hS hsq)).obj (Stacks.AlgebraicGeometry.Space.openChart B S hS _ U' (Ω f)))) f.val)
    have hc : Stacks.AlgebraicGeometry.Space.chartRestrict (hF := hValg) ((Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS (Stacks.AlgebraicGeometry.Space.edsSnd B S hS hsq)
        (Stacks.AlgebraicGeometry.Space.isEtale_edsSnd B S hS hsq)).map (Stacks.AlgebraicGeometry.Space.openChartInclusion B S hS _ U' (Ω f)) ≫ hW₀.from U)
          f.val = Stacks.AlgebraicGeometry.Space.chartRestrict (hF := hValg) ((Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS (Stacks.AlgebraicGeometry.Space.edsSnd B S hS hsq)
        (Stacks.AlgebraicGeometry.Space.isEtale_edsSnd B S hS hsq)).map (Stacks.AlgebraicGeometry.Space.openChartInclusion B S hS _ U' (Ω f)))
          (Stacks.AlgebraicGeometry.Space.chartRestrict (hF := hValg) (hW₀.from U) f.val) :=
      RingHom.congr_fun (Stacks.AlgebraicGeometry.Space.chartRestrict_comp (hF := hValg) _ _) _
    rw [hfrom]
    refine (congrArg IsUnit hc).mpr ?_
    refine Stacks.AlgebraicGeometry.Scheme.isUnit_of_basicOpen_eq_top (X := (Ω f).toScheme)
      (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS _).map
        (Stacks.AlgebraicGeometry.Space.openChartInclusion B S hS _ U' (Ω f)))).appTop (Stacks.AlgebraicGeometry.Space.chartRestrict (hF := hValg)
          (hW₀.from U) f.val)) ?_
    have hι := Stacks.AlgebraicGeometry.Space.toScheme_map_toOver_map_openChartInclusion B S hS _ U' (Ω f)
    change (Ω f).toScheme.basicOpen (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map
      ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS _).map (Stacks.AlgebraicGeometry.Space.openChartInclusion B S hS _ U' (Ω f)))).appTop _) = ⊤
    rw [hι]
    exact Stacks.AlgebraicGeometry.Space.basicOpen_appTop_ι_basicOpen _ _

end Square

end AlgebraicGeometry.Space

end
