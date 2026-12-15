module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.FiniteLimitsSets
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.ColimitOfConstructibles
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.InverseImage
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.WeakSerreAbelian
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.InverseImage
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.SplitSections
public import StacksFrontier.AlgebraicGeometry.Topologies.BigEtale.SmallEtaleFunctoriality
public import StacksFrontier.AlgebraicGeometry.Topologies.Etale.Limits
public import StacksFrontier.CategoryTheory.Sites.DisjointCoverSections
public import StacksFrontier.CategoryTheory.Sites.SheafFanOfSections
public import StacksCore.Tactic.StacksAttribute

/-!
# The direct image along a split étale morphism preserves constructible sheaves

Let `p : T ⟶ S` be an étale morphism of a big étale site which is *split*: it carries sheet data
`Stacks.Etale.IsSplitOver (B.inclusion.map p) (𝟙 S)`, that is finitely many sections `S ⟶ T` of
`p` through which every `S`-point of `T` factors locally on its source and which are pairwise
disjoint. Then the direct image along `p` of a sheaf on the small étale site of `T` is the
product, over the sheets, of its restrictions along them; and since restriction along a sheet is
inverse image (Stacks 03S3), which preserves constructibility (Stacks 095G), the direct image of
a constructible sheaf along a split `p` is constructible.

Indeed on sections over an object `V` of the small étale site of `S` the direct image is the
sections of the sheaf over `V ×_S T`, and the sheets base change to a family of pairwise disjoint
open immersions `V ⟶ V ×_S T` covering `V ×_S T`; over such a family the sections of a sheaf are
a product, with no compatibility condition to impose.

## Main results

* `AlgebraicGeometry.splitSheetGraph` — the section of the base change of `V` along `p` cut out by
  a sheet, natural in `V`.
* `AlgebraicGeometry.isLimitFanSplitPushforward` and
  `AlgebraicGeometry.splitPushforwardIsoProduct` — the direct image along `p`, with its
  restriction maps to the sheets, is a product of the restrictions along the sheets; the second
  states this as an isomorphism with a limit over the discrete category of sheets.
* `AlgebraicGeometry.isConstructibleFiniteSheaf_splitSheetRestriction` and
  `AlgebraicGeometry.isConstructibleModuleSheaf_splitSheetRestriction` — restriction along a sheet
  preserves constructibility.
* `AlgebraicGeometry.isConstructibleSetSheaf_splitPushforward`,
  `AlgebraicGeometry.isConstructibleAbelianSheaf_splitPushforward` and
  `AlgebraicGeometry.isConstructibleModuleSheaf_splitPushforward` — the direct image along a split
  étale morphism preserves constructible sheaves of sets, of abelian groups, and of modules over a
  Noetherian ring.
* `CategoryTheory.ObjectProperty.isClosedUnderFiniteProducts_of_isWeakSerreClass` — a weak Serre
  class in an abelian category is closed under finite products, which is how the abelian and module
  cases use Stacks 03RZ (2) and (3).

## What remains for Stacks 095H, and why no tag appears here

**No `@[stacks 095H]` attribute appears in this file.** Tag 095H asserts that the direct image
along a *finite étale* morphism preserves constructible sheaves, and splitness is strictly
stronger than what a finite étale morphism satisfies: by Stacks 04HN, in the form
`Stacks.Etale.exists_isSplitOver`, a finite étale morphism carries sheet data only over an étale
neighbourhood of each point of the base, not over the base itself. Three further steps are needed
to get from what is proved here to 095H, and none of them is carried out in this file:

* the reduction of constructibility to an open cover of the base, Stacks 095F, available as
  `AlgebraicGeometry.isConstructibleFiniteSheaf_of_openCover` and
  `AlgebraicGeometry.isConstructibleModuleSheaf_of_openCover`;
* the identification of the restriction of a direct image with the direct image of a restriction,
  `AlgebraicGeometry.smallEtaleRestrictionPushforwardBaseChangeIso`, which is what carries the
  hypothesis across the étale neighbourhood;
* the descent of constructibility along a surjective morphism, Stacks 095Q, which is what turns a
  statement holding on an étale cover of the base into one holding on the base. This is the step
  that genuinely needs more than Zariski-local information, because the trivialization of Stacks
  04HN is étale-local and not Zariski-local.

Finiteness of `p` is *not* assumed here: sheet data already provides a finite index set, so the
split case needs only étaleness. The hypotheses that are assumed are assumed in full — the
Noetherian hypothesis on the coefficient ring of the module case is the one carried by
`AlgebraicGeometry.IsConstructibleModuleSheaf` itself and is not dropped.

## Implementation notes

In this site flavour one object has several non-syntactic spellings: the underlying scheme of
`(smallEtaleBaseChange B p).obj V` is the fibre product `pullback V.obj.hom p` under a different
name, and the domain of `smallEtalePostcompose B T.1 T.property U` spells the base as
`U.obj.left`. The elaborator identifies these, but `rw` and `simp` match syntactically and so
cannot be relied on for the associativity steps; those are therefore chained in term mode, as in
`AlgebraicGeometry.map_smallEtaleLiftGraph_eq`. The one place where this matters in a naturality
square is reduced to a single projection by
`AlgebraicGeometry.smallEtaleBaseChange_hom_ext`: a morphism of the site into a base change is
determined by its first component, the second being its own structure morphism.

`Stacks.Etale.IsSplitOver.baseChangeOfId` repeats `Stacks.Etale.IsSplitOver.comp` for the identity
of the base, so that the base-changed sheets are literally `g ≫ sheet i` rather than carrying a
trailing identity; the composite spelling is what the fibre-product comparisons have to match.

## References

* [Stacks Project, Tag 095H](https://stacks.math.columbia.edu/tag/095H)
* [Stacks Project, Tag 04HN](https://stacks.math.columbia.edu/tag/04HN)
* [Stacks Project, Tag 03S3](https://stacks.math.columbia.edu/tag/03S3)
* [Stacks Project, Tag 03RZ](https://stacks.math.columbia.edu/tag/03RZ)
* [Stacks Project, Tag 095G](https://stacks.math.columbia.edu/tag/095G)
-/

attribute [local instance high]
  Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u w r t

namespace Stacks.Etale

/-- Sheet data over the identity of the base is sheet data over an arbitrary morphism to the
base, by composing the sheets with it. This is `Stacks.Etale.IsSplitOver.comp` in the special
case of the identity, rebuilt so that the base morphism appears without a trailing identity. -/
public def IsSplitOver.baseChangeOfId {X S : AlgebraicGeometry.Scheme.{u}} {f : X ⟶ S}
    (h : IsSplitOver f (𝟙 S)) {V : AlgebraicGeometry.Scheme.{u}} (g : V ⟶ S) :
    IsSplitOver f g where
  I := h.I
  finite_I := h.finite_I
  sheet i := g ≫ h.sheet i
  sheet_comp i := by rw [Category.assoc, h.sheet_comp, Category.comp_id]
  exists_openCover := by
    intro Z z b hb
    obtain ⟨κ, Y, pr, hpr, idx, hcov, hfac⟩ :=
      h.exists_openCover (z ≫ g) b (by rwa [Category.comp_id])
    exact ⟨κ, Y, pr, hpr, idx, hcov, fun k ↦ by simpa only [Category.assoc] using hfac k⟩
  isEmpty_of_sheet_eq := by
    intro Z z i j hij hz
    exact h.isEmpty_of_sheet_eq (z ≫ g) hij (by simpa only [Category.assoc] using hz)

end Stacks.Etale

namespace AlgebraicGeometry

open Stacks.EtaleCohomology

variable (B : Stacks.AlgebraicGeometry.BigEtaleSite.{u}) {S T : B.Scheme} (p : T ⟶ S)

/-- **A morphism of the small étale site into a base change is determined by its first
component.** Its second component is its own structure morphism, because it is a morphism over
the base of the base change. -/
public theorem _root_.Stacks.AlgebraicGeometry.smallEtaleBaseChange_hom_ext {V : Stacks.AlgebraicGeometry.SmallEtale B S.obj S.property}
    {W : Stacks.AlgebraicGeometry.SmallEtale B T.obj T.property} {a b : W ⟶ (Stacks.AlgebraicGeometry.smallEtaleBaseChange B p).obj V}
    (h : a.hom.left ≫ pullback.fst V.obj.hom p = b.hom.left ≫ pullback.fst V.obj.hom p) :
    a = b :=
  (Stacks.AlgebraicGeometry.SmallEtale.inclusion B T.obj T.property).map_injective <|
    Over.OverMorphism.ext (pullback.hom_ext h ((Over.w a.hom).trans (Over.w b.hom).symm))

/-- The fibre square of schemes exhibiting the base change of `V` along `p`. -/
public theorem _root_.Stacks.AlgebraicGeometry.isPullback_splitBaseChange (V : Stacks.AlgebraicGeometry.SmallEtale B S.obj S.property) :
    IsPullback (B.inclusion.map (pullback.snd V.obj.hom p))
      (B.inclusion.map (pullback.fst V.obj.hom p)) (B.inclusion.map p)
      (B.inclusion.map V.obj.hom) :=
  (IsPullback.of_hasPullback V.obj.hom p).flip.map B.inclusion

section Sheets

variable (hsp : Stacks.Etale.IsSplitOver (B.inclusion.map p) (𝟙 (B.inclusion.obj S)))

/-- A sheet of global sheet data for `p`, read as a morphism of the big étale site. -/
public def _root_.Stacks.AlgebraicGeometry.splitSheet (i : hsp.I) : S ⟶ T := ObjectProperty.homMk (hsp.sheet i)

/-- The underlying morphism of schemes of a sheet is the sheet. -/
public theorem _root_.Stacks.AlgebraicGeometry.inclusion_map_splitSheet (i : hsp.I) :
    B.inclusion.map (Stacks.AlgebraicGeometry.splitSheet B p hsp i) = hsp.sheet i := rfl

/-- A sheet is a section of `p`. -/
public theorem _root_.Stacks.AlgebraicGeometry.splitSheet_comp (i : hsp.I) : Stacks.AlgebraicGeometry.splitSheet B p hsp i ≫ p = 𝟙 S := by
  apply B.inclusion.map_injective
  rw [Functor.map_comp, CategoryTheory.Functor.map_id, Stacks.AlgebraicGeometry.inclusion_map_splitSheet]
  exact hsp.sheet_comp i

variable [Etale (B.inclusion.map p)]

/-- A sheet is étale, being a section of an étale morphism. -/
public theorem _root_.Stacks.AlgebraicGeometry.etale_splitSheet (i : hsp.I) :
    Etale (B.inclusion.map (Stacks.AlgebraicGeometry.splitSheet B p hsp i)) := by
  have : Etale (B.inclusion.map (Stacks.AlgebraicGeometry.splitSheet B p hsp i) ≫ B.inclusion.map p) := by
    rw [← Functor.map_comp, Stacks.AlgebraicGeometry.splitSheet_comp, CategoryTheory.Functor.map_id]
    infer_instance
  exact Etale.of_comp _ (B.inclusion.map p)

attribute [local instance] Stacks.AlgebraicGeometry.etale_splitSheet

/-- Restriction along a sheet, as a functor between the small étale sites: an étale scheme over
`S` becomes one over `T` by composing with the sheet. -/
public abbrev _root_.Stacks.AlgebraicGeometry.splitSheetFunctor (i : hsp.I) :
    Stacks.AlgebraicGeometry.SmallEtale B S.obj S.property ⥤ Stacks.AlgebraicGeometry.SmallEtale B T.obj T.property :=
  Stacks.AlgebraicGeometry.smallEtalePostcompose B T.obj T.property (Stacks.AlgebraicGeometry.SmallEtale.ofEtaleHom B (Stacks.AlgebraicGeometry.splitSheet B p hsp i))

/-- Restriction along a sheet is continuous, by Stacks 03S3. -/
public instance _root_.Stacks.AlgebraicGeometry.isContinuous_splitSheetFunctor (i : hsp.I) :
    (Stacks.AlgebraicGeometry.splitSheetFunctor B p hsp i).IsContinuous
      (Stacks.AlgebraicGeometry.SmallEtale.topology B S.obj S.property) (Stacks.AlgebraicGeometry.SmallEtale.topology B T.obj T.property) :=
  Stacks.AlgebraicGeometry.isContinuous_smallEtalePostcompose_ofEtaleHom B (Stacks.AlgebraicGeometry.splitSheet B p hsp i)

/-- **The graph of a sheet.** The sheet turns an étale scheme `V` over `S` into one over `T`,
and the identity of `V` together with that structure morphism is a section of the base change of
`V` along `p`. It is natural in `V`. -/
public def _root_.Stacks.AlgebraicGeometry.splitSheetGraph (i : hsp.I) :
    Stacks.AlgebraicGeometry.splitSheetFunctor B p hsp i ⟶ Stacks.AlgebraicGeometry.smallEtaleBaseChange B p where
  app V := Stacks.AlgebraicGeometry.smallEtaleBaseChangeLift B p V _ (𝟙 V.obj.left) (by
    change 𝟙 V.obj.left ≫ V.obj.hom = (V.obj.hom ≫ Stacks.AlgebraicGeometry.splitSheet B p hsp i) ≫ p
    rw [Category.id_comp, Category.assoc, Stacks.AlgebraicGeometry.splitSheet_comp, Category.comp_id])
  naturality V V' k := by
    refine Stacks.AlgebraicGeometry.smallEtaleBaseChange_hom_ext B p ?_
    have hL : ((Stacks.AlgebraicGeometry.splitSheetFunctor B p hsp i).map k ≫
        Stacks.AlgebraicGeometry.smallEtaleBaseChangeLift B p V' ((Stacks.AlgebraicGeometry.splitSheetFunctor B p hsp i).obj V')
          (𝟙 V'.obj.left) (by
            change 𝟙 V'.obj.left ≫ V'.obj.hom = (V'.obj.hom ≫ Stacks.AlgebraicGeometry.splitSheet B p hsp i) ≫ p
            rw [Category.id_comp, Category.assoc, Stacks.AlgebraicGeometry.splitSheet_comp,
              Category.comp_id])).hom.left ≫ pullback.fst V'.obj.hom p = k.hom.left :=
      (Category.assoc _ _ _).trans
        ((congrArg (fun m => k.hom.left ≫ m) (pullback.lift_fst _ _ _)).trans
          (Category.comp_id _))
    refine hL.trans (Eq.symm ?_)
    have h₂ : ((Stacks.AlgebraicGeometry.smallEtaleBaseChange B p).map k).hom.left ≫ pullback.fst V'.obj.hom p =
        pullback.fst V.obj.hom p ≫ k.hom.left := pullback.lift_fst _ _ _
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (fun m => _ ≫ m) h₂).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (fun m => m ≫ k.hom.left) (pullback.lift_fst _ _ _)).trans
      (Category.id_comp _)

/-- **The graph of a sheet is the section of the base change determined by that sheet.** Both
are the lift into the fibre product with first component the identity and second component the
structure morphism composed with the sheet. -/
public theorem _root_.Stacks.AlgebraicGeometry.toScheme_map_splitSheetGraph (i : hsp.I) (V : Stacks.AlgebraicGeometry.SmallEtale B S.obj S.property) :
    (Stacks.AlgebraicGeometry.SmallEtale.toScheme B T.obj T.property).map ((Stacks.AlgebraicGeometry.splitSheetGraph B p hsp i).app V) =
      (hsp.baseChangeOfId (B.inclusion.map V.obj.hom)).sectionOfIsPullback
        (Stacks.AlgebraicGeometry.isPullback_splitBaseChange B p V) i := by
  refine (Stacks.AlgebraicGeometry.isPullback_splitBaseChange B p V).hom_ext ?_ ?_
  · refine Eq.trans ?_
      ((hsp.baseChangeOfId (B.inclusion.map V.obj.hom)).sectionOfIsPullback_comp_fst
        (Stacks.AlgebraicGeometry.isPullback_splitBaseChange B p V) i).symm
    exact (B.inclusion.map_comp _ _).symm.trans
      ((congrArg B.inclusion.map (pullback.lift_snd _ _ _)).trans (B.inclusion.map_comp _ _))
  · refine Eq.trans ?_
      ((hsp.baseChangeOfId (B.inclusion.map V.obj.hom)).sectionOfIsPullback_comp_snd
        (Stacks.AlgebraicGeometry.isPullback_splitBaseChange B p V) i).symm
    exact (B.inclusion.map_comp _ _).symm.trans
      ((congrArg B.inclusion.map (pullback.lift_fst _ _ _)).trans
        (CategoryTheory.Functor.map_id _ _))

/-- The graph of a sheet is a monomorphism of the small étale site: it is split by the first
projection of the fibre product on underlying schemes, and the site is faithful over schemes. -/
public theorem _root_.Stacks.AlgebraicGeometry.mono_splitSheetGraph (i : hsp.I) (V : Stacks.AlgebraicGeometry.SmallEtale B S.obj S.property) :
    Mono ((Stacks.AlgebraicGeometry.splitSheetGraph B p hsp i).app V) := by
  have : IsSplitMono ((Stacks.AlgebraicGeometry.splitSheetGraph B p hsp i).app V).hom.left :=
    IsSplitMono.mk' ⟨pullback.fst V.obj.hom p, pullback.lift_fst _ _ _⟩
  refine ⟨fun {Z} a b hab => ?_⟩
  apply (Stacks.AlgebraicGeometry.SmallEtale.inclusion B T.obj T.property).map_injective
  apply Over.OverMorphism.ext
  refine (cancel_mono ((Stacks.AlgebraicGeometry.splitSheetGraph B p hsp i).app V).hom.left).1 ?_
  exact congrArg (fun m : Z ⟶ (Stacks.AlgebraicGeometry.smallEtaleBaseChange B p).obj V => m.hom.left) hab

/-- **The graphs of the sheets cover the base change.** Every point of `V ×_S T` lies on the
graph of some sheet, so the graphs form a covering family of the small étale site. -/
public theorem _root_.Stacks.AlgebraicGeometry.splitSheetGraph_mem_topology (V : Stacks.AlgebraicGeometry.SmallEtale B S.obj S.property) :
    Sieve.ofArrows (fun i => (Stacks.AlgebraicGeometry.splitSheetFunctor B p hsp i).obj V)
        (fun i => (Stacks.AlgebraicGeometry.splitSheetGraph B p hsp i).app V) ∈
      Stacks.AlgebraicGeometry.SmallEtale.topology B T.obj T.property ((Stacks.AlgebraicGeometry.smallEtaleBaseChange B p).obj V) := by
  refine ofArrows_mem_topology B T.property _ _ fun x => ?_
  obtain ⟨i, hi⟩ := Stacks.Etale.IsSplitOver.exists_mem_range_sectionOfIsPullback
    (hsp.baseChangeOfId (B.inclusion.map V.obj.hom)) (Stacks.AlgebraicGeometry.isPullback_splitBaseChange B p V) x
  refine ⟨(i : hsp.I), ?_⟩
  rwa [Stacks.AlgebraicGeometry.toScheme_map_splitSheetGraph B p hsp (i : hsp.I) V]

/-- **The graphs of two distinct sheets are disjoint.** An object of the small étale site mapping
to the base change through both graphs has empty underlying scheme, because the two sheets then
agree on it; so it is covered by the empty sieve. -/
public theorem _root_.Stacks.AlgebraicGeometry.splitSheetGraph_bot_mem_topology (V : Stacks.AlgebraicGeometry.SmallEtale B S.obj S.property)
    (i j : hsp.I) (hij : i ≠ j) {Z : Stacks.AlgebraicGeometry.SmallEtale B T.obj T.property}
    (gi : Z ⟶ (Stacks.AlgebraicGeometry.splitSheetFunctor B p hsp i).obj V)
    (gj : Z ⟶ (Stacks.AlgebraicGeometry.splitSheetFunctor B p hsp j).obj V)
    (hg : gi ≫ (Stacks.AlgebraicGeometry.splitSheetGraph B p hsp i).app V = gj ≫ (Stacks.AlgebraicGeometry.splitSheetGraph B p hsp j).app V) :
    (⊥ : Sieve Z) ∈ Stacks.AlgebraicGeometry.SmallEtale.topology B T.obj T.property Z := by
  refine bot_mem_topology B T.property ?_
  refine Stacks.Etale.IsSplitOver.isEmpty_of_mem_two_sections
    (hsp.baseChangeOfId (B.inclusion.map V.obj.hom)) (Stacks.AlgebraicGeometry.isPullback_splitBaseChange B p V) hij
    ((Stacks.AlgebraicGeometry.SmallEtale.toScheme B T.obj T.property).map gi ≫
      (hsp.baseChangeOfId (B.inclusion.map V.obj.hom)).sectionOfIsPullback
        (Stacks.AlgebraicGeometry.isPullback_splitBaseChange B p V) i)
    ((Stacks.AlgebraicGeometry.SmallEtale.toScheme B T.obj T.property).map gi) rfl
    ((Stacks.AlgebraicGeometry.SmallEtale.toScheme B T.obj T.property).map gj) ?_
  have hmid : (Stacks.AlgebraicGeometry.SmallEtale.toScheme B T.obj T.property).map gj ≫
        (Stacks.AlgebraicGeometry.SmallEtale.toScheme B T.obj T.property).map ((Stacks.AlgebraicGeometry.splitSheetGraph B p hsp j).app V) =
      (Stacks.AlgebraicGeometry.SmallEtale.toScheme B T.obj T.property).map gi ≫
        (Stacks.AlgebraicGeometry.SmallEtale.toScheme B T.obj T.property).map ((Stacks.AlgebraicGeometry.splitSheetGraph B p hsp i).app V) :=
    ((Stacks.AlgebraicGeometry.SmallEtale.toScheme B T.obj T.property).map_comp _ _).symm.trans
      ((congrArg (Stacks.AlgebraicGeometry.SmallEtale.toScheme B T.obj T.property).map hg.symm).trans
        ((Stacks.AlgebraicGeometry.SmallEtale.toScheme B T.obj T.property).map_comp _ _))
  refine (congrArg (fun m => (Stacks.AlgebraicGeometry.SmallEtale.toScheme B T.obj T.property).map gj ≫ m)
    (Stacks.AlgebraicGeometry.toScheme_map_splitSheetGraph B p hsp j V).symm).trans (hmid.trans ?_)
  exact congrArg (fun m => (Stacks.AlgebraicGeometry.SmallEtale.toScheme B T.obj T.property).map gi ≫ m)
    (Stacks.AlgebraicGeometry.toScheme_map_splitSheetGraph B p hsp i V)

variable (A : Type w) [Category.{v} A]

/-- **The sections of a sheaf over a base change along a split morphism are a product.** The
graphs of the sheets are a pairwise disjoint covering family, over which a family of sections
glues uniquely. -/
public def _root_.Stacks.AlgebraicGeometry.isLimitFanSplitSections
    (F : Sheaf (Stacks.AlgebraicGeometry.SmallEtale.topology B T.obj T.property) A)
    (V : Stacks.AlgebraicGeometry.SmallEtale B S.obj S.property) :
    IsLimit (Fan.mk (F.obj.obj (op ((Stacks.AlgebraicGeometry.smallEtaleBaseChange B p).obj V)))
      fun i => F.obj.map ((Stacks.AlgebraicGeometry.splitSheetGraph B p hsp i).app V).op) :=
  (Stacks.CategoryTheory.Presheaf.IsSheaf.isLimitFanSectionsOfDisjointArrows F.property _
    (Stacks.AlgebraicGeometry.splitSheetGraph_mem_topology B p hsp V)
    (fun i => Stacks.AlgebraicGeometry.mono_splitSheetGraph B p hsp i V)
    (fun i j hij _ gi gj hg => Stacks.AlgebraicGeometry.splitSheetGraph_bot_mem_topology B p hsp V i j hij gi gj hg))

/-- Restriction of a sheaf on `T` along a sheet: the direct image of composition with the
sheet, which is the inverse image along it by Stacks 03S3. -/
public abbrev _root_.Stacks.AlgebraicGeometry.splitSheetRestriction (i : hsp.I) :
    Sheaf (Stacks.AlgebraicGeometry.SmallEtale.topology B T.obj T.property) A ⥤
      Sheaf (Stacks.AlgebraicGeometry.SmallEtale.topology B S.obj S.property) A :=
  (Stacks.AlgebraicGeometry.splitSheetFunctor B p hsp i).sheafPushforwardContinuous A
    (Stacks.AlgebraicGeometry.SmallEtale.topology B S.obj S.property) (Stacks.AlgebraicGeometry.SmallEtale.topology B T.obj T.property)

/-- The restriction map from the direct image along `p` to the restriction along a sheet, given
by restricting a section along the graph of the sheet. -/
public def _root_.Stacks.AlgebraicGeometry.splitPushforwardLeg (F : Sheaf (Stacks.AlgebraicGeometry.SmallEtale.topology B T.obj T.property) A)
    (i : hsp.I) :
    (B.smallPushforward p A).obj F ⟶ (Stacks.AlgebraicGeometry.splitSheetRestriction B p hsp A i).obj F :=
  (Functor.sheafPushforwardContinuousNatTrans
    (J := Stacks.AlgebraicGeometry.SmallEtale.topology B S.obj S.property)
    (K := Stacks.AlgebraicGeometry.SmallEtale.topology B T.obj T.property)
    (Stacks.AlgebraicGeometry.splitSheetGraph B p hsp i) A).app F

/-- **The direct image along a split morphism is a product of the restrictions along its
sheets.** Being a product is checked on sections, where it is
`AlgebraicGeometry.isLimitFanSplitSections`. -/
public def _root_.Stacks.AlgebraicGeometry.isLimitFanSplitPushforward [HasLimitsOfShape (Discrete hsp.I) A]
    (F : Sheaf (Stacks.AlgebraicGeometry.SmallEtale.topology B T.obj T.property) A) :
    IsLimit (Fan.mk ((B.smallPushforward p A).obj F) (Stacks.AlgebraicGeometry.splitPushforwardLeg B p hsp A F)) :=
  Stacks.CategoryTheory.isLimitFanOfSections _ _ fun X => Stacks.AlgebraicGeometry.isLimitFanSplitSections B p hsp A F X.unop

/-- **The direct image along a split morphism is a product of the restrictions along its
sheets**, as an isomorphism with the limit over the discrete category of sheets. -/
public def _root_.Stacks.AlgebraicGeometry.splitPushforwardIsoProduct [HasLimitsOfShape (Discrete hsp.I) A]
    (F : Sheaf (Stacks.AlgebraicGeometry.SmallEtale.topology B T.obj T.property) A) :
    (B.smallPushforward p A).obj F ≅
      limit (Discrete.functor fun i => (Stacks.AlgebraicGeometry.splitSheetRestriction B p hsp A i).obj F) :=
  (Stacks.AlgebraicGeometry.isLimitFanSplitPushforward B p hsp A F).conePointUniqueUpToIso (limit.isLimit _)

end Sheets

end AlgebraicGeometry

namespace CategoryTheory.ObjectProperty

/-- **A weak Serre class in an abelian category is closed under finite products.** A binary
product is a binary biproduct, hence an extension of one factor by the other, and the empty
product is a zero object. -/
public theorem _root_.Stacks.CategoryTheory.ObjectProperty.isClosedUnderFiniteProducts_of_isWeakSerreClass {C : Type*} [Category C]
    [Abelian C] (P : ObjectProperty C) [(Stacks.CategoryTheory.ObjectProperty.IsWeakSerreClass P)] :
    P.IsClosedUnderFiniteProducts := by
  have : P.IsClosedUnderBinaryProducts := by
    refine IsClosedUnderLimitsOfShape.mk' ?_
    rintro _ ⟨K, hK⟩
    exact P.prop_of_iso ((Limits.biprod.isoProd _ _) ≪≫
      (Limits.HasLimit.isoOfNatIso (Limits.diagramIsoPair K)).symm)
      (P.prop_biprod (hK ⟨.left⟩) (hK ⟨.right⟩))
  exact IsClosedUnderFiniteProducts.mk'

/-- The limit of a finite family in a weak Serre class lies in the class. -/
private theorem _root_.Stacks.CategoryTheory.ObjectProperty.prop_of_isLimit_fan_of_isWeakSerreClass {C : Type*} [Category C] [Abelian C]
    (P : ObjectProperty C) [(Stacks.CategoryTheory.ObjectProperty.IsWeakSerreClass P)] {J : Type*} [Finite J] {f : J → C} {F : Fan f}
    (hF : IsLimit F) (h : ∀ j, P (f j)) : P F.pt := by
  have := Stacks.CategoryTheory.ObjectProperty.isClosedUnderFiniteProducts_of_isWeakSerreClass P
  exact P.prop_of_isLimit_fan hF h

end CategoryTheory.ObjectProperty

namespace AlgebraicGeometry

variable (B : Stacks.AlgebraicGeometry.BigEtaleSite.{u}) {S T : B.Scheme} (p : T ⟶ S) [Etale (B.inclusion.map p)]

section Finite

variable (hsp : Stacks.Etale.IsSplitOver (B.inclusion.map p) (𝟙 (B.inclusion.obj S)))
  {D : Type w} [Category.{v} D] {FD : D → D → Type*} {CD : D → Type t}
  [∀ A A', FunLike (FD A A') (CD A) (CD A')] [ConcreteCategory.{t} D FD]
  [∀ (S T : B.Scheme) (f : T ⟶ S),
    ((Stacks.AlgebraicGeometry.smallEtaleBaseChange B f).sheafPushforwardContinuous D
      (Stacks.AlgebraicGeometry.SmallEtale.topology B S.obj S.property)
      (Stacks.AlgebraicGeometry.SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [∀ (T : B.Scheme) (V : Stacks.AlgebraicGeometry.SmallEtale B T.obj T.property),
    HasWeakSheafify ((Stacks.AlgebraicGeometry.SmallEtale.topology B T.obj T.property).over V) D]

/-- Constructibility of a sheaf with values in a concrete category transports along an
isomorphism: the stratification that one of the two sheaves furnishes works for the other, since
inverse image to a stratum carries the isomorphism along. -/
public theorem _root_.Stacks.AlgebraicGeometry.isConstructibleFiniteSheaf_congr (X : B.Scheme)
    {F G : Sheaf (Stacks.AlgebraicGeometry.SmallEtale.topology B X.obj X.property) D} (e : F ≅ G)
    (hF : Stacks.AlgebraicGeometry.IsConstructibleFiniteSheaf B X F) : Stacks.AlgebraicGeometry.IsConstructibleFiniteSheaf B X G :=
  Stacks.AlgebraicGeometry.isStratifiedSheaf_congr B X
    (fun Z G' => Stacks.ConstantSheaf.IsFiniteLocallyConstant (FD := FD) (CD := CD)
      (Stacks.AlgebraicGeometry.SmallEtale.topology B Z.obj Z.property) G')
    (fun Z _ _ e' h => Stacks.ConstantSheaf.isFiniteLocallyConstant_congr
      (Stacks.AlgebraicGeometry.SmallEtale.topology B Z.obj Z.property) e' (hF := h)) e hF

/-- **Restriction along a sheet preserves constructibility.** By Stacks 03S3 restriction along an
étale morphism is the inverse image along it, and Stacks 095G says that inverse image preserves
constructibility. -/
public theorem _root_.Stacks.AlgebraicGeometry.isConstructibleFiniteSheaf_splitSheetRestriction (i : hsp.I)
    (F : Sheaf (Stacks.AlgebraicGeometry.SmallEtale.topology B T.obj T.property) D)
    (hF : Stacks.AlgebraicGeometry.IsConstructibleFiniteSheaf B T F) :
    Stacks.AlgebraicGeometry.IsConstructibleFiniteSheaf B S ((Stacks.AlgebraicGeometry.splitSheetRestriction B p hsp D i).obj F) :=
  have := Stacks.AlgebraicGeometry.etale_splitSheet B p hsp i
  Stacks.AlgebraicGeometry.isConstructibleFiniteSheaf_congr B S
    ((Stacks.AlgebraicGeometry.smallInverseImageIsoPostcomposePushforward B (Stacks.AlgebraicGeometry.splitSheet B p hsp i) D).app F)
    (Stacks.AlgebraicGeometry.isConstructibleFiniteSheaf_pullback B (Stacks.AlgebraicGeometry.splitSheet B p hsp i) F hF)

end Finite

/-- **Stacks 095H for a split morphism, sheaves of sets.** The direct image of a constructible
sheaf of sets along a split étale morphism is constructible: it is the finite product of the
restrictions along the sheets, each constructible by Stacks 095G, and constructible sheaves of
sets are closed under finite limits by Stacks 03RZ (1). -/
@[sga "4 XIV 1.1" "special case"]
public theorem _root_.Stacks.AlgebraicGeometry.isConstructibleSetSheaf_splitPushforward
    (hsp : Stacks.Etale.IsSplitOver (B.inclusion.map p) (𝟙 (B.inclusion.obj S)))
    (F : Sheaf (Stacks.AlgebraicGeometry.SmallEtale.topology B T.obj T.property) (Type (u + 1)))
    (hF : Stacks.AlgebraicGeometry.IsConstructibleSetSheaf B T F) :
    Stacks.AlgebraicGeometry.IsConstructibleSetSheaf B S ((B.smallPushforward p (Type (u + 1))).obj F) := by
  classical
  have := hsp.finite_I
  have : Fintype hsp.I := Fintype.ofFinite hsp.I
  refine Stacks.AlgebraicGeometry.isConstructibleSetSheaf_congr B S
    (Stacks.AlgebraicGeometry.splitPushforwardIsoProduct B p hsp (Type (u + 1)) F).symm ?_
  exact Stacks.AlgebraicGeometry.isConstructibleSetSheaf_limit B S
    (Discrete.functor fun i => (Stacks.AlgebraicGeometry.splitSheetRestriction B p hsp (Type (u + 1)) i).obj F)
    fun ⟨i⟩ => Stacks.AlgebraicGeometry.isConstructibleFiniteSheaf_splitSheetRestriction B p hsp i F hF

/-- **Stacks 095H for a split morphism, sheaves of abelian groups.** The direct image of a
constructible abelian sheaf along a split étale morphism is constructible: it is the finite
product of the restrictions along the sheets, each constructible by Stacks 095G, and the
constructible abelian sheaves are a weak Serre subcategory by Stacks 03RZ (2), hence closed under
finite products. -/
public theorem _root_.Stacks.AlgebraicGeometry.isConstructibleAbelianSheaf_splitPushforward
    (hsp : Stacks.Etale.IsSplitOver (B.inclusion.map p) (𝟙 (B.inclusion.obj S)))
    (F : Sheaf (Stacks.AlgebraicGeometry.SmallEtale.topology B T.obj T.property) AddCommGrpCat.{u + 1})
    (hF : haveI := Stacks.AlgebraicGeometry.SmallEtale.isRightAdjoint_smallEtalePushforward_addCommGrpCat.{u, 0} B
      Stacks.AlgebraicGeometry.IsConstructibleAbelianSheaf B T F) :
    haveI := Stacks.AlgebraicGeometry.SmallEtale.isRightAdjoint_smallEtalePushforward_addCommGrpCat.{u, 0} B
    Stacks.AlgebraicGeometry.IsConstructibleAbelianSheaf B S
      ((B.smallPushforward p AddCommGrpCat.{u + 1}).obj F) :=
  haveI := Stacks.AlgebraicGeometry.SmallEtale.isRightAdjoint_smallEtalePushforward_addCommGrpCat.{u, 0} B
  by
  have := hsp.finite_I
  exact Stacks.CategoryTheory.ObjectProperty.prop_of_isLimit_fan_of_isWeakSerreClass
    (P := fun G : Sheaf (Stacks.AlgebraicGeometry.SmallEtale.topology B S.obj S.property) AddCommGrpCat.{u + 1} =>
      Stacks.AlgebraicGeometry.IsConstructibleAbelianSheaf B S G)
    (Stacks.AlgebraicGeometry.isLimitFanSplitPushforward B p hsp AddCommGrpCat.{u + 1} F)
    fun i => Stacks.AlgebraicGeometry.isConstructibleFiniteSheaf_splitSheetRestriction B p hsp i F hF

section Modules

variable (Λ : Type r) [CommRing Λ] [IsNoetherianRing Λ]
  [∀ (S T : B.Scheme) (f : T ⟶ S),
    ((Stacks.AlgebraicGeometry.smallEtaleBaseChange B f).sheafPushforwardContinuous (ModuleCat.{max (u + 1) w} Λ)
      (Stacks.AlgebraicGeometry.SmallEtale.topology B S.obj S.property)
      (Stacks.AlgebraicGeometry.SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [∀ (T : B.Scheme) (V : Stacks.AlgebraicGeometry.SmallEtale B T.obj T.property),
    HasWeakSheafify ((Stacks.AlgebraicGeometry.SmallEtale.topology B T.obj T.property).over V)
      (ModuleCat.{max (u + 1) w} Λ)]

omit [IsNoetherianRing Λ] in
/-- **Restriction along a sheet preserves constructibility of sheaves of modules.** By
Stacks 03S3 restriction along an étale morphism is the inverse image along it, and Stacks 095G
says that inverse image preserves constructibility. -/
public theorem _root_.Stacks.AlgebraicGeometry.isConstructibleModuleSheaf_splitSheetRestriction
    (hsp : Stacks.Etale.IsSplitOver (B.inclusion.map p) (𝟙 (B.inclusion.obj S))) (i : hsp.I)
    (F : Sheaf (Stacks.AlgebraicGeometry.SmallEtale.topology B T.obj T.property) (ModuleCat.{max (u + 1) w} Λ))
    (hF : Stacks.AlgebraicGeometry.IsConstructibleModuleSheaf B T Λ F) :
    Stacks.AlgebraicGeometry.IsConstructibleModuleSheaf B S Λ
      ((Stacks.AlgebraicGeometry.splitSheetRestriction B p hsp (ModuleCat.{max (u + 1) w} Λ) i).obj F) :=
  have := Stacks.AlgebraicGeometry.etale_splitSheet B p hsp i
  Stacks.AlgebraicGeometry.isConstructibleModuleSheaf_congr B Λ S
    ((Stacks.AlgebraicGeometry.smallInverseImageIsoPostcomposePushforward B (Stacks.AlgebraicGeometry.splitSheet B p hsp i)
      (ModuleCat.{max (u + 1) w} Λ)).app F)
    (Stacks.AlgebraicGeometry.isConstructibleModuleSheaf_pullback B Λ (Stacks.AlgebraicGeometry.splitSheet B p hsp i) F hF)

/-- **Stacks 095H for a split morphism, sheaves of modules over a Noetherian ring.** The direct
image of a constructible sheaf of `Λ`-modules along a split étale morphism is constructible: it
is the finite product of the restrictions along the sheets, each constructible by Stacks 095G,
and the constructible sheaves of `Λ`-modules are a weak Serre subcategory by Stacks 03RZ (3),
hence closed under finite products. -/
public theorem _root_.Stacks.AlgebraicGeometry.isConstructibleModuleSheaf_splitPushforward
    (hsp : Stacks.Etale.IsSplitOver (B.inclusion.map p) (𝟙 (B.inclusion.obj S)))
    (F : Sheaf (Stacks.AlgebraicGeometry.SmallEtale.topology B T.obj T.property) (ModuleCat.{max (u + 1) w} Λ))
    (hF : Stacks.AlgebraicGeometry.IsConstructibleModuleSheaf B T Λ F) :
    Stacks.AlgebraicGeometry.IsConstructibleModuleSheaf B S Λ
      ((B.smallPushforward p (ModuleCat.{max (u + 1) w} Λ)).obj F) := by
  have := hsp.finite_I
  have : HasLimitsOfSize.{u, u} (ModuleCat.{max (u + 1) w} Λ) :=
    hasLimitsOfSizeShrink.{u, u, max (u + 1) w, max (u + 1) w} _
  have := Stacks.AlgebraicGeometry.SmallEtale.isWeakSerreClass_isConstructibleModuleSheaf B S Λ
  exact Stacks.CategoryTheory.ObjectProperty.prop_of_isLimit_fan_of_isWeakSerreClass
    (P := fun G : Sheaf (Stacks.AlgebraicGeometry.SmallEtale.topology B S.obj S.property)
      (ModuleCat.{max (u + 1) w} Λ) => Stacks.AlgebraicGeometry.IsConstructibleModuleSheaf B S Λ G)
    (Stacks.AlgebraicGeometry.isLimitFanSplitPushforward B p hsp (ModuleCat.{max (u + 1) w} Λ) F)
    fun i => Stacks.AlgebraicGeometry.isConstructibleModuleSheaf_splitSheetRestriction B p Λ hsp i F hF

end Modules

end AlgebraicGeometry

end
