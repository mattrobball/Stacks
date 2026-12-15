module

public import StacksFrontier.AlgebraicGeometry.Spaces.CofinalChartDenseSubsite
public import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedZariskiRestriction
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleChartEquivalence
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleRestrictionRingedToposHom
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleRingedToposHomRigidity
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleTwoIsoAtlasReduction
public import StacksFrontier.AlgebraicGeometry.Spaces.Thickenings.MorphismFromStructureMap

/-!
# Gluing chartwise 2-isomorphisms of small étale ringed topoi over a cofinal family of charts

Let `ψ : (Sh(X_étale), 𝒪_X) ⟶ (Sh(Y_étale), 𝒪_Y)` be a morphism of the small étale ringed topoi
of two algebraic spaces over `S`, let `l : X ⟶ Y` be a morphism of algebraic spaces, and let `P`
be a cofinal class of affine étale charts of `X`
(`AlgebraicGeometry.Space.IsCofinalChartFamily`).  Suppose that over every `P`-chart
`b : h_T ⟶ X` the restriction of `ψ` along `b` is induced by the restriction of `l`, that is,
that `ψ ∘ b_small` is 2-isomorphic to `(b ≫ l)_small`.  This file proves that `ψ` itself is then
induced by `l`:

`AlgebraicGeometry.Space.InducesSmallEtaleRingedToposHom B S hS l ψ`.

This is step 6 of the proof of [Stacks Project, Tag 04KL] — the descent of the 2-isomorphisms —
and it is the companion of
`AlgebraicGeometry.Space.exists_hom_of_chartHoms_twoIso_of_cofinal`, which glues the *morphism*
out of chartwise morphisms but consumes its chartwise 2-isomorphisms through
[Stacks Project, Tag 04M6] and discards them.  Here the 2-isomorphisms themselves are glued.

## Main definitions

* `AlgebraicGeometry.yonedaSpace`, `…etaleChartToSpace`, `…etaleChartObj` — the
  algebraic space, structure morphism and object of the small étale site attached to a scheme
  chart `b : h_T ⟶ X`.
* `AlgebraicGeometry.Space.chartRestrictionHom` — the morphism of small étale ringed topoi of a
  chart, in the restriction presentation of
  `StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleRestrictionRingedToposHom.lean`.
* `AlgebraicGeometry.Space.chartInverseImageComparison` — the isomorphism
  `ψ⁻¹(-)|_T ≅ l_small⁻¹(-)|_T` of restrictions to a chart that a chartwise 2-isomorphism
  contains.
* `AlgebraicGeometry.Space.chartSectionsComparison` — its value on sections over the chart
  itself.

## Main results

* `AlgebraicGeometry.Space.chartTwoIso_unique` — **the chartwise 2-isomorphism is unique**, by
  the rigidity of [Stacks Project, Tag 04KK]: that is what makes the chartwise data
  automatically compatible, with no cocycle condition assumed.
* `AlgebraicGeometry.Space.chartInverseImageComparison_restrict` — the comparison over a chart
  restricts to the comparison over a smaller chart.
* `AlgebraicGeometry.Space.chartSectionsComparison_naturality` — hence the values on sections are
  natural in the chart.
* `AlgebraicGeometry.Space.inducesSmallEtaleRingedToposHom_of_cofinal` — **the gluing.**

## Implementation notes

### What makes the descent formal

Three things, none of them a gluing argument:

1. The affine `P`-charts are a **dense subsite** of the small étale site of `X`
   (`AlgebraicGeometry.Space.isDenseSubsite_cofinalChartInclusion`), so restriction of sheaves to
   them is fully faithful and
   `CategoryTheory.Functor.IsDenseSubsite.natIsoOfRestriction` produces the isomorphism
   `ψ⁻¹ ≅ l_small⁻¹` of functors from its restriction, naturality in the sheaf included.
2. A 2-isomorphism of ringed topoi **is** a compatible isomorphism of the inverse images
   (`AlgebraicGeometry.RingedToposHom.inverseImage_compat_iff`), so the chartwise data can be
   read on the source and the glued datum can be turned back into a 2-isomorphism.
3. In the restriction presentation of a chart the inverse-image form of the structure map is the
   **identity**, so the structure-map compatibility of the chartwise comparison is carried from
   a chart to a smaller chart by applying the restriction functor and nothing else.

### Why no compatibility hypothesis is needed

Over a chart the 2-isomorphism is *unique*: two of them differ by a 2-automorphism of
`(b ≫ l)_small`, and [Stacks Project, Tag 04KK] says there is none.  So the restriction of the
comparison over a chart to a smaller chart *is* the comparison over the smaller chart, and
naturality in the chart follows.  This is why the hypothesis is the bare existence of a chartwise
2-isomorphism and nothing more.

### The one propositional equality, and where it is absorbed

A morphism of charts `V ⟶ U` of the small étale site carries the commutation
`h_f ≫ b_U = b_V` as a *proof*, so the chart space of `V` composed into `X` is only
propositionally the composite through `U`.  Every statement below is therefore phrased with the
smaller chart written as `yoneda.map f ≫ b` — except
`AlgebraicGeometry.Space.chartSectionsComparison_naturality`, which takes the commutation as a
hypothesis `hbb` on a *variable* chart and substitutes it.  That is what lets the naturality be
applied at an arbitrary morphism of the subsite with no transport appearing anywhere.

### What this does not do, and what Stacks 04KL still owes

This is one step of the proof of [Stacks Project, Tag 04KL] and registers no tag.  It takes the
chartwise 2-isomorphisms as a hypothesis and says nothing about where they come from; producing
them is the other half of the existence argument, and the pieces still missing for it are listed
in the implementation notes of
`StacksFrontier/AlgebraicGeometry/EtaleCohomology/RecoveringMorphisms/ExistenceChain.lean`.  In the
notation there, the chartwise datum of this file is what
`AlgebraicGeometry.Space.reflectTwoIsoSmallEtaleRingedToposHom` of
`StacksFrontier/AlgebraicGeometry/Spaces/RepresentedSmallEtaleRingedToposConjugate.lean` produces
out of the scheme-side recovery theorem, once the localized ringed topos of `g⁻¹h_V` has been
identified with the small étale ringed topos of a chart — and *that* identification is what is
blocked, at the universe of `AlgebraicGeometry.Space.smallEtaleRingedTopos`, by the obstruction
recorded at
`StacksFrontier/AlgebraicGeometry/Spaces/Topologies/SpacesEtaleChartRelocalizedComparison.lean`.

The cofinality hypothesis `AlgebraicGeometry.Space.IsCofinalChartFamily` is the same one
`AlgebraicGeometry.Space.exists_hom_of_chartHoms_twoIso_of_cofinal` takes, and for 04KL it is
proved from the surjectivity of `∐ᵢ g⁻¹h_{Vᵢ} ⟶ *` on the small étale site in
`StacksFrontier/AlgebraicGeometry/Spaces/CofinalChartFamilySurjective.lean`
(`AlgebraicGeometry.Space.isCofinalChartFamily_of_isLocallySurjective_sigmaDesc`), which also
records this statement with that hypothesis discharged.  That surjectivity is itself proved, from
nothing but a family of étale charts of `Y` covering the final object of the small étale site of
`Y`, in `StacksFrontier/AlgebraicGeometry/Spaces/CofinalChartFamilyInverseImage.lean`; the form of
this statement with the cofinality hypothesis gone is
`AlgebraicGeometry.Space.inducesSmallEtaleRingedToposHom_of_coversTop` there.  Nothing here
assumes it of a particular `P`:
`AlgebraicGeometry.Space.isCofinalChartFamily_top` shows `P = ⊤` is cofinal, so the statement
specialises to "chartwise over every affine étale chart implies global", and with
`ψ = l_small` the hypothesis is `AlgebraicGeometry.Space.smallEtaleRingedToposHom_compTwoIso`, so
neither hypothesis is vacuous.

## References

* [Stacks Project, Tag 04KL](https://stacks.math.columbia.edu/tag/04KL)
* [Stacks Project, Tag 04KK](https://stacks.math.columbia.edu/tag/04KK)
* [Stacks Project, Tag 04M6](https://stacks.math.columbia.edu/tag/04M6)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 03LQ](https://stacks.math.columbia.edu/tag/03LQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

/-! ### A generic whiskering lemma -/

namespace Stacks.CategoryTheory

/-- **Whiskering an isomorphism of functors on the right carries a factorization through it to
the image of that factorization.**  If `A : F ≅ G` and `A.hom.app O ≫ a = a'`, then
`(A ⊗ R).hom.app O ≫ R.map a = R.map a'`.  Purely formal, and isolated so that the geometric
instantiation below is one application with every argument given. -/
theorem isoWhiskerRight_hom_app_comp_map {D : Type*} [Category* D] {E : Type*} [Category* E]
    {E' : Type*} [Category* E'] {F G : D ⥤ E} (A : F ≅ G) (R : E ⥤ E') {O : D} {Z : E}
    {a : G.obj O ⟶ Z} {a' : F.obj O ⟶ Z} (h : A.hom.app O ≫ a = a') :
    (Functor.isoWhiskerRight A R).hom.app O ≫ R.map a = R.map a' := by
  rw [Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, ← R.map_comp, h]

end Stacks.CategoryTheory

namespace AlgebraicGeometry.Space

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}

/-! ### A scheme chart, read as an algebraic space over `X` and as an object of the site -/

/-- A scheme chart of `X`, read as a morphism of algebraic spaces from the space it
represents. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.Space.etaleChartToSpace {T : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (b : yoneda.obj T ⟶ X.obj) :
    Stacks.AlgebraicGeometry.yonedaSpace B S hS T ⟶ X :=
  ObjectProperty.homMk b

/-- An étale scheme chart of `X`, read as an object of the small étale site of `X`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.etaleChartObj {T : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (b : yoneda.obj T ⟶ X.obj)
    (hb : Stacks.AlgebraicGeometry.Space.IsEtale B S hS b) : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj :=
  ⟨CostructuredArrow.mk b, (Stacks.AlgebraicGeometry.Space.isEtale_iff_presheaf_of_yoneda B S hS b).1 hb⟩

/-- The morphism of small étale ringed topoi of an étale scheme chart, in the presentation whose
inverse image is restriction along small étale postcomposition. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.Space.chartRestrictionHom {T : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (b : yoneda.obj T ⟶ X.obj)
    (hb : Stacks.AlgebraicGeometry.Space.IsEtale B S hS b) :
    Stacks.AlgebraicGeometry.RingedToposHom (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS (Stacks.AlgebraicGeometry.yonedaSpace B S hS T))
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS X) :=
  Stacks.AlgebraicGeometry.Space.smallEtaleRestrictionRingedToposHom B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS b) hb

/-! ### The chartwise comparison -/

variable (ψ : Stacks.AlgebraicGeometry.RingedToposHom (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS X) (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y))
    (l : X ⟶ Y)

/-- **The morphism of ringed topoi of a chart composed with `l`, in the restriction
presentation.**  It is 2-isomorphic to the morphism of ringed topoi of the composite chart
`b ≫ l`, by the composition law of Stacks 03G8 and the identity 2-isomorphism between the two
presentations of the chart. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.chartPhiTwoIso {T : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (b : yoneda.obj T ⟶ X.obj)
    (hb : Stacks.AlgebraicGeometry.Space.IsEtale B S hS b) :
    Stacks.AlgebraicGeometry.Space.SmallEtaleTwoIso B S hS
      (Stacks.AlgebraicGeometry.Space.smallEtaleComp B S hS (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS l)
        (Stacks.AlgebraicGeometry.Space.chartRestrictionHom B S hS b hb))
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS b ≫ l)) :=
  (Stacks.AlgebraicGeometry.RingedToposHom.TwoIso.whiskerRight
      (Stacks.AlgebraicGeometry.Space.twoIsoSmallEtaleRestrictionRingedToposHom B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS b) hb)
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS l)).symm.trans
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom_compTwoIso B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS b) l)

/-- **A chartwise 2-isomorphism, transported to the restriction presentation of the chart.** -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.chartTwoIsoOfInduces {T : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (b : yoneda.obj T ⟶ X.obj)
    (hb : Stacks.AlgebraicGeometry.Space.IsEtale B S hS b)
    (t : Stacks.AlgebraicGeometry.Space.SmallEtaleTwoIso B S hS
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS b ≫ l))
      (Stacks.AlgebraicGeometry.Space.smallEtaleComp B S hS ψ
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS b)))) :
    Stacks.AlgebraicGeometry.Space.SmallEtaleTwoIso B S hS
      (Stacks.AlgebraicGeometry.Space.smallEtaleComp B S hS (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS l)
        (Stacks.AlgebraicGeometry.Space.chartRestrictionHom B S hS b hb))
      (Stacks.AlgebraicGeometry.Space.smallEtaleComp B S hS ψ (Stacks.AlgebraicGeometry.Space.chartRestrictionHom B S hS b hb)) :=
  (Stacks.AlgebraicGeometry.Space.chartPhiTwoIso B S hS l b hb).trans
    (t.trans
      (Stacks.AlgebraicGeometry.RingedToposHom.TwoIso.whiskerRight
        (Stacks.AlgebraicGeometry.Space.twoIsoSmallEtaleRestrictionRingedToposHom B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS b) hb) ψ))

/-- **The chartwise 2-isomorphism is unique.**  Two 2-isomorphisms between the same pair differ
by a 2-automorphism of the target, which is 2-isomorphic to the morphism of ringed topoi of the
morphism of algebraic spaces `b ≫ l`, and [Stacks Project, Tag 04KK] says such a morphism has no
non-trivial 2-endomorphisms.

So no compatibility of the chartwise data has to be assumed: there is nothing to choose. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartTwoIso_unique {T : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (b : yoneda.obj T ⟶ X.obj)
    (hb : Stacks.AlgebraicGeometry.Space.IsEtale B S hS b)
    (t t' : Stacks.AlgebraicGeometry.Space.SmallEtaleTwoIso B S hS
      (Stacks.AlgebraicGeometry.Space.smallEtaleComp B S hS (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS l)
        (Stacks.AlgebraicGeometry.Space.chartRestrictionHom B S hS b hb))
      (Stacks.AlgebraicGeometry.Space.smallEtaleComp B S hS ψ (Stacks.AlgebraicGeometry.Space.chartRestrictionHom B S hS b hb))) :
    t = t' :=
  Stacks.AlgebraicGeometry.RingedToposHom.TwoIso.eq_of_rigid_of_twoIso
    (t.symm.trans (Stacks.AlgebraicGeometry.Space.chartPhiTwoIso B S hS l b hb))
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom_twoMorphism_eq_id B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS b ≫ l)) t t'

/-- **The isomorphism of restrictions to a chart contained in a chartwise 2-isomorphism.**  A
2-isomorphism of morphisms of ringed topoi is a compatible isomorphism of the inverse images, and
the inverse image of the restriction presentation of the chart is restriction along small étale
postcomposition, so this is an isomorphism `ψ⁻¹(-)|_T ≅ l_small⁻¹(-)|_T`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.chartInverseImageComparison {T : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (b : yoneda.obj T ⟶ X.obj)
    (hb : Stacks.AlgebraicGeometry.Space.IsEtale B S hS b)
    (t : Stacks.AlgebraicGeometry.Space.SmallEtaleTwoIso B S hS
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS b ≫ l))
      (Stacks.AlgebraicGeometry.Space.smallEtaleComp B S hS ψ
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS b)))) :
    ψ.toToposHom.inverseImage ⋙
        Stacks.AlgebraicGeometry.Space.smallEtaleSetRestriction B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS b) hb ≅
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS l).toToposHom.inverseImage ⋙
        Stacks.AlgebraicGeometry.Space.smallEtaleSetRestriction B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS b) hb :=
  (Stacks.AlgebraicGeometry.Space.chartTwoIsoOfInduces B S hS ψ l b hb t).inverseImageIso

/-- `AlgebraicGeometry.Space.chartInverseImageComparison` unfolded, so that the 2-isomorphism
inside it can be rewritten. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartInverseImageComparison_def {T : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (b : yoneda.obj T ⟶ X.obj)
    (hb : Stacks.AlgebraicGeometry.Space.IsEtale B S hS b)
    (t : Stacks.AlgebraicGeometry.Space.SmallEtaleTwoIso B S hS
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS b ≫ l))
      (Stacks.AlgebraicGeometry.Space.smallEtaleComp B S hS ψ
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS b)))) :
    Stacks.AlgebraicGeometry.Space.chartInverseImageComparison B S hS ψ l b hb t =
      (Stacks.AlgebraicGeometry.Space.chartTwoIsoOfInduces B S hS ψ l b hb t).inverseImageIso :=
  rfl

/-- **The structure-map compatibility of the chartwise comparison.**  Its value at the structure
sheaf of `Y` carries the restriction of the inverse-image form of `l^♯` to the restriction of that
of `ψ^♯`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartInverseImageComparison_compat {T : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (b : yoneda.obj T ⟶ X.obj)
    (hb : Stacks.AlgebraicGeometry.Space.IsEtale B S hS b)
    (t : Stacks.AlgebraicGeometry.Space.SmallEtaleTwoIso B S hS
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS b ≫ l))
      (Stacks.AlgebraicGeometry.Space.smallEtaleComp B S hS ψ
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS b)))) :
    (Stacks.AlgebraicGeometry.Space.chartInverseImageComparison B S hS ψ l b hb t).hom.app
          ((Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y).forgetRing.obj (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y).O) ≫
        (Stacks.AlgebraicGeometry.Space.smallEtaleSetRestriction B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS b) hb).map
          ((Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS X).forgetRing.map
            (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS l).fSharpInverseImage) =
      (Stacks.AlgebraicGeometry.Space.smallEtaleSetRestriction B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS b) hb).map
        ((Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS X).forgetRing.map ψ.fSharpInverseImage) :=
  ((congrArg
      (fun z => (Stacks.AlgebraicGeometry.Space.chartInverseImageComparison B S hS ψ l b hb t).hom.app
          ((Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y).forgetRing.obj
            (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y).O) ≫ z)
      (Stacks.AlgebraicGeometry.Space.forgetRing_map_comp_smallEtaleRestriction_fSharpInverseImage B S hS
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS l) (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS b) hb)).symm.trans
    (Stacks.AlgebraicGeometry.Space.chartTwoIsoOfInduces B S hS ψ l b hb t).inverseImageIso_fSharpInverseImage).trans
      (Stacks.AlgebraicGeometry.Space.forgetRing_map_comp_smallEtaleRestriction_fSharpInverseImage B S hS ψ
        (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS b) hb)

/-- The whiskering of the chartwise comparison by restriction along a morphism of chart spaces,
read at a sheaf: it is the restriction of the comparison's value there.  Definitional, and
recorded so that the compatibility below never has to be unified against the whiskering. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartInverseImageComparison_whisker_hom_app {T T' : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
    (b : yoneda.obj T ⟶ X.obj) (hb : Stacks.AlgebraicGeometry.Space.IsEtale B S hS b) (fl : T' ⟶ T)
    (hfl : Stacks.AlgebraicGeometry.Space.IsEtale B S hS (yoneda.map fl))
    (t : Stacks.AlgebraicGeometry.Space.SmallEtaleTwoIso B S hS
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS b ≫ l))
      (Stacks.AlgebraicGeometry.Space.smallEtaleComp B S hS ψ
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS b))))
    (G : Sheaf (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS Y.obj) (Type u)) :
    (Functor.isoWhiskerRight (Stacks.AlgebraicGeometry.Space.chartInverseImageComparison B S hS ψ l b hb t)
        (Stacks.AlgebraicGeometry.Space.smallEtaleSetRestriction B S hS
          (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS (yoneda.map fl)) hfl)).hom.app G =
      (Stacks.AlgebraicGeometry.Space.smallEtaleSetRestriction B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS (yoneda.map fl)) hfl).map
        ((Stacks.AlgebraicGeometry.Space.chartInverseImageComparison B S hS ψ l b hb t).hom.app G) :=
  rfl

/-- **Restriction along a composite chart is restriction twice**, on morphisms.  Definitional —
`AlgebraicGeometry.Space.smallEtalePostcomp` of a composite is the composite of the
postcompositions and restriction along a composite functor is the composite of the restrictions —
and recorded because the two spellings are not syntactically equal, so
`CategoryTheory.Functor.map_comp` does not fire across them. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.smallEtaleSetRestriction_chart_comp_map {T T' : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
    (b : yoneda.obj T ⟶ X.obj) (hb : Stacks.AlgebraicGeometry.Space.IsEtale B S hS b) (fl : T' ⟶ T)
    (hfl : Stacks.AlgebraicGeometry.Space.IsEtale B S hS (yoneda.map fl)) (hb' : Stacks.AlgebraicGeometry.Space.IsEtale B S hS (yoneda.map fl ≫ b))
    {F F' : Sheaf (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj) (Type u)} (h : F ⟶ F') :
    (Stacks.AlgebraicGeometry.Space.smallEtaleSetRestriction B S hS
        (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS (yoneda.map fl ≫ b)) hb').map h =
      (Stacks.AlgebraicGeometry.Space.smallEtaleSetRestriction B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS (yoneda.map fl)) hfl).map
        ((Stacks.AlgebraicGeometry.Space.smallEtaleSetRestriction B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS b) hb).map h) :=
  rfl

/-- **The whiskered chartwise comparison satisfies the structure-map compatibility over the
smaller chart.**  In the restriction presentation the inverse-image form of the structure map of
a chart is the identity, so the structure map of a composite is the restriction of the outer one;
applying the restriction functor to the compatibility over `b` is therefore exactly the
compatibility over `yoneda.map f ≫ b`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartInverseImageComparison_whisker_compat {T T' : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
    (b : yoneda.obj T ⟶ X.obj) (hb : Stacks.AlgebraicGeometry.Space.IsEtale B S hS b) (fl : T' ⟶ T)
    (hfl : Stacks.AlgebraicGeometry.Space.IsEtale B S hS (yoneda.map fl)) (hb' : Stacks.AlgebraicGeometry.Space.IsEtale B S hS (yoneda.map fl ≫ b))
    (t : Stacks.AlgebraicGeometry.Space.SmallEtaleTwoIso B S hS
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS b ≫ l))
      (Stacks.AlgebraicGeometry.Space.smallEtaleComp B S hS ψ
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS b)))) :
    (Functor.isoWhiskerRight (Stacks.AlgebraicGeometry.Space.chartInverseImageComparison B S hS ψ l b hb t)
          (Stacks.AlgebraicGeometry.Space.smallEtaleSetRestriction B S hS
            (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS (yoneda.map fl)) hfl)).hom.app
        ((Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y).forgetRing.obj
          (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y).O) ≫
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS (Stacks.AlgebraicGeometry.yonedaSpace B S hS T')).forgetRing.map
          (Stacks.AlgebraicGeometry.RingedToposHom.comp (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS l)
            (Stacks.AlgebraicGeometry.Space.chartRestrictionHom B S hS (yoneda.map fl ≫ b) hb')).fSharpInverseImage =
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS (Stacks.AlgebraicGeometry.yonedaSpace B S hS T')).forgetRing.map
        (Stacks.AlgebraicGeometry.RingedToposHom.comp ψ
          (Stacks.AlgebraicGeometry.Space.chartRestrictionHom B S hS (yoneda.map fl ≫ b) hb')).fSharpInverseImage := by
  rw [Stacks.AlgebraicGeometry.Space.chartInverseImageComparison_whisker_hom_app B S hS ψ l b hb fl hfl t,
    Stacks.AlgebraicGeometry.Space.forgetRing_map_comp_smallEtaleRestriction_fSharpInverseImage B S hS
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS l) (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS (yoneda.map fl ≫ b)) hb',
    Stacks.AlgebraicGeometry.Space.forgetRing_map_comp_smallEtaleRestriction_fSharpInverseImage B S hS ψ
      (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS (yoneda.map fl ≫ b)) hb',
    Stacks.AlgebraicGeometry.Space.smallEtaleSetRestriction_chart_comp_map B S hS b hb fl hfl hb',
    Stacks.AlgebraicGeometry.Space.smallEtaleSetRestriction_chart_comp_map B S hS b hb fl hfl hb']
  exact Stacks.CategoryTheory.isoWhiskerRight_hom_app_comp_map
    (Stacks.AlgebraicGeometry.Space.chartInverseImageComparison B S hS ψ l b hb t)
    (Stacks.AlgebraicGeometry.Space.smallEtaleSetRestriction B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS (yoneda.map fl)) hfl)
    (Stacks.AlgebraicGeometry.Space.chartInverseImageComparison_compat B S hS ψ l b hb t)

/-- **The restriction of the chartwise comparison along a morphism of charts, read back as a
2-isomorphism over the smaller chart.**  The retyping of the whiskered comparison as a comparison
of the inverse images over the composite chart is definitional — restriction along a composite
chart is restriction twice — and is performed here, in its own declaration. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.chartTwoIsoOfWhisker {T T' : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
    (b : yoneda.obj T ⟶ X.obj) (hb : Stacks.AlgebraicGeometry.Space.IsEtale B S hS b) (fl : T' ⟶ T)
    (hfl : Stacks.AlgebraicGeometry.Space.IsEtale B S hS (yoneda.map fl)) (hb' : Stacks.AlgebraicGeometry.Space.IsEtale B S hS (yoneda.map fl ≫ b))
    (t : Stacks.AlgebraicGeometry.Space.SmallEtaleTwoIso B S hS
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS b ≫ l))
      (Stacks.AlgebraicGeometry.Space.smallEtaleComp B S hS ψ
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS b)))) :
    Stacks.AlgebraicGeometry.Space.SmallEtaleTwoIso B S hS
      (Stacks.AlgebraicGeometry.Space.smallEtaleComp B S hS (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS l)
        (Stacks.AlgebraicGeometry.Space.chartRestrictionHom B S hS (yoneda.map fl ≫ b) hb'))
      (Stacks.AlgebraicGeometry.Space.smallEtaleComp B S hS ψ (Stacks.AlgebraicGeometry.Space.chartRestrictionHom B S hS (yoneda.map fl ≫ b) hb')) :=
  Stacks.AlgebraicGeometry.RingedToposHom.TwoIso.ofInverseImageIso
    (p := Stacks.AlgebraicGeometry.Space.smallEtaleComp B S hS (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS l)
      (Stacks.AlgebraicGeometry.Space.chartRestrictionHom B S hS (yoneda.map fl ≫ b) hb'))
    (q := Stacks.AlgebraicGeometry.Space.smallEtaleComp B S hS ψ (Stacks.AlgebraicGeometry.Space.chartRestrictionHom B S hS (yoneda.map fl ≫ b) hb'))
    (Functor.isoWhiskerRight (Stacks.AlgebraicGeometry.Space.chartInverseImageComparison B S hS ψ l b hb t)
      (Stacks.AlgebraicGeometry.Space.smallEtaleSetRestriction B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS (yoneda.map fl)) hfl))
    (Stacks.AlgebraicGeometry.Space.chartInverseImageComparison_whisker_compat B S hS ψ l b hb fl hfl hb' t)

/-- The inverse-image form of `AlgebraicGeometry.Space.chartTwoIsoOfWhisker` is the whiskered
comparison it was built from. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartTwoIsoOfWhisker_inverseImageIso {T T' : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
    (b : yoneda.obj T ⟶ X.obj) (hb : Stacks.AlgebraicGeometry.Space.IsEtale B S hS b) (fl : T' ⟶ T)
    (hfl : Stacks.AlgebraicGeometry.Space.IsEtale B S hS (yoneda.map fl)) (hb' : Stacks.AlgebraicGeometry.Space.IsEtale B S hS (yoneda.map fl ≫ b))
    (t : Stacks.AlgebraicGeometry.Space.SmallEtaleTwoIso B S hS
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS b ≫ l))
      (Stacks.AlgebraicGeometry.Space.smallEtaleComp B S hS ψ
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS b)))) :
    (Stacks.AlgebraicGeometry.Space.chartTwoIsoOfWhisker B S hS ψ l b hb fl hfl hb' t).inverseImageIso =
      Functor.isoWhiskerRight (Stacks.AlgebraicGeometry.Space.chartInverseImageComparison B S hS ψ l b hb t)
        (Stacks.AlgebraicGeometry.Space.smallEtaleSetRestriction B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS (yoneda.map fl)) hfl) :=
  Stacks.AlgebraicGeometry.RingedToposHom.TwoIso.inverseImageIso_ofInverseImageIso
    (p := Stacks.AlgebraicGeometry.Space.smallEtaleComp B S hS (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS l)
      (Stacks.AlgebraicGeometry.Space.chartRestrictionHom B S hS (yoneda.map fl ≫ b) hb'))
    (q := Stacks.AlgebraicGeometry.Space.smallEtaleComp B S hS ψ (Stacks.AlgebraicGeometry.Space.chartRestrictionHom B S hS (yoneda.map fl ≫ b) hb'))
    (Functor.isoWhiskerRight (Stacks.AlgebraicGeometry.Space.chartInverseImageComparison B S hS ψ l b hb t)
      (Stacks.AlgebraicGeometry.Space.smallEtaleSetRestriction B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS (yoneda.map fl)) hfl))
    (Stacks.AlgebraicGeometry.Space.chartInverseImageComparison_whisker_compat B S hS ψ l b hb fl hfl hb' t)

/-- **The chartwise comparison restricts to the chartwise comparison over a smaller chart.**  The
restriction of the comparison over `b` along a morphism of charts satisfies the structure-map
compatibility over the smaller chart, hence *is* a chartwise comparison there, and the chartwise
comparison is unique. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartInverseImageComparison_restrict {T T' : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
    (b : yoneda.obj T ⟶ X.obj) (hb : Stacks.AlgebraicGeometry.Space.IsEtale B S hS b) (fl : T' ⟶ T)
    (hfl : Stacks.AlgebraicGeometry.Space.IsEtale B S hS (yoneda.map fl)) (hb' : Stacks.AlgebraicGeometry.Space.IsEtale B S hS (yoneda.map fl ≫ b))
    (t : Stacks.AlgebraicGeometry.Space.SmallEtaleTwoIso B S hS
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS b ≫ l))
      (Stacks.AlgebraicGeometry.Space.smallEtaleComp B S hS ψ
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS b))))
    (t' : Stacks.AlgebraicGeometry.Space.SmallEtaleTwoIso B S hS
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS (yoneda.map fl ≫ b) ≫ l))
      (Stacks.AlgebraicGeometry.Space.smallEtaleComp B S hS ψ
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS (yoneda.map fl ≫ b))))) :
    Stacks.AlgebraicGeometry.Space.chartInverseImageComparison B S hS ψ l (yoneda.map fl ≫ b) hb' t' =
      Functor.isoWhiskerRight (Stacks.AlgebraicGeometry.Space.chartInverseImageComparison B S hS ψ l b hb t)
        (Stacks.AlgebraicGeometry.Space.smallEtaleSetRestriction B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS (yoneda.map fl)) hfl) := by
  conv_lhs => rw [Stacks.AlgebraicGeometry.Space.chartInverseImageComparison_def,
    Stacks.AlgebraicGeometry.Space.chartTwoIso_unique B S hS ψ l (yoneda.map fl ≫ b) hb'
      (Stacks.AlgebraicGeometry.Space.chartTwoIsoOfInduces B S hS ψ l (yoneda.map fl ≫ b) hb' t')
      (Stacks.AlgebraicGeometry.Space.chartTwoIsoOfWhisker B S hS ψ l b hb fl hfl hb' t)]
  exact Stacks.AlgebraicGeometry.Space.chartTwoIsoOfWhisker_inverseImageIso B S hS ψ l b hb fl hfl hb' t

/-! ### The chartwise comparison on sections over the chart -/

/-- **The chartwise comparison, read on sections over the chart itself.**  Restriction to a chart
evaluated at the identity chart of the chart space is evaluation at the chart, so this is a
bijection of the sections of `ψ⁻¹G` and of `l_small⁻¹G` over the chart. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.chartSectionsComparison {T : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (b : yoneda.obj T ⟶ X.obj)
    (hb : Stacks.AlgebraicGeometry.Space.IsEtale B S hS b)
    (t : Stacks.AlgebraicGeometry.Space.SmallEtaleTwoIso B S hS
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS b ≫ l))
      (Stacks.AlgebraicGeometry.Space.smallEtaleComp B S hS ψ
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS b))))
    (G : Sheaf (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS Y.obj) (Type u)) :
    (ψ.toToposHom.inverseImage.obj G).obj.obj (op (Stacks.AlgebraicGeometry.Space.etaleChartObj B S hS b hb)) ⟶
      ((Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS l).toToposHom.inverseImage.obj G).obj.obj
        (op (Stacks.AlgebraicGeometry.Space.etaleChartObj B S hS b hb)) :=
  ((Stacks.AlgebraicGeometry.Space.chartInverseImageComparison B S hS ψ l b hb t).hom.app G).hom.app (op (Stacks.AlgebraicGeometry.Space.selfChart B S hS T))

/-- `AlgebraicGeometry.Space.chartSectionsComparison` unfolded, so that the chartwise comparison
inside it can be rewritten. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartSectionsComparison_eq {T : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (b : yoneda.obj T ⟶ X.obj)
    (hb : Stacks.AlgebraicGeometry.Space.IsEtale B S hS b)
    (t : Stacks.AlgebraicGeometry.Space.SmallEtaleTwoIso B S hS
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS b ≫ l))
      (Stacks.AlgebraicGeometry.Space.smallEtaleComp B S hS ψ
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS b))))
    (G : Sheaf (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS Y.obj) (Type u)) :
    Stacks.AlgebraicGeometry.Space.chartSectionsComparison B S hS ψ l b hb t G =
      ((Stacks.AlgebraicGeometry.Space.chartInverseImageComparison B S hS ψ l b hb t).hom.app G).hom.app
        (op (Stacks.AlgebraicGeometry.Space.selfChart B S hS T)) :=
  rfl

/-- The inverse of `AlgebraicGeometry.Space.chartSectionsComparison`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.chartSectionsComparisonInv {T : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (b : yoneda.obj T ⟶ X.obj)
    (hb : Stacks.AlgebraicGeometry.Space.IsEtale B S hS b)
    (t : Stacks.AlgebraicGeometry.Space.SmallEtaleTwoIso B S hS
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS b ≫ l))
      (Stacks.AlgebraicGeometry.Space.smallEtaleComp B S hS ψ
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS b))))
    (G : Sheaf (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS Y.obj) (Type u)) :
    ((Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS l).toToposHom.inverseImage.obj G).obj.obj
        (op (Stacks.AlgebraicGeometry.Space.etaleChartObj B S hS b hb)) ⟶
      (ψ.toToposHom.inverseImage.obj G).obj.obj (op (Stacks.AlgebraicGeometry.Space.etaleChartObj B S hS b hb)) :=
  ((Stacks.AlgebraicGeometry.Space.chartInverseImageComparison B S hS ψ l b hb t).inv.app G).hom.app (op (Stacks.AlgebraicGeometry.Space.selfChart B S hS T))

/-- **The chartwise comparison on sections is natural in the chart.**  The commutation
`h_f ≫ b = b'` of a morphism of charts is taken as a hypothesis on a *variable* chart `b'` and
substituted, after which the statement is the naturality of the chartwise comparison over `b`
read at the object `h_f` of the small étale site of the chart space, together with
`AlgebraicGeometry.Space.chartInverseImageComparison_restrict`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartSectionsComparison_naturality {T T' : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
    (b : yoneda.obj T ⟶ X.obj) (hb : Stacks.AlgebraicGeometry.Space.IsEtale B S hS b)
    (b' : yoneda.obj T' ⟶ X.obj) (hb' : Stacks.AlgebraicGeometry.Space.IsEtale B S hS b')
    (fl : T' ⟶ T) (hfl : Stacks.AlgebraicGeometry.Space.IsEtale B S hS (yoneda.map fl))
    (hbb : yoneda.map fl ≫ b = b')
    (t : Stacks.AlgebraicGeometry.Space.SmallEtaleTwoIso B S hS
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS b ≫ l))
      (Stacks.AlgebraicGeometry.Space.smallEtaleComp B S hS ψ
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS b))))
    (t' : Stacks.AlgebraicGeometry.Space.SmallEtaleTwoIso B S hS
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS b' ≫ l))
      (Stacks.AlgebraicGeometry.Space.smallEtaleComp B S hS ψ
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS b'))))
    (G : Sheaf (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS Y.obj) (Type u)) :
    Stacks.AlgebraicGeometry.Space.chartSectionsComparison B S hS ψ l b hb t G ≫
        ((Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS l).toToposHom.inverseImage.obj G).obj.map
          (ObjectProperty.homMk (CostructuredArrow.homMk fl hbb) :
            Stacks.AlgebraicGeometry.Space.etaleChartObj B S hS b' hb' ⟶ Stacks.AlgebraicGeometry.Space.etaleChartObj B S hS b hb).op =
      (ψ.toToposHom.inverseImage.obj G).obj.map
          (ObjectProperty.homMk (CostructuredArrow.homMk fl hbb) :
            Stacks.AlgebraicGeometry.Space.etaleChartObj B S hS b' hb' ⟶ Stacks.AlgebraicGeometry.Space.etaleChartObj B S hS b hb).op ≫
        Stacks.AlgebraicGeometry.Space.chartSectionsComparison B S hS ψ l b' hb' t' G := by
  subst hbb
  rw [Stacks.AlgebraicGeometry.Space.chartSectionsComparison_eq, Stacks.AlgebraicGeometry.Space.chartSectionsComparison_eq,
    Stacks.AlgebraicGeometry.Space.chartInverseImageComparison_restrict B S hS ψ l b hb fl hfl hb' t t']
  exact (((Stacks.AlgebraicGeometry.Space.chartInverseImageComparison B S hS ψ l b hb t).hom.app G).hom.naturality
    (ObjectProperty.homMk (CostructuredArrow.homMk fl (Category.comp_id _)) :
      Stacks.AlgebraicGeometry.Space.etaleChartObj B S hS (X := Stacks.AlgebraicGeometry.yonedaSpace B S hS T) (yoneda.map fl) hfl ⟶
        Stacks.AlgebraicGeometry.Space.selfChart B S hS T).op).symm

/-! ### Gluing over the cofinal family -/

section Glue

variable (P : ∀ T : Stacks.AlgebraicGeometry.BigFppfOver B S hS, (yoneda.obj T ⟶ X.obj) → Prop)
    (τ : ∀ Vc : Stacks.AlgebraicGeometry.Space.CofinalChart B S hS P, Stacks.AlgebraicGeometry.Space.SmallEtaleTwoIso B S hS
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS
        (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS Vc.obj.obj.hom ≫ l))
      (Stacks.AlgebraicGeometry.Space.smallEtaleComp B S hS ψ
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS Vc.obj.obj.hom))))

/-- The étaleness of a chart of the cofinal subcategory, as a morphism of presheaves. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isEtale_cofinalChart_hom (Vc : Stacks.AlgebraicGeometry.Space.CofinalChart B S hS P) :
    Stacks.AlgebraicGeometry.Space.IsEtale B S hS Vc.obj.obj.hom :=
  (Stacks.AlgebraicGeometry.Space.isEtale_iff_presheaf_of_yoneda B S hS Vc.obj.obj.hom).2 Vc.obj.property

/-- The étaleness of the morphism of charts underlying a morphism of the cofinal
subcategory. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isEtale_yoneda_map_cofinalChart_hom {Vc Vc' : Stacks.AlgebraicGeometry.Space.CofinalChart B S hS P} (r : Vc' ⟶ Vc) :
    Stacks.AlgebraicGeometry.Space.IsEtale B S hS (yoneda.map r.hom.hom.left) :=
  (Stacks.AlgebraicGeometry.Space.isEtale_iff_presheaf_of_yoneda B S hS (yoneda.map r.hom.hom.left)).2
    (Stacks.AlgebraicGeometry.Space.SmallEtale.presheaf_etale_yoneda_map B S hS r.hom.hom.left Vc'.obj.property
      Vc.obj.property (CostructuredArrow.w r.hom.hom))

/-- **The chartwise comparison on sections, at an object of the cofinal subcategory.** -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.cofinalChartSections (Vc : Stacks.AlgebraicGeometry.Space.CofinalChart B S hS P)
    (G : Sheaf (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS Y.obj) (Type u)) :
    (ψ.toToposHom.inverseImage.obj G).obj.obj
        (op ((Stacks.AlgebraicGeometry.Space.cofinalChartInclusion B S hS P).obj Vc)) ⟶
      ((Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS l).toToposHom.inverseImage.obj G).obj.obj
        (op ((Stacks.AlgebraicGeometry.Space.cofinalChartInclusion B S hS P).obj Vc)) :=
  Stacks.AlgebraicGeometry.Space.chartSectionsComparison B S hS ψ l Vc.obj.obj.hom
    (Stacks.AlgebraicGeometry.Space.isEtale_cofinalChart_hom B S hS P Vc) (τ Vc) G

/-- The chartwise comparison on sections is invertible. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_cofinalChartSections (Vc : Stacks.AlgebraicGeometry.Space.CofinalChart B S hS P)
    (G : Sheaf (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS Y.obj) (Type u)) :
    IsIso (Stacks.AlgebraicGeometry.Space.cofinalChartSections B S hS ψ l P τ Vc G) := by
  change IsIso (((Stacks.AlgebraicGeometry.Space.chartInverseImageComparison B S hS ψ l Vc.obj.obj.hom
    (Stacks.AlgebraicGeometry.Space.isEtale_cofinalChart_hom B S hS P Vc) (τ Vc)).hom.app G).hom.app
      (op (Stacks.AlgebraicGeometry.Space.selfChart B S hS Vc.obj.obj.left)))
  infer_instance

attribute [local instance] Stacks.AlgebraicGeometry.Space.isIso_cofinalChartSections

/-- **The chartwise comparison on sections is natural in the chart.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.cofinalChartSections_naturality {Vc Vc' : Stacks.AlgebraicGeometry.Space.CofinalChart B S hS P} (r : Vc' ⟶ Vc)
    (G : Sheaf (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS Y.obj) (Type u)) :
    Stacks.AlgebraicGeometry.Space.cofinalChartSections B S hS ψ l P τ Vc G ≫
        ((Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS l).toToposHom.inverseImage.obj G).obj.map
          ((Stacks.AlgebraicGeometry.Space.cofinalChartInclusion B S hS P).map r).op =
      (ψ.toToposHom.inverseImage.obj G).obj.map
          ((Stacks.AlgebraicGeometry.Space.cofinalChartInclusion B S hS P).map r).op ≫
        Stacks.AlgebraicGeometry.Space.cofinalChartSections B S hS ψ l P τ Vc' G :=
  Stacks.AlgebraicGeometry.Space.chartSectionsComparison_naturality B S hS ψ l Vc.obj.obj.hom
    (Stacks.AlgebraicGeometry.Space.isEtale_cofinalChart_hom B S hS P Vc) Vc'.obj.obj.hom
    (Stacks.AlgebraicGeometry.Space.isEtale_cofinalChart_hom B S hS P Vc') r.hom.hom.left
    (Stacks.AlgebraicGeometry.Space.isEtale_yoneda_map_cofinalChart_hom B S hS P r) (CostructuredArrow.w r.hom.hom)
    (τ Vc) (τ Vc') G

/-- Equal morphisms of sheaves have equal components. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.sheaf_hom_app_congr {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {F G : Sheaf J (Type u)} {m m' : F ⟶ G} (h : m = m') (X : Cᵒᵖ) :
    m.hom.app X = m'.hom.app X := by
  rw [h]

/-- **The chartwise comparison on sections is natural in the sheaf.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.cofinalChartSections_naturality_sheaf (Vc : Stacks.AlgebraicGeometry.Space.CofinalChart B S hS P)
    {G G' : Sheaf (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS Y.obj) (Type u)} (g : G ⟶ G') :
    (ψ.toToposHom.inverseImage.map g).hom.app
          (op ((Stacks.AlgebraicGeometry.Space.cofinalChartInclusion B S hS P).obj Vc)) ≫
        Stacks.AlgebraicGeometry.Space.cofinalChartSections B S hS ψ l P τ Vc G' =
      Stacks.AlgebraicGeometry.Space.cofinalChartSections B S hS ψ l P τ Vc G ≫
        ((Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS l).toToposHom.inverseImage.map g).hom.app
          (op ((Stacks.AlgebraicGeometry.Space.cofinalChartInclusion B S hS P).obj Vc)) :=
  Stacks.AlgebraicGeometry.Space.sheaf_hom_app_congr
    ((Stacks.AlgebraicGeometry.Space.chartInverseImageComparison B S hS ψ l Vc.obj.obj.hom
      (Stacks.AlgebraicGeometry.Space.isEtale_cofinalChart_hom B S hS P Vc) (τ Vc)).hom.naturality g) _

variable [hcd : (Stacks.AlgebraicGeometry.Space.cofinalChartInclusion B S hS P).IsCoverDense (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)]

/-- **The chartwise comparison, as a morphism of the restrictions of the two inverse images to
the cofinal subcategory.** -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.cofinalChartRestrictedHom
    (G : Sheaf (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS Y.obj) (Type u)) :
    ((Stacks.AlgebraicGeometry.Space.cofinalChartInclusion B S hS P).sheafPushforwardContinuous (Type u)
        (Stacks.AlgebraicGeometry.Space.cofinalChartTopology B S hS P) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)).obj
        (ψ.toToposHom.inverseImage.obj G) ⟶
      ((Stacks.AlgebraicGeometry.Space.cofinalChartInclusion B S hS P).sheafPushforwardContinuous (Type u)
        (Stacks.AlgebraicGeometry.Space.cofinalChartTopology B S hS P) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)).obj
        ((Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS l).toToposHom.inverseImage.obj G) :=
  ObjectProperty.homMk
    { app := fun Vcop => Stacks.AlgebraicGeometry.Space.cofinalChartSections B S hS ψ l P τ Vcop.unop G
      naturality := fun _ _ r =>
        (Stacks.AlgebraicGeometry.Space.cofinalChartSections_naturality B S hS ψ l P τ r.unop G).symm }

/-- The chartwise comparison is invertible as a morphism of restrictions. -/
instance _root_.Stacks.AlgebraicGeometry.Space.isIso_cofinalChartRestrictedHom
    (G : Sheaf (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS Y.obj) (Type u)) :
    IsIso (Stacks.AlgebraicGeometry.Space.cofinalChartRestrictedHom B S hS ψ l P τ G) := by
  have happ : ∀ Vcop : (Stacks.AlgebraicGeometry.Space.CofinalChart B S hS P)ᵒᵖ,
      IsIso ((Stacks.AlgebraicGeometry.Space.cofinalChartRestrictedHom B S hS ψ l P τ G).hom.app Vcop) :=
    fun Vcop => Stacks.AlgebraicGeometry.Space.isIso_cofinalChartSections B S hS ψ l P τ Vcop.unop G
  rw [← ObjectProperty.isIso_hom_iff]
  exact NatIso.isIso_of_isIso_app _

/-- **The chartwise comparison, as an isomorphism of the restrictions of the two inverse-image
functors to the cofinal subcategory.** -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.cofinalChartRestrictedIso :
    ψ.toToposHom.inverseImage ⋙
        (Stacks.AlgebraicGeometry.Space.cofinalChartInclusion B S hS P).sheafPushforwardContinuous (Type u)
          (Stacks.AlgebraicGeometry.Space.cofinalChartTopology B S hS P) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj) ≅
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS l).toToposHom.inverseImage ⋙
        (Stacks.AlgebraicGeometry.Space.cofinalChartInclusion B S hS P).sheafPushforwardContinuous (Type u)
          (Stacks.AlgebraicGeometry.Space.cofinalChartTopology B S hS P) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj) :=
  NatIso.ofComponents (fun G => asIso (Stacks.AlgebraicGeometry.Space.cofinalChartRestrictedHom B S hS ψ l P τ G))
    (fun {_ _} g => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun Vcop =>
      Stacks.AlgebraicGeometry.Space.cofinalChartSections_naturality_sheaf B S hS ψ l P τ Vcop.unop g)))


/-- **The glued comparison of the two inverse images.**  Restriction of sheaves to a dense
subsite is fully faithful, so the chartwise isomorphism of restrictions comes from a unique
isomorphism `ψ⁻¹ ≅ l_small⁻¹` of functors on all of the small étale site of `X`, naturality in
the sheaf included. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.cofinalChartGlobalComparison :
    ψ.toToposHom.inverseImage ≅
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS l).toToposHom.inverseImage :=
  Stacks.CategoryTheory.Functor.IsDenseSubsite.natIsoOfRestriction (Stacks.AlgebraicGeometry.Space.cofinalChartTopology B S hS P)
    (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj) (Stacks.AlgebraicGeometry.Space.cofinalChartInclusion B S hS P) (Type u)
    (Stacks.AlgebraicGeometry.Space.cofinalChartRestrictedIso B S hS ψ l P τ)

/-- The glued comparison restricts to the chartwise one. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.map_cofinalChartGlobalComparison_hom_app
    (G : Sheaf (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS Y.obj) (Type u)) :
    ((Stacks.AlgebraicGeometry.Space.cofinalChartInclusion B S hS P).sheafPushforwardContinuous (Type u)
        (Stacks.AlgebraicGeometry.Space.cofinalChartTopology B S hS P) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)).map
        ((Stacks.AlgebraicGeometry.Space.cofinalChartGlobalComparison B S hS ψ l P τ).hom.app G) =
      (Stacks.AlgebraicGeometry.Space.cofinalChartRestrictedIso B S hS ψ l P τ).hom.app G :=
  Functor.map_preimage _ _

/-- The glued comparison, read on sections over a chart of the cofinal subcategory, is the
chartwise comparison there. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.cofinalChartGlobalComparison_hom_app_app (Vc : Stacks.AlgebraicGeometry.Space.CofinalChart B S hS P)
    (G : Sheaf (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS Y.obj) (Type u)) :
    ((Stacks.AlgebraicGeometry.Space.cofinalChartGlobalComparison B S hS ψ l P τ).hom.app G).hom.app
        (op ((Stacks.AlgebraicGeometry.Space.cofinalChartInclusion B S hS P).obj Vc)) =
      Stacks.AlgebraicGeometry.Space.cofinalChartSections B S hS ψ l P τ Vc G :=
  Stacks.AlgebraicGeometry.Space.sheaf_hom_app_congr (Stacks.AlgebraicGeometry.Space.map_cofinalChartGlobalComparison_hom_app B S hS ψ l P τ G) _

/-- **The glued comparison satisfies the structure-map compatibility.**  Restriction to the
cofinal subcategory is faithful, so the identity may be checked over the `P`-charts, where it is
the chartwise compatibility read on sections. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.cofinalChartGlobalComparison_compat :
    (Stacks.AlgebraicGeometry.Space.cofinalChartGlobalComparison B S hS ψ l P τ).hom.app
          ((Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y).forgetRing.obj
            (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y).O) ≫
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS X).forgetRing.map
          (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS l).fSharpInverseImage =
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS X).forgetRing.map ψ.fSharpInverseImage := by
  refine ((Stacks.AlgebraicGeometry.Space.cofinalChartInclusion B S hS P).sheafPushforwardContinuous (Type u)
    (Stacks.AlgebraicGeometry.Space.cofinalChartTopology B S hS P) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)).map_injective
    (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun Vcop => ?_)))
  refine Eq.trans (congrArg
    (fun z => z ≫ ((Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS X).forgetRing.map
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS l).fSharpInverseImage).hom.app
          (op ((Stacks.AlgebraicGeometry.Space.cofinalChartInclusion B S hS P).obj Vcop.unop)))
    (Stacks.AlgebraicGeometry.Space.cofinalChartGlobalComparison_hom_app_app B S hS ψ l P τ Vcop.unop
      ((Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y).forgetRing.obj
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y).O))) ?_
  exact Stacks.AlgebraicGeometry.Space.sheaf_hom_app_congr
    (Stacks.AlgebraicGeometry.Space.chartInverseImageComparison_compat B S hS ψ l Vcop.unop.obj.obj.hom
      (Stacks.AlgebraicGeometry.Space.isEtale_cofinalChart_hom B S hS P Vcop.unop) (τ Vcop.unop)) _

include P τ hcd in
/-- **`ψ` is induced by `l`**, given a chartwise 2-isomorphism over every object of the cofinal
subcategory. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.inducesSmallEtaleRingedToposHom_of_cofinalChartTwoIso :
    Stacks.AlgebraicGeometry.Space.InducesSmallEtaleRingedToposHom B S hS l ψ :=
  ⟨Stacks.AlgebraicGeometry.RingedToposHom.TwoIso.ofInverseImageIso
    (p := Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS l) (q := ψ)
    (Stacks.AlgebraicGeometry.Space.cofinalChartGlobalComparison B S hS ψ l P τ)
    (Stacks.AlgebraicGeometry.Space.cofinalChartGlobalComparison_compat B S hS ψ l P τ)⟩

end Glue

attribute [local instance] Stacks.AlgebraicGeometry.Space.isIso_cofinalChartSections

/-- **Gluing chartwise 2-isomorphisms of small étale ringed topoi over a cofinal family of
charts.**  Let `ψ` be a morphism of the small étale ringed topoi of two algebraic spaces `X` and
`Y` over `S`, let `l : X ⟶ Y`, and let `P` be a cofinal class of affine étale charts of `X`.  If
over every affine `P`-chart `b : h_T ⟶ X` the restriction of `ψ` along `b` is induced by
`b ≫ l`, then `ψ` is induced by `l`.

This is step 6 of the proof of [Stacks Project, Tag 04KL], the descent of the 2-isomorphisms.
No compatibility of the chartwise 2-isomorphisms is assumed: over a chart the 2-isomorphism is
unique by the rigidity of [Stacks Project, Tag 04KK]. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.inducesSmallEtaleRingedToposHom_of_cofinal
    (P : ∀ T : Stacks.AlgebraicGeometry.BigFppfOver B S hS, (yoneda.obj T ⟶ X.obj) → Prop)
    (hP : Stacks.AlgebraicGeometry.Space.IsCofinalChartFamily B S hS P)
    (ht : ∀ T : Stacks.AlgebraicGeometry.BigFppfOver B S hS, Stacks.AlgebraicGeometry.IsAffineOver B S hS T →
      ∀ b : yoneda.obj T ⟶ X.obj, Stacks.AlgebraicGeometry.Space.IsEtale B S hS b → P T b →
        Stacks.AlgebraicGeometry.Space.InducesSmallEtaleRingedToposHom B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS b ≫ l)
          (Stacks.AlgebraicGeometry.Space.smallEtaleComp B S hS ψ
            (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS (Stacks.AlgebraicGeometry.Space.etaleChartToSpace B S hS b)))) :
    Stacks.AlgebraicGeometry.Space.InducesSmallEtaleRingedToposHom B S hS l ψ := by
  let := Stacks.AlgebraicGeometry.Space.isCoverDense_cofinalChartInclusion B S hS P hP
  exact Stacks.AlgebraicGeometry.Space.inducesSmallEtaleRingedToposHom_of_cofinalChartTwoIso B S hS ψ l P
    (fun Vc => (ht Vc.obj.obj.left Vc.property.1 Vc.obj.obj.hom
      (Stacks.AlgebraicGeometry.Space.isEtale_cofinalChart_hom B S hS P Vc) Vc.property.2).some)

end AlgebraicGeometry.Space

end
