module

public import StacksFrontier.AlgebraicGeometry.Spaces.ModuleDirectImage

/-!
# The structure map of a morphism of algebraic spaces

Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S` contained in a big fppf
site `B`.  Stacks 03G8 attaches to `f` a morphism of the small étale *ringed topoi* of `X` and
`Y`.  This file constructs the part of that datum which does not need a morphism of topoi: the
structure map

`f♯ : 𝒪_Y ⟶ f_*𝒪_X`

as a homomorphism of sheaves of rings on the small étale site of `Y`, where `f_*` is
`AlgebraicGeometry.Space.smallEtaleDirectImage`, the direct image of sheaves of sets at the
universe of the structure rings.  No adjoint and no left exactness of an inverse image is
used, and that is the point: the direct image of modules of Stacks 03D6, part (1) consumes
exactly this map, so with it the direct image
`AlgebraicGeometry.Space.modulePushforward : Mod(𝒪_X) ⥤ Mod(𝒪_Y)` becomes unconditional.

The construction is the one of Stacks 03G8: on an étale scheme chart `V` of `Y`, a regular
function on `V` is sent to the family of its pullbacks along the induced morphisms of schemes
`V' ⟶ V`, one for each étale scheme chart `V'` of `X` above the algebraic space `X ×_Y V`.
That family is a section of the direct image because the sections of the direct image over `V`
are exactly the limit of the sections of `𝒪_X` over those charts: the quasi-inverse of the
comparison equivalence of Stacks 03G1 is the right Kan extension along the comparison functor,
and that Kan extension is pointwise.

## Main definitions

* `Stacks.Sheaves.ToposPullback.pullbackRingSheafMapOfNatTrans` is the morphism of
  inverse-image sheaves of rings induced by a natural transformation of the two
  finite-product-preserving functors of sheaves of sets.
* `AlgebraicGeometry.Space.structureRingSheaf` is the structure sheaf of an algebraic space as
  a sheaf of (not necessarily commutative) rings, the ring sheaf in which its sheaves of
  modules are indexed, and `AlgebraicGeometry.Space.structureSetSheaf` is the sheaf of sets
  underlying it.
* `AlgebraicGeometry.Space.chartBaseChangeMap` is the morphism of schemes `V' ⟶ V` induced by
  a chart `V'` of `X` above `X ×_Y V`, and `AlgebraicGeometry.Space.chartPullback` is pullback
  of regular functions along it.
* `AlgebraicGeometry.Space.structureMapApp` is the structure map on sections over an étale
  chart of `Y`, and `AlgebraicGeometry.Space.structureSharp` is the structure map
  `f♯ : 𝒪_Y ⟶ f_*𝒪_X` itself.
* `AlgebraicGeometry.Space.modulePushforward` is the direct image of `𝒪_X`-modules along `f`,
  read as `𝒪_Y`-modules along `f♯`: Stacks 03D6, part (1) for the small étale sites, with no
  hypothesis.

## Main results

* `AlgebraicGeometry.Space.smallEtaleComparisonRanIso`: the quasi-inverse of the comparison
  equivalence of Stacks 03G1 is the right Kan extension along the comparison functor, both
  being right adjoint to the comparison restriction.  This is what makes the sections of the
  direct image a limit over the étale charts.
* `AlgebraicGeometry.Space.chartProjection_structureMapApp` pins the structure map down: its
  projection to the chart `V'` is pullback of functions along `V' ⟶ V`.  Together with
  `AlgebraicGeometry.Space.chartProjection_ext`, which says that a section of the direct image
  is determined by its chart projections, this characterizes `structureSharp` completely.

## Implementation notes

The sections of `f_*𝒪_X` over an étale chart `V` of `Y` carry the ring structure *transported*
along the direct image, in the sense of `CategoryTheory.Sheaf.ringObjRing`, so the four
homomorphism properties of the structure map are not formalities.  Each is proved by projecting
to the étale charts of `X` above `X ×_Y V`, where
`CategoryTheory.Sheaf.ringAddObj_naturality` and its siblings turn the transported operation
into the transported operation of the sections functor, which
`CategoryTheory.Sheaf.sectionsFunctor_map_ringAddHom` identifies with the honest one.  The
projection used for this is `AlgebraicGeometry.Space.chartProjection`, built as a natural
transformation of *sections functors* — restriction followed by the counit of the comparison
adjunction — rather than as the bare cone projection, precisely so that those naturality
lemmas apply to it; `AlgebraicGeometry.Space.chartProjection_app_apply` identifies it with the
cone projection.

`AlgebraicGeometry.Space.smallEtaleDirectImageRan` is the direct image of sheaves of sets with
the `CategoryTheory.Functor.asEquivalence` quasi-inverse of the comparison replaced by
`CategoryTheory.Functor.sheafPushforwardCocontinuous`.  The two are isomorphic, by uniqueness
of right adjoints, but not equal — the former is `CategoryTheory.Functor.inv`, extracted from
an `IsEquivalence` instance — so the structure map is built against the Kan extension form,
where the pointwise limit is available, and transported to
`AlgebraicGeometry.Space.structureRingSheafDirectImage` at the very end by
`Stacks.Sheaves.ToposPullback.pullbackRingSheafMapOfNatTrans`.

What this file does not provide, but Stacks 03G8 asserts, is the morphism of ringed topoi
itself.  That is built in
`StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleRingedToposHom.lean` as
`AlgebraicGeometry.Space.smallEtaleRingedToposHom`, out of
`AlgebraicGeometry.Space.smallToposMorphismTypeU`
(`StacksFrontier/AlgebraicGeometry/Spaces/SpacesEtaleEssentiallySmall.lean`), which is a
`MorphismOfTopoi` and whose `preservesFiniteLimits` field is exactly the left exactness of the
spaces-étale inverse image at the universe of the structure rings.

The composition law for the structure map alone, `(g ≫ f)♯` versus `f♯` followed by `f_*(g♯)`,
is `AlgebraicGeometry.Space.structureSharpRanSet_comp`, and its ringed-topoi form is
`AlgebraicGeometry.Space.smallEtaleRingedToposHom_comp_fSharp`; both are in
`StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleStructureMapComp.lean`.

## References

* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 03G1](https://stacks.math.columbia.edu/tag/03G1)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open Stacks.Sheaves.ToposPullback

namespace Stacks.Sheaves.ToposPullback

universe ww ww' vv uu vv' uu'

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  (J : GrothendieckTopology C) {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww'})]
  {Φ Φ' : Sheaf K (Type ww') ⥤ Sheaf J (Type ww)}
  [PreservesFiniteProducts Φ] [PreservesFiniteProducts Φ']
  (O : Sheaf K RingCat.{ww'})

/-- A natural transformation between finite-product-preserving functors of sheaves of sets
induces a morphism between the inverse images of a sheaf of rings along them. -/
noncomputable def pullbackRingSheafMapOfNatTrans (θ : Φ ⟶ Φ') :
    pullbackRingSheaf J Φ O ⟶ pullbackRingSheaf J Φ' O where
  hom :=
    { app := fun Z ↦
        letI := CategoryTheory.Sheaf.ringObjRing O (Φ ⋙ CategoryTheory.Sheaf.sectionsFunctor J Z)
        letI := CategoryTheory.Sheaf.ringObjRing O (Φ' ⋙ CategoryTheory.Sheaf.sectionsFunctor J Z)
        RingCat.ofHom (CategoryTheory.Sheaf.ringObjHom O (Functor.whiskerRight θ (CategoryTheory.Sheaf.sectionsFunctor J Z)))
      naturality := fun Z₁ Z₂ g ↦ by
        refine RingCat.hom_ext (RingHom.ext fun x ↦ ?_)
        exact NatTrans.naturality_apply (θ.app (CategoryTheory.Sheaf.ringSheaf O)).hom g x }

/-- The morphism induced by a natural transformation is that transformation on underlying
sheaves of sets. -/
@[simp]
lemma ringSheafMap_pullbackRingSheafMapOfNatTrans (θ : Φ ⟶ Φ') :
    (sheafCompose J (forget RingCat.{ww})).map (pullbackRingSheafMapOfNatTrans J O θ) =
      θ.app (CategoryTheory.Sheaf.ringSheaf O) :=
  CategoryTheory.Sheaf.hom_ext_sections fun _ _ ↦ rfl

end Stacks.Sheaves.ToposPullback

namespace AlgebraicGeometry.Space

universe u

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}

/-! ### The spaces-étale direct image as a right Kan extension -/

/-- The comparison functor of Stacks 03G1 is cocontinuous. -/
instance _root_.Stacks.AlgebraicGeometry.Space.isCocontinuous_comparisonFunctor (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) :
    (Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS X).IsCocontinuous
      (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj) (Stacks.AlgebraicGeometry.Space.SpacesEtale.topology B S hS X) :=
  (Stacks.AlgebraicGeometry.Space.comparisonFunctor_specialCocontinuous B S hS X).1

/-- Right Kan extensions of presheaves of sets valued in the universe of the structure rings
exist along the comparison functor of Stacks 03G1. -/
instance _root_.Stacks.AlgebraicGeometry.Space.hasPointwiseRightKanExtension_comparisonFunctor (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (F : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)ᵒᵖ ⥤ Type u) :
    (Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS X).op.HasPointwiseRightKanExtension F :=
  fun _ ↦ inferInstance

/-- The right Kan extension along the comparison functor of Stacks 03G1, on sheaves of sets
valued in the universe of the structure rings: a quasi-inverse of the comparison equivalence
whose sections are computed by a limit over the étale scheme charts. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.Space.smallEtaleComparisonRan (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) :
    Sheaf (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj) (Type u) ⥤
      Sheaf (Stacks.AlgebraicGeometry.Space.SpacesEtale.topology B S hS X) (Type u) :=
  (Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS X).sheafPushforwardCocontinuous (Type u)
    (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj) (Stacks.AlgebraicGeometry.Space.SpacesEtale.topology B S hS X)

/-- The quasi-inverse of the comparison equivalence of Stacks 03G1 is the right Kan extension
along the comparison functor: both are right adjoint to the comparison restriction. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.smallEtaleComparisonRanIso (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) :
    (Stacks.AlgebraicGeometry.Space.smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse ≅
      Stacks.AlgebraicGeometry.Space.smallEtaleComparisonRan B S hS X :=
  Adjunction.rightAdjointUniq (Stacks.AlgebraicGeometry.Space.smallEtaleComparisonRestriction B S hS X).asEquivalence.toAdjunction
    ((Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS X).sheafAdjunctionCocontinuous (Type u)
      (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj) (Stacks.AlgebraicGeometry.Space.SpacesEtale.topology B S hS X))

/-- The direct image of sheaves of sets on the small étale sites, with the quasi-inverse of the
comparison equivalence replaced by the right Kan extension along the comparison functor. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.smallEtaleDirectImageRan (f : X ⟶ Y) :
    Sheaf (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj) (Type u) ⥤
      Sheaf (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS Y.obj) (Type u) :=
  Stacks.AlgebraicGeometry.Space.smallEtaleComparisonRan B S hS X ⋙
    (Stacks.AlgebraicGeometry.Space.spacesBaseChange B S hS f).functor.sheafPushforwardContinuous (Type u)
      (Stacks.AlgebraicGeometry.Space.SpacesEtale.topology B S hS Y) (Stacks.AlgebraicGeometry.Space.SpacesEtale.topology B S hS X) ⋙
    Stacks.AlgebraicGeometry.Space.smallEtaleComparisonRestriction B S hS Y

/-- The direct image of sheaves of sets is the right Kan extension form of itself. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.smallEtaleDirectImageRanIso (f : X ⟶ Y) :
    Stacks.AlgebraicGeometry.Space.smallEtaleDirectImage B S hS f ≅ Stacks.AlgebraicGeometry.Space.smallEtaleDirectImageRan B S hS f :=
  Functor.isoWhiskerRight (Stacks.AlgebraicGeometry.Space.smallEtaleComparisonRanIso B S hS X) _

/-- The right Kan extension form of the direct image preserves finite products, being
isomorphic to the direct image. -/
instance _root_.Stacks.AlgebraicGeometry.Space.smallEtaleDirectImageRan_preservesFiniteProducts (f : X ⟶ Y) :
    PreservesFiniteProducts (Stacks.AlgebraicGeometry.Space.smallEtaleDirectImageRan B S hS f) :=
  ⟨fun _ ↦ preservesLimitsOfShape_of_natIso (Stacks.AlgebraicGeometry.Space.smallEtaleDirectImageRanIso B S hS f)⟩

/-! ### The chartwise pullback of regular functions -/

/-- The algebraic space `X ×_Y V`, étale over `X`, attached to an étale scheme chart `V`
of `Y`. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.Space.chartBaseChange (f : X ⟶ Y) (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj) :
    Stacks.AlgebraicGeometry.Space.SpacesEtale B S hS X :=
  (Stacks.AlgebraicGeometry.Space.spacesBaseChange B S hS f).functor.obj ((Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS Y).obj V)

/-- Given an étale scheme chart `V` of `Y` and an étale scheme chart of `X` over `X ×_Y V`,
the induced morphism of the underlying objects of the big fppf site of `S`: the Yoneda
preimage of the composite with the cartesian projection to `V`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.chartBaseChangeMap (f : X ⟶ Y) (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj)
    (j : StructuredArrow (op (Stacks.AlgebraicGeometry.Space.chartBaseChange B S hS f V)) (Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS X).op) :
    (Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS X.obj).obj j.right.unop ⟶ (Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS Y.obj).obj V :=
  yoneda.preimage
    (((Stacks.AlgebraicGeometry.Space.SpacesEtale.toSpaces B S hS X).map j.hom.unop ≫
      (Stacks.AlgebraicGeometry.Space.spacesBaseChange B S hS f).projection.app ((Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS Y).obj V)).hom)

/-- The chartwise morphism is characterized by its Yoneda morphism, which is the composite of
the given morphism with the cartesian projection. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.yoneda_map_chartBaseChangeMap (f : X ⟶ Y) (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj)
    (j : StructuredArrow (op (Stacks.AlgebraicGeometry.Space.chartBaseChange B S hS f V)) (Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS X).op) :
    yoneda.map (Stacks.AlgebraicGeometry.Space.chartBaseChangeMap B S hS f V j) =
      ((Stacks.AlgebraicGeometry.Space.SpacesEtale.toSpaces B S hS X).map j.hom.unop ≫
        (Stacks.AlgebraicGeometry.Space.spacesBaseChange B S hS f).projection.app ((Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS Y).obj V)).hom :=
  yoneda.map_preimage _

/-- The Yoneda morphism of a chart morphism is the comparison functor's morphism of algebraic
spaces, as an equality of morphisms of presheaves. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.toSpaces_comparisonFunctor_map_hom (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    {U V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj} (k : U ⟶ V) :
    ((Stacks.AlgebraicGeometry.Space.SpacesEtale.toSpaces B S hS X).map ((Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS X).map k)).hom =
      yoneda.map ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS X.obj).map k) :=
  eq_of_heq (Stacks.AlgebraicGeometry.Space.comparisonFunctor_map B S hS X k)

/-- The chartwise morphisms are compatible with morphisms of charts of `X` over `X ×_Y V`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartBaseChangeMap_comp (f : X ⟶ Y) (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj)
    {j₁ j₂ : StructuredArrow (op (Stacks.AlgebraicGeometry.Space.chartBaseChange B S hS f V)) (Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS X).op}
    (φ : j₁ ⟶ j₂) :
    Stacks.AlgebraicGeometry.Space.chartBaseChangeMap B S hS f V j₂ =
      (Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS X.obj).map φ.right.unop ≫ Stacks.AlgebraicGeometry.Space.chartBaseChangeMap B S hS f V j₁ := by
  apply yoneda.map_injective
  have hw : j₂.hom.unop =
      (Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS X).map φ.right.unop ≫ j₁.hom.unop :=
    congrArg Quiver.Hom.unop (StructuredArrow.w φ).symm
  rw [Functor.map_comp, Stacks.AlgebraicGeometry.Space.yoneda_map_chartBaseChangeMap, Stacks.AlgebraicGeometry.Space.yoneda_map_chartBaseChangeMap, hw,
    Functor.map_comp, Category.assoc,
    ← Stacks.AlgebraicGeometry.Space.toSpaces_comparisonFunctor_map_hom B S hS X φ.right.unop]
  rfl

/-- The chartwise morphisms are compatible with morphisms of charts of `Y`: base changing a
chart morphism of `Y` and composing is pulling back along it. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartBaseChangeMap_map (f : X ⟶ Y) {V₁ V₂ : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj} (m : V₁ ⟶ V₂)
    (j : StructuredArrow (op (Stacks.AlgebraicGeometry.Space.chartBaseChange B S hS f V₁)) (Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS X).op) :
    Stacks.AlgebraicGeometry.Space.chartBaseChangeMap B S hS f V₂
        (StructuredArrow.mk
          (((Stacks.AlgebraicGeometry.Space.spacesBaseChange B S hS f).functor.map
            ((Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS Y).map m)).op ≫ j.hom)) =
      Stacks.AlgebraicGeometry.Space.chartBaseChangeMap B S hS f V₁ j ≫ (Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS Y.obj).map m := by
  apply yoneda.map_injective
  rw [Functor.map_comp, Stacks.AlgebraicGeometry.Space.yoneda_map_chartBaseChangeMap, Stacks.AlgebraicGeometry.Space.yoneda_map_chartBaseChangeMap,
    ← Stacks.AlgebraicGeometry.Space.toSpaces_comparisonFunctor_map_hom B S hS Y m]
  have hn : (Stacks.AlgebraicGeometry.Space.SpacesEtale.toSpaces B S hS X).map ((Stacks.AlgebraicGeometry.Space.spacesBaseChange B S hS f).functor.map
        ((Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS Y).map m)) ≫
        (Stacks.AlgebraicGeometry.Space.spacesBaseChange B S hS f).projection.app ((Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS Y).obj V₂) =
      (Stacks.AlgebraicGeometry.Space.spacesBaseChange B S hS f).projection.app ((Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS Y).obj V₁) ≫
        (Stacks.AlgebraicGeometry.Space.SpacesEtale.toSpaces B S hS Y).map ((Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS Y).map m) :=
    (Stacks.AlgebraicGeometry.Space.spacesBaseChange B S hS f).projection.naturality _
  change (((Stacks.AlgebraicGeometry.Space.SpacesEtale.toSpaces B S hS X).map
      (j.hom.unop ≫ (Stacks.AlgebraicGeometry.Space.spacesBaseChange B S hS f).functor.map
        ((Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS Y).map m)) ≫ _)).hom = _
  rw [Functor.map_comp, Category.assoc, hn]
  rfl

/-! ### The structure map -/

/-- The structure sheaf of an algebraic space as a sheaf of (not necessarily commutative)
rings on its small étale site, in which its sheaves of modules are indexed. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.Space.structureRingSheaf (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) :
    Sheaf (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj) RingCat.{u} :=
  (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property).O)

/-- The sheaf of sets underlying the structure sheaf of an algebraic space. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.Space.structureSetSheaf (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) :
    Sheaf (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj) (Type u) :=
  (sheafCompose (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj) (forget RingCat.{u})).obj
    (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)

/-- Pullback of regular functions from an étale chart `V` of `Y` to an étale chart of `X`
over `X ×_Y V`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.chartPullback (f : X ⟶ Y) (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj)
    (j : StructuredArrow (op (Stacks.AlgebraicGeometry.Space.chartBaseChange B S hS f V)) (Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS X).op) :
    (Stacks.AlgebraicGeometry.Space.structureSetSheaf B S hS Y).obj.obj (op V) ⟶
      (Stacks.AlgebraicGeometry.Space.structureSetSheaf B S hS X).obj.obj j.right :=
  (forget CommRingCat.{u}).map
    (Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (Stacks.AlgebraicGeometry.Space.chartBaseChangeMap B S hS f V j)).op)

/-- Regular functions pulled back along a morphism that factors as `b ≫ c` are pulled back along
`c` and then `b`. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.forget_map_Gamma_toScheme_op_of_eq_comp {P Q R : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
    {a : P ⟶ R} {b : P ⟶ Q} {c : Q ⟶ R} (h : a = b ≫ c) :
    (forget CommRingCat.{u}).map (Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map a).op) =
      (forget CommRingCat.{u}).map (Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map c).op) ≫
        (forget CommRingCat.{u}).map (Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map b).op) := by
  rw [h, Functor.map_comp, op_comp, Functor.map_comp, Functor.map_comp]

/-- Pullback of functions is compatible with morphisms of charts of `X` over `X ×_Y V`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartPullback_comp (f : X ⟶ Y) (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj)
    {j₁ j₂ : StructuredArrow (op (Stacks.AlgebraicGeometry.Space.chartBaseChange B S hS f V)) (Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS X).op}
    (φ : j₁ ⟶ j₂) :
    Stacks.AlgebraicGeometry.Space.chartPullback B S hS f V j₂ =
      Stacks.AlgebraicGeometry.Space.chartPullback B S hS f V j₁ ≫
        (Stacks.AlgebraicGeometry.Space.structureSetSheaf B S hS X).obj.map φ.right := by
  exact Stacks.AlgebraicGeometry.Space.forget_map_Gamma_toScheme_op_of_eq_comp B S hS (Stacks.AlgebraicGeometry.Space.chartBaseChangeMap_comp B S hS f V φ)

/-- The cone of chartwise pullbacks of regular functions, whose limit is the sections of the
direct image of the structure sheaf over `V`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.chartPullbackCone (f : X ⟶ Y) (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj) :
    Cone (StructuredArrow.proj (op (Stacks.AlgebraicGeometry.Space.chartBaseChange B S hS f V))
      (Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS X).op ⋙ (Stacks.AlgebraicGeometry.Space.structureSetSheaf B S hS X).obj) where
  pt := (Stacks.AlgebraicGeometry.Space.structureSetSheaf B S hS Y).obj.obj (op V)
  π :=
    { app := fun j ↦ Stacks.AlgebraicGeometry.Space.chartPullback B S hS f V j
      naturality := fun _ _ φ ↦
        (Category.id_comp _).trans (Stacks.AlgebraicGeometry.Space.chartPullback_comp B S hS f V φ) }

/-- The sections of the direct image of the structure sheaf of `X` over an étale chart `V`
of `Y` are the limit of the sections of the structure sheaf of `X` over the étale charts of
`X` above `X ×_Y V`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.chartIsLimit (f : X ⟶ Y) (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj) :
    IsLimit ((Functor.RightExtension.mk _
      ((Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS X).op.ranCounit.app
        (Stacks.AlgebraicGeometry.Space.structureSetSheaf B S hS X).obj)).coneAt
      (op (Stacks.AlgebraicGeometry.Space.chartBaseChange B S hS f V))) :=
  (Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS X).op.isPointwiseRightKanExtensionRanCounit
    (Stacks.AlgebraicGeometry.Space.structureSetSheaf B S hS X).obj (op (Stacks.AlgebraicGeometry.Space.chartBaseChange B S hS f V))

/-- The structure map on sections over an étale chart `V` of `Y`: a regular function on `V` is
sent to the family of its pullbacks to the étale charts of `X` above `X ×_Y V`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.structureMapApp (f : X ⟶ Y) (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj) :
    (Stacks.AlgebraicGeometry.Space.structureSetSheaf B S hS Y).obj.obj (op V) ⟶
      ((Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS X).op.ran.obj
        (Stacks.AlgebraicGeometry.Space.structureSetSheaf B S hS X).obj).obj
        (op (Stacks.AlgebraicGeometry.Space.chartBaseChange B S hS f V)) :=
  (Stacks.AlgebraicGeometry.Space.chartIsLimit B S hS f V).lift (Stacks.AlgebraicGeometry.Space.chartPullbackCone B S hS f V)

/-- The projection of the sections of the direct image over `V` to the sections of the
structure sheaf of `X` over an étale chart above `X ×_Y V`, as a natural transformation of
sections functors: restriction along the given morphism followed by the counit of the
comparison adjunction. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.chartProjection (f : X ⟶ Y) (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj)
    (j : StructuredArrow (op (Stacks.AlgebraicGeometry.Space.chartBaseChange B S hS f V)) (Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS X).op) :
    Stacks.AlgebraicGeometry.Space.smallEtaleDirectImageRan B S hS f ⋙
        Stacks.CategoryTheory.Sheaf.sectionsFunctor (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS Y.obj) (op V) ⟶
      Stacks.CategoryTheory.Sheaf.sectionsFunctor (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj) j.right :=
  Functor.whiskerLeft (Stacks.AlgebraicGeometry.Space.smallEtaleComparisonRan B S hS X) (Stacks.CategoryTheory.Sheaf.sectionsRestrict j.hom) ≫
    Functor.whiskerRight ((Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS X).sheafAdjunctionCocontinuous (Type u)
        (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj) (Stacks.AlgebraicGeometry.Space.SpacesEtale.topology B S hS X)).counit
      (Stacks.CategoryTheory.Sheaf.sectionsFunctor (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj) j.right)

/-- The projection natural transformation is, on the structure sheaf, the projection of the
limit cone. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartProjection_app_apply (f : X ⟶ Y) (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj)
    (j : StructuredArrow (op (Stacks.AlgebraicGeometry.Space.chartBaseChange B S hS f V)) (Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS X).op)
    (a : ((Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS X).op.ran.obj (Stacks.AlgebraicGeometry.Space.structureSetSheaf B S hS X).obj).obj
      (op (Stacks.AlgebraicGeometry.Space.chartBaseChange B S hS f V))) :
    (Stacks.AlgebraicGeometry.Space.chartProjection B S hS f V j).app (Stacks.AlgebraicGeometry.Space.structureSetSheaf B S hS X) a =
      ((Functor.RightExtension.mk _
        ((Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS X).op.ranCounit.app
          (Stacks.AlgebraicGeometry.Space.structureSetSheaf B S hS X).obj)).coneAt
        (op (Stacks.AlgebraicGeometry.Space.chartBaseChange B S hS f V))).π.app j a := by
  have h : (((Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS X).sheafAdjunctionCocontinuous (Type u)
        (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj) (Stacks.AlgebraicGeometry.Space.SpacesEtale.topology B S hS X)).counit.app
        (Stacks.AlgebraicGeometry.Space.structureSetSheaf B S hS X)).hom =
      (Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS X).op.ranCounit.app (Stacks.AlgebraicGeometry.Space.structureSetSheaf B S hS X).obj := by
    rw [Functor.sheafAdjunctionCocontinuous_counit_app_hom, Functor.ranAdjunction_counit]
  change (((Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS X).sheafAdjunctionCocontinuous (Type u)
        (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj) (Stacks.AlgebraicGeometry.Space.SpacesEtale.topology B S hS X)).counit.app
        (Stacks.AlgebraicGeometry.Space.structureSetSheaf B S hS X)).hom.app j.right
      (((Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS X).op.ran.obj (Stacks.AlgebraicGeometry.Space.structureSetSheaf B S hS X).obj).map j.hom a) = _
  rw [h]
  rfl

/-- The structure map followed by a chart projection is pullback of functions along the
induced morphism of charts. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartProjection_structureMapApp (f : X ⟶ Y) (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj)
    (j : StructuredArrow (op (Stacks.AlgebraicGeometry.Space.chartBaseChange B S hS f V)) (Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS X).op)
    (g : ToType ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Y).obj.obj (op V))) :
    (Stacks.AlgebraicGeometry.Space.chartProjection B S hS f V j).app (Stacks.AlgebraicGeometry.Space.structureSetSheaf B S hS X)
        (Stacks.AlgebraicGeometry.Space.structureMapApp B S hS f V g) =
      Stacks.AlgebraicGeometry.Space.chartPullback B S hS f V j g := by
  rw [Stacks.AlgebraicGeometry.Space.chartProjection_app_apply]
  exact congrArg (fun φ ↦ φ g)
    ((Stacks.AlgebraicGeometry.Space.chartIsLimit B S hS f V).fac (Stacks.AlgebraicGeometry.Space.chartPullbackCone B S hS f V) j)

/-- Pullback of regular functions along the induced morphism of charts, as a ring
homomorphism. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.chartPullbackRingHom (f : X ⟶ Y) (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj)
    (j : StructuredArrow (op (Stacks.AlgebraicGeometry.Space.chartBaseChange B S hS f V)) (Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS X).op) :
    (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Y).obj.obj (op V) →+*
      (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).obj.obj j.right :=
  (Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (Stacks.AlgebraicGeometry.Space.chartBaseChangeMap B S hS f V j)).op).hom

/-- Sections over an étale chart `V` of `Y` of the direct image, as a functor of the sheaf
on the small étale site of `X`. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.Space.directImageSections (f : X ⟶ Y) (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj) :
    Sheaf (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj) (Type u) ⥤ Type u :=
  Stacks.AlgebraicGeometry.Space.smallEtaleDirectImageRan B S hS f ⋙
    Stacks.CategoryTheory.Sheaf.sectionsFunctor (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS Y.obj) (op V)

/-- Two sections of the direct image over `V` agree as soon as all their chart projections
agree: the sections are a limit over the charts. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartProjection_ext (f : X ⟶ Y) (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj)
    {a b : ((Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS X).op.ran.obj (Stacks.AlgebraicGeometry.Space.structureSetSheaf B S hS X).obj).obj
      (op (Stacks.AlgebraicGeometry.Space.chartBaseChange B S hS f V))}
    (h : ∀ j, (Stacks.AlgebraicGeometry.Space.chartProjection B S hS f V j).app (Stacks.AlgebraicGeometry.Space.structureSetSheaf B S hS X) a =
      (Stacks.AlgebraicGeometry.Space.chartProjection B S hS f V j).app (Stacks.AlgebraicGeometry.Space.structureSetSheaf B S hS X) b) :
    a = b := by
  refine (Types.isLimitEquivSections (Stacks.AlgebraicGeometry.Space.chartIsLimit B S hS f V)).injective
    (Subtype.ext (funext fun j ↦ ?_))
  exact (Stacks.AlgebraicGeometry.Space.chartProjection_app_apply B S hS f V j a).symm.trans
    ((h j).trans (Stacks.AlgebraicGeometry.Space.chartProjection_app_apply B S hS f V j b))

/-- The structure map on sections is additive for the transported addition. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.structureMapApp_add (f : X ⟶ Y) (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj)
    (x y : ToType ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Y).obj.obj (op V))) :
    Stacks.AlgebraicGeometry.Space.structureMapApp B S hS f V (x + y) =
      Stacks.CategoryTheory.Sheaf.ringAddObj (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X) (Stacks.AlgebraicGeometry.Space.directImageSections B S hS f V)
        (Stacks.AlgebraicGeometry.Space.structureMapApp B S hS f V x) (Stacks.AlgebraicGeometry.Space.structureMapApp B S hS f V y) := by
  refine Stacks.AlgebraicGeometry.Space.chartProjection_ext B S hS f V (fun j ↦ ?_)
  refine (Stacks.AlgebraicGeometry.Space.chartProjection_structureMapApp B S hS f V j (x + y)).trans ?_
  refine ((Stacks.AlgebraicGeometry.Space.chartPullbackRingHom B S hS f V j).map_add x y).trans ?_
  refine (congrArg₂ (· + ·) (Stacks.AlgebraicGeometry.Space.chartProjection_structureMapApp B S hS f V j x).symm
    (Stacks.AlgebraicGeometry.Space.chartProjection_structureMapApp B S hS f V j y).symm).trans ?_
  exact (Stacks.CategoryTheory.Sheaf.sectionsFunctor_map_ringAddHom (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X) j.right _ _).symm.trans
    (Stacks.CategoryTheory.Sheaf.ringAddObj_naturality (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)
      (Stacks.AlgebraicGeometry.Space.chartProjection B S hS f V j) _ _).symm

/-- The structure map on sections is multiplicative for the transported multiplication. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.structureMapApp_mul (f : X ⟶ Y) (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj)
    (x y : ToType ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Y).obj.obj (op V))) :
    Stacks.AlgebraicGeometry.Space.structureMapApp B S hS f V (x * y) =
      Stacks.CategoryTheory.Sheaf.ringMulObj (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X) (Stacks.AlgebraicGeometry.Space.directImageSections B S hS f V)
        (Stacks.AlgebraicGeometry.Space.structureMapApp B S hS f V x) (Stacks.AlgebraicGeometry.Space.structureMapApp B S hS f V y) := by
  refine Stacks.AlgebraicGeometry.Space.chartProjection_ext B S hS f V (fun j ↦ ?_)
  refine (Stacks.AlgebraicGeometry.Space.chartProjection_structureMapApp B S hS f V j (x * y)).trans ?_
  refine ((Stacks.AlgebraicGeometry.Space.chartPullbackRingHom B S hS f V j).map_mul x y).trans ?_
  refine (congrArg₂ (· * ·) (Stacks.AlgebraicGeometry.Space.chartProjection_structureMapApp B S hS f V j x).symm
    (Stacks.AlgebraicGeometry.Space.chartProjection_structureMapApp B S hS f V j y).symm).trans ?_
  exact (Stacks.CategoryTheory.Sheaf.sectionsFunctor_map_ringMulHom (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X) j.right _ _).symm.trans
    (Stacks.CategoryTheory.Sheaf.ringMulObj_naturality (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)
      (Stacks.AlgebraicGeometry.Space.chartProjection B S hS f V j) _ _).symm

/-- The structure map on sections preserves the zero section. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.structureMapApp_zero (f : X ⟶ Y) (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj) :
    Stacks.AlgebraicGeometry.Space.structureMapApp B S hS f V (0 : ToType ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Y).obj.obj (op V))) =
      Stacks.CategoryTheory.Sheaf.ringZeroObj (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X) (Stacks.AlgebraicGeometry.Space.directImageSections B S hS f V) := by
  refine Stacks.AlgebraicGeometry.Space.chartProjection_ext B S hS f V (fun j ↦ ?_)
  refine (Stacks.AlgebraicGeometry.Space.chartProjection_structureMapApp B S hS f V j 0).trans ?_
  refine (Stacks.AlgebraicGeometry.Space.chartPullbackRingHom B S hS f V j).map_zero.trans ?_
  exact (Stacks.CategoryTheory.Sheaf.sectionsFunctor_map_ringZeroHom (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X) j.right _).symm.trans
    (Stacks.CategoryTheory.Sheaf.ringZeroObj_naturality (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)
      (Stacks.AlgebraicGeometry.Space.chartProjection B S hS f V j)).symm

/-- The structure map on sections preserves the unit section. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.structureMapApp_one (f : X ⟶ Y) (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj) :
    Stacks.AlgebraicGeometry.Space.structureMapApp B S hS f V (1 : ToType ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Y).obj.obj (op V))) =
      Stacks.CategoryTheory.Sheaf.ringOneObj (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X) (Stacks.AlgebraicGeometry.Space.directImageSections B S hS f V) := by
  refine Stacks.AlgebraicGeometry.Space.chartProjection_ext B S hS f V (fun j ↦ ?_)
  refine (Stacks.AlgebraicGeometry.Space.chartProjection_structureMapApp B S hS f V j 1).trans ?_
  refine (Stacks.AlgebraicGeometry.Space.chartPullbackRingHom B S hS f V j).map_one.trans ?_
  exact (Stacks.CategoryTheory.Sheaf.sectionsFunctor_map_ringOneHom (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X) j.right _).symm.trans
    (Stacks.CategoryTheory.Sheaf.ringOneObj_naturality (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)
      (Stacks.AlgebraicGeometry.Space.chartProjection B S hS f V j)).symm

/-- Restricting a section of the direct image along a morphism of charts of `Y` and projecting
to a chart of `X` is projecting to the base-changed chart. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartProjection_map (f : X ⟶ Y) {V₁ V₂ : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj} (m : V₁ ⟶ V₂)
    (j : StructuredArrow (op (Stacks.AlgebraicGeometry.Space.chartBaseChange B S hS f V₁)) (Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS X).op)
    (a : ((Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS X).op.ran.obj (Stacks.AlgebraicGeometry.Space.structureSetSheaf B S hS X).obj).obj
      (op (Stacks.AlgebraicGeometry.Space.chartBaseChange B S hS f V₂))) :
    (Stacks.AlgebraicGeometry.Space.chartProjection B S hS f V₁ j).app (Stacks.AlgebraicGeometry.Space.structureSetSheaf B S hS X)
        (((Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS X).op.ran.obj (Stacks.AlgebraicGeometry.Space.structureSetSheaf B S hS X).obj).map
          ((Stacks.AlgebraicGeometry.Space.spacesBaseChange B S hS f).functor.map
            ((Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS Y).map m)).op a) =
      (Stacks.AlgebraicGeometry.Space.chartProjection B S hS f V₂ (StructuredArrow.mk
        (((Stacks.AlgebraicGeometry.Space.spacesBaseChange B S hS f).functor.map
          ((Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS Y).map m)).op ≫ j.hom))).app
        (Stacks.AlgebraicGeometry.Space.structureSetSheaf B S hS X) a := by
  rw [Stacks.AlgebraicGeometry.Space.chartProjection_app_apply, Stacks.AlgebraicGeometry.Space.chartProjection_app_apply]
  simp only [Functor.RightExtension.coneAt_π_app, types_comp_apply, Functor.RightExtension.mk_left,
    Functor.RightExtension.mk_hom, StructuredArrow.mk_right, StructuredArrow.mk_hom_eq_self,
    ← Functor.map_comp_apply]
  rfl

/-- Pullback of functions along a base-changed chart morphism is restriction followed by
pullback. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartPullback_map (f : X ⟶ Y) {V₁ V₂ : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj} (m : V₁ ⟶ V₂)
    (j : StructuredArrow (op (Stacks.AlgebraicGeometry.Space.chartBaseChange B S hS f V₁)) (Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS X).op)
    (x : ToType ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Y).obj.obj (op V₂))) :
    Stacks.AlgebraicGeometry.Space.chartPullback B S hS f V₂ (StructuredArrow.mk
        (((Stacks.AlgebraicGeometry.Space.spacesBaseChange B S hS f).functor.map
          ((Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS Y).map m)).op ≫ j.hom)) x =
      Stacks.AlgebraicGeometry.Space.chartPullback B S hS f V₁ j ((Stacks.AlgebraicGeometry.Space.structureSetSheaf B S hS Y).obj.map m.op x) := by
  exact congrArg (fun φ ↦ φ x)
    (Stacks.AlgebraicGeometry.Space.forget_map_Gamma_toScheme_op_of_eq_comp B S hS (Stacks.AlgebraicGeometry.Space.chartBaseChangeMap_map B S hS f m j))

/-- The structure map on sections is natural in the étale chart of `Y`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.structureMapApp_naturality (f : X ⟶ Y) {V₁ V₂ : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj} (m : V₁ ⟶ V₂)
    (x : ToType ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Y).obj.obj (op V₂))) :
    Stacks.AlgebraicGeometry.Space.structureMapApp B S hS f V₁ ((Stacks.AlgebraicGeometry.Space.structureSetSheaf B S hS Y).obj.map m.op x) =
      ((Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS X).op.ran.obj (Stacks.AlgebraicGeometry.Space.structureSetSheaf B S hS X).obj).map
        ((Stacks.AlgebraicGeometry.Space.spacesBaseChange B S hS f).functor.map ((Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS Y).map m)).op
        (Stacks.AlgebraicGeometry.Space.structureMapApp B S hS f V₂ x) := by
  refine Stacks.AlgebraicGeometry.Space.chartProjection_ext B S hS f V₁ (fun j ↦ ?_)
  refine (Stacks.AlgebraicGeometry.Space.chartProjection_structureMapApp B S hS f V₁ j _).trans (Eq.symm ?_)
  refine (Stacks.AlgebraicGeometry.Space.chartProjection_map B S hS f m j _).trans ?_
  exact (Stacks.AlgebraicGeometry.Space.chartProjection_structureMapApp B S hS f V₂ _ x).trans
    (Stacks.AlgebraicGeometry.Space.chartPullback_map B S hS f m j x)

/-! ### The structure map and the direct image of modules -/

/-- The structure map `f♯ : 𝒪_Y ⟶ f_*𝒪_X` as a morphism of sheaves of rings on the small
étale site of `Y`, with the direct image taken in its right Kan extension form: on an étale
chart `V` of `Y` it sends a regular function to the family of its pullbacks to the étale charts
of `X` above `X ×_Y V`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.structureSharpRan (f : X ⟶ Y) :
    Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Y ⟶
      pullbackRingSheaf.{u, u, u, u + 1, u, u + 1} (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS Y.obj)
        (Stacks.AlgebraicGeometry.Space.smallEtaleDirectImageRan B S hS f) (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X) where
  hom :=
    { app := fun Z ↦
        letI := Stacks.CategoryTheory.Sheaf.ringObjRing (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)
          (Stacks.AlgebraicGeometry.Space.smallEtaleDirectImageRan B S hS f ⋙
            Stacks.CategoryTheory.Sheaf.sectionsFunctor (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS Y.obj) Z)
        RingCat.ofHom
        { toFun := Stacks.AlgebraicGeometry.Space.structureMapApp B S hS f Z.unop
          map_add' := Stacks.AlgebraicGeometry.Space.structureMapApp_add B S hS f Z.unop
          map_mul' := Stacks.AlgebraicGeometry.Space.structureMapApp_mul B S hS f Z.unop
          map_zero' := Stacks.AlgebraicGeometry.Space.structureMapApp_zero B S hS f Z.unop
          map_one' := Stacks.AlgebraicGeometry.Space.structureMapApp_one B S hS f Z.unop }
      naturality := fun _ _ g ↦ by
        refine RingCat.hom_ext (RingHom.ext fun x ↦ ?_)
        exact Stacks.AlgebraicGeometry.Space.structureMapApp_naturality B S hS f g.unop x }

/-- **Stacks 03G8, the structure map.** For a morphism `f : X ⟶ Y` of algebraic spaces, the
canonical homomorphism `f♯ : 𝒪_Y ⟶ f_*𝒪_X` of sheaves of rings on the small étale site
of `Y`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.structureSharp (f : X ⟶ Y) :
    Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Y ⟶ Stacks.AlgebraicGeometry.Space.structureRingSheafDirectImage B S hS f :=
  Stacks.AlgebraicGeometry.Space.structureSharpRan B S hS f ≫
    pullbackRingSheafMapOfNatTrans (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS Y.obj)
      (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X) (Stacks.AlgebraicGeometry.Space.smallEtaleDirectImageRanIso B S hS f).inv

/-- **Stacks 03D6, part (1)**, unconditionally, and the direct-image half of Stacks 03LU: the
direct image of `𝒪_X`-modules along a morphism of algebraic spaces, read as `𝒪_Y`-modules by
restriction of scalars along the structure map.

The inverse-image half of Stacks 03LU is
`AlgebraicGeometry.Space.modulePullback`, and the adjunction is
`AlgebraicGeometry.Space.modulePullbackAdjunction`
(`StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleModulePullback.lean`), whose right adjoint is
this functor itself: the direct image of Stacks 03D6, part (1) attached to the morphism of small
étale ringed topoi of Stacks 03G8 is identified with it by
`AlgebraicGeometry.Space.modulePushforwardIso`. -/
@[stacks 03LU "pushforward"]
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.modulePushforward (f : X ⟶ Y) :
    Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property ⥤ Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS Y.obj Y.property :=
  Stacks.AlgebraicGeometry.Space.modulePushforwardOfStructureMap B S hS f (Stacks.AlgebraicGeometry.Space.structureSharp B S hS f)

end AlgebraicGeometry.Space

end
