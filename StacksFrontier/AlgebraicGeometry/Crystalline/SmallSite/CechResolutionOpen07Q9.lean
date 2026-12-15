module

public import StacksFrontier.AlgebraicGeometry.Crystalline.Cosimplicial.DoubleComplexRowQuasiIso
public import StacksFrontier.AlgebraicGeometry.Crystalline.SmallSite.CechResolutionGood07Q9
public import StacksFrontier.AlgebraicGeometry.Crystalline.SmallSite.CrisZariskiSquareEval07Q9
public import StacksFrontier.CategoryTheory.Sites.Cohomology.ChaoticSite.DerivedColimitPointResolution
public import StacksFrontier.CategoryTheory.Sites.Cohomology.ProCechInjective

/-!
# The sections over an open mapped into the Čech double complex

Fix a global crystalline situation `(p, (S, I, γ), X)`, an open `W` of `X`, and a cosimplicial
system `T(n)_e` of objects of `Cris(X/S)` which is a *pro-covering of `W`* in the sense of
`StacksFrontier/CategoryTheory/Sites/Cohomology/ProCechInjective.lean` (`IsOpenProCovering`): its
members lie over `W`, the objects with affine ambient scheme cover, every such object over `W`
maps to some `T(0)_e`, and they satisfy the pro-product condition.  This file is the "α" half of
the derived Čech comparison in the proof of [Stacks, Tag 07Q9]; the "β" half is
`StacksFrontier/AlgebraicGeometry/Crystalline/SmallSite/CechResolutionGood07Q9.lean`, and both land
in the total complex of `...SmallSite.cechDoubleComplex T K`.

For a complex `K^•` of *injective* abelian sheaves on `Cris(X/S)` the Čech complex
`lim_e K^a(T(•)_e)` of each `K^a` is, by `Stacks.ProCech.quasiIso_augmentationMap`, a resolution
of the sections of `K^a` over the objects lying over `W`, which are the sections over `W` of the
direct image `u_{X/S, *}K^a` (`zariskiSectionsIso`).  So the augmentation

`Γ(W, u_{X/S, *}K^•) ⟶ Tot(lim_e K^•(T(•)_e))`

is a quasi-isomorphism, by [Stacks, Tag 0133] applied to the flip of the Čech double complex.

## Main definitions

Everything below lives in the namespace `Crystalline.GlobalCrystallineSituation.SmallSite`.

* `LiesOver`, `HasAffineAmbient` — the two properties of objects of `Cris(X/S)` involved.
* `zariskiSectionsIso` — **`Γ(W, u_{X/S, *}G) ≅ lim_{B over W} G(B)`**, natural in `G`
  (`zariskiSectionsIso_hom_naturality`), with projections `zariskiDirectImageEval`
  (`zariskiSectionsIso_hom_π`).
* `IsOpenProCovering` — the hypotheses on `T`.
* `openAugmentation` — `Γ(W, u_{X/S, *}G) ⟶ lim_e G(T(0)_e)`, with projections
  `zariskiDirectImageEval` (`openAugmentation_π`).
* `openSectionsComplex` — the complex `Γ(W, u_{X/S, *}K^•)`.
* `openRowAugmentation` — the augmentation into the row `n = 0` of the flip of the Čech double
  complex.
* **`cechAugmentationOpen`** — the comparison `Γ(W, u_{X/S, *}K^•) ⟶ Tot(cechDoubleComplex T K)`.

## Main results

* `exact_openAugmentation` — `0 → Γ(W, u_* G) → lim_e G(T(0)_e) → lim_e G(T(1)_e)` is exact.
* `openRowAugmentation_hypotheses` — the hypotheses of [Stacks, Tag 0133] for the flip.
* **`quasiIso_cechAugmentationOpen`** — the comparison is a quasi-isomorphism.
* `cechAugmentationOpen_f_eq` — its components.
* **`cechAugmentationOpen_naturality`** — it is natural in the complex of injectives.

## References

* [Stacks Project, Tag 07Q9](https://stacks.math.columbia.edu/tag/07Q9)
* [Stacks Project, Tag 0133](https://stacks.math.columbia.edu/tag/0133)
-/

attribute [local instance high]
  Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

attribute [local instance high]
  Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.instHasSheafifyAddCommGrpCat
  Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.instWEqualsLocallyBijectiveAddCommGrpCat
  Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.instHasSheafifyBigAddCommGrpCat
  Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.instHasSheafifyOpensAddCommGrpCat

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicTopology Opposite Simplicial

universe u

noncomputable section

namespace Crystalline.GlobalCrystallineSituation.SmallSite

variable (S : Stacks.Crystalline.GlobalCrystallineSituation.{u})

/-- The property of an object of `Cris(X/S)` of lying over the open `W` of `X`. -/
abbrev _root_.Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.LiesOver (W : S.X.Opens) : ObjectProperty (Stacks.Crystalline.GlobalCrystallineSituation.CrystallineThickening S) :=
  fun B => (Stacks.Crystalline.GlobalCrystallineSituation.forgetToOpens S).obj B ≤ W

/-- Lying over `W` is inherited along morphisms. -/
theorem _root_.Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.liesOver_of_hom (W : S.X.Opens) ⦃B' B : Stacks.Crystalline.GlobalCrystallineSituation.CrystallineThickening S⦄ (f : B' ⟶ B)
    (h : Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.LiesOver S W B) : Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.LiesOver S W B' :=
  (leOfHom ((Stacks.Crystalline.GlobalCrystallineSituation.forgetToOpens S).map f)).trans h

/-- The property of an object of `Cris(X/S)` of having affine ambient scheme. -/
abbrev _root_.Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.HasAffineAmbient : ObjectProperty (Stacks.Crystalline.GlobalCrystallineSituation.CrystallineThickening S) :=
  fun B => IsAffine B.obj.thickening.target.scheme

/-- The objects lying over `W` index the limit computing `Γ(W, u_{X/S, *}G)`: the comparison
functor from the full subcategory of objects lying over `W` to the structured arrows of
`forgetToOpens` under `W`.  It is an equivalence, the category of opens being thin. -/
def _root_.Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.liesOverToStructuredArrow (W : S.X.Opens) :
    (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.LiesOver S W).FullSubcategoryᵒᵖ ⥤ StructuredArrow (op W) (Stacks.Crystalline.GlobalCrystallineSituation.forgetToOpens S).op where
  obj B := StructuredArrow.mk (Y := op B.unop.obj) (homOfLE B.unop.property).op
  map f := StructuredArrow.homMk f.unop.hom.op (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

/-- The comparison functor is faithful. -/
instance _root_.Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.instFaithfulOppositeFullSubcategoryCrystallineThickeningLiesOverStructuredArrowOpensXOpOpForgetToOpensLiesOverToStructuredArrow (W : S.X.Opens) : (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.liesOverToStructuredArrow S W).Faithful where
  map_injective {B B'} f g h := by
    have := congrArg (fun k => k.right.unop) h
    exact Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ this)

/-- The comparison functor is full. -/
instance _root_.Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.instFullOppositeFullSubcategoryCrystallineThickeningLiesOverStructuredArrowOpensXOpOpForgetToOpensLiesOverToStructuredArrow (W : S.X.Opens) : (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.liesOverToStructuredArrow S W).Full where
  map_surjective {B B'} g :=
    ⟨(ObjectProperty.homMk g.right.unop : B'.unop ⟶ B.unop).op, by
      ext; rfl⟩

/-- The comparison functor is essentially surjective. -/
instance _root_.Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.instEssSurjOppositeFullSubcategoryCrystallineThickeningLiesOverStructuredArrowOpensXOpOpForgetToOpensLiesOverToStructuredArrow (W : S.X.Opens) : (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.liesOverToStructuredArrow S W).EssSurj where
  mem_essImage X := ⟨op ⟨X.right.unop, leOfHom X.hom.unop⟩,
    ⟨StructuredArrow.isoMk (Iso.refl _) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))⟩⟩

/-- The comparison functor is an equivalence. -/
instance _root_.Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.instIsEquivalenceOppositeFullSubcategoryCrystallineThickeningLiesOverStructuredArrowOpensXOpOpForgetToOpensLiesOverToStructuredArrow (W : S.X.Opens) : (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.liesOverToStructuredArrow S W).IsEquivalence where

/-- **`Γ(W, u_{X/S, *}G)` is the limit of `G` over the objects lying over `W`**: the limit over
the structured arrows of `zariskiDirectImageObjObjIsoLimit`, reindexed along the equivalence
`liesOverToStructuredArrow`. -/
def _root_.Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.zariskiSectionsIso (W : S.X.Opens) (G : Sheaf (Stacks.Crystalline.GlobalCrystallineSituation.smallTopology S) AddCommGrpCat.{u + 1}) :
    ((Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.zariskiDirectImage S).obj G).obj.obj (op W) ≅
      Stacks.ProCech.sectionsOver (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.LiesOver S W) G.obj :=
  Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.zariskiDirectImageObjObjIsoLimit S G W ≪≫
    asIso (limit.pre (StructuredArrow.proj (op W) (Stacks.Crystalline.GlobalCrystallineSituation.forgetToOpens S).op ⋙ G.obj)
      (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.liesOverToStructuredArrow S W)) ≪≫
    HasLimit.isoOfNatIso (NatIso.ofComponents (fun _ => Iso.refl _))

/-- The projections of `zariskiSectionsIso` are `zariskiDirectImageEval`. -/
@[reassoc]
theorem _root_.Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.zariskiSectionsIso_hom_π (W : S.X.Opens) (G : Sheaf (Stacks.Crystalline.GlobalCrystallineSituation.smallTopology S) AddCommGrpCat.{u + 1})
    (B : Stacks.Crystalline.GlobalCrystallineSituation.CrystallineThickening S) (hB : Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.LiesOver S W B) :
    (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.zariskiSectionsIso S W G).hom ≫ Stacks.ProCech.sectionsOverπ (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.LiesOver S W) G.obj B hB =
      Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.zariskiDirectImageEval S hB G := by
  simp only [Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.zariskiSectionsIso, Stacks.ProCech.sectionsOverπ, Iso.trans_hom, asIso_hom,
    Category.assoc, HasLimit.isoOfNatIso_hom_π, limit.pre_π_assoc]
  exact Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.zariskiDirectImageObjObjIsoLimit_hom_π S hB G


/-- The projections of `zariskiSectionsIso`, indexed by the full subcategory. -/
@[reassoc]
theorem _root_.Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.zariskiSectionsIso_hom_limit_π (W : S.X.Opens)
    (G : Sheaf (Stacks.Crystalline.GlobalCrystallineSituation.smallTopology S) AddCommGrpCat.{u + 1}) (B : (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.LiesOver S W).FullSubcategoryᵒᵖ) :
    (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.zariskiSectionsIso S W G).hom ≫ limit.π ((Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.LiesOver S W).ι.op ⋙ G.obj) B =
      Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.zariskiDirectImageEval S B.unop.property G :=
  Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.zariskiSectionsIso_hom_π S W G B.unop.obj B.unop.property

/-- **`zariskiSectionsIso` is natural in the sheaf.** -/
theorem _root_.Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.zariskiSectionsIso_hom_naturality (W : S.X.Opens)
    {G H : Sheaf (Stacks.Crystalline.GlobalCrystallineSituation.smallTopology S) AddCommGrpCat.{u + 1}} (φ : G ⟶ H) :
    ((Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.zariskiDirectImage S).map φ).hom.app (op W) ≫ (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.zariskiSectionsIso S W H).hom =
      (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.zariskiSectionsIso S W G).hom ≫
        limMap (Functor.whiskerLeft (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.LiesOver S W).ι.op φ.hom) := by
  refine limit.hom_ext fun B => ?_
  rw [Category.assoc, Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.zariskiSectionsIso_hom_limit_π, Category.assoc, limMap_π,
    Functor.whiskerLeft_app, Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.zariskiSectionsIso_hom_limit_π_assoc]
  exact Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.zariskiDirectImageEval_naturality S B.unop.property φ

/-- **The system `T` is a pro-covering of the open `W`**: the hypotheses of
`Stacks.ProCech.quasiIso_augmentationMap` for `P = LiesOver S W` and `𝒜 = HasAffineAmbient S`.
The remaining hypothesis there, that `P` is inherited along morphisms, is `liesOver_of_hom`. -/
structure _root_.Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.IsOpenProCovering (W : S.X.Opens) (T : SimplicialObject (ℕ ⥤ Stacks.Crystalline.GlobalCrystallineSituation.CrystallineThickening S)) :
    Prop where
  /-- The members of `T` lie over `W`. -/
  liesOver : ∀ n e, Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.LiesOver S W ((T.obj (op ⦋n⦌)).obj e)
  /-- The objects with affine ambient scheme cover. -/
  affine_covers : ∀ B : Stacks.Crystalline.GlobalCrystallineSituation.CrystallineThickening S,
    Sieve.generate (fun (B' : Stacks.Crystalline.GlobalCrystallineSituation.CrystallineThickening S) (_ : B' ⟶ B) => Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.HasAffineAmbient S B') ∈
      Stacks.Crystalline.GlobalCrystallineSituation.smallTopology S B
  /-- Every object with affine ambient scheme over `W` maps to some `T(0)_e`. -/
  reach : ∀ B : Stacks.Crystalline.GlobalCrystallineSituation.CrystallineThickening S, Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.HasAffineAmbient S B → Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.LiesOver S W B →
    ∃ e, Nonempty (B ⟶ (T.obj (op ⦋0⦌)).obj e)
  /-- The pro-product condition at the objects with affine ambient scheme. -/
  isProProductAt : ∀ B : Stacks.Crystalline.GlobalCrystallineSituation.CrystallineThickening S, Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.HasAffineAmbient S B →
    Stacks.ProCech.IsProProductAt T B

variable {S} {W : S.X.Opens} {T : SimplicialObject (ℕ ⥤ Stacks.Crystalline.GlobalCrystallineSituation.CrystallineThickening S)}

/-- **The augmentation `Γ(W, u_{X/S, *}G) ⟶ lim_e G(T(0)_e)`**, whose projection to the level
`e` is `zariskiDirectImageEval`. -/
def _root_.Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openAugmentation (hT : Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.IsOpenProCovering S W T)
    (G : Sheaf (Stacks.Crystalline.GlobalCrystallineSituation.smallTopology S) AddCommGrpCat.{u + 1}) :
    ((Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.zariskiDirectImage S).obj G).obj.obj (op W) ⟶ limit ((T.obj (op ⦋0⦌)).op ⋙ G.obj) :=
  limit.lift ((T.obj (op ⦋0⦌)).op ⋙ G.obj)
    { pt := ((Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.zariskiDirectImage S).obj G).obj.obj (op W)
      π :=
        { app e := Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.zariskiDirectImageEval S (hT.liesOver 0 e.unop) G
          naturality _ _ _ :=
            (Category.id_comp _).trans (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.zariskiDirectImageEval_comp S _ _ _ G).symm } }

/-- The projections of the augmentation are `zariskiDirectImageEval`. -/
@[reassoc]
theorem _root_.Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openAugmentation_π (hT : Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.IsOpenProCovering S W T)
    (G : Sheaf (Stacks.Crystalline.GlobalCrystallineSituation.smallTopology S) AddCommGrpCat.{u + 1}) (e : ℕ) :
    Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openAugmentation hT G ≫ limit.π ((T.obj (op ⦋0⦌)).op ⋙ G.obj) (op e) =
      Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.zariskiDirectImageEval S (hT.liesOver 0 e) G :=
  limit.lift_π _ _

/-- The augmentation is `Stacks.ProCech.augmentation` through `zariskiSectionsIso`. -/
theorem _root_.Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openAugmentation_eq (hT : Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.IsOpenProCovering S W T)
    (G : Sheaf (Stacks.Crystalline.GlobalCrystallineSituation.smallTopology S) AddCommGrpCat.{u + 1}) :
    (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openAugmentation hT G : _ ⟶ (Stacks.ProCech.sectionsComplex T G.obj).X 0) =
      (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.zariskiSectionsIso S W G).hom ≫ Stacks.ProCech.augmentation hT.liesOver G.obj :=
  Stacks.ProCech.sectionsComplex_hom_ext T G.obj fun e => by
    rw [Category.assoc, Stacks.ProCech.augmentation_π, Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.zariskiSectionsIso_hom_π]
    exact Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openAugmentation_π hT G e

/-- The augmentation followed by the first Čech differential vanishes. -/
theorem _root_.Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openAugmentation_comp_d (hT : Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.IsOpenProCovering S W T)
    (G : Sheaf (Stacks.Crystalline.GlobalCrystallineSituation.smallTopology S) AddCommGrpCat.{u + 1}) :
    Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openAugmentation hT G ≫ (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.sectionsComplex T G.obj).d 0 1 = 0 := by
  have h := Stacks.ProCech.augmentation_comp_d hT.liesOver G.obj
  have h' : (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openAugmentation hT G : _ ⟶ (Stacks.ProCech.sectionsComplex T G.obj).X 0) ≫
      (Stacks.ProCech.sectionsComplex T G.obj).d 0 1 = 0 :=
    (congrArg (· ≫ (Stacks.ProCech.sectionsComplex T G.obj).d 0 1)
      (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openAugmentation_eq hT G)).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) h).trans Limits.comp_zero))
  exact h'

/-- **`0 → Γ(W, u_{X/S, *}G) → lim_e G(T(0)_e) → lim_e G(T(1)_e)` is exact**, for every abelian
sheaf `G`: `Stacks.ProCech.augmentation_exact` and `Stacks.ProCech.mono_augmentation`. -/
theorem _root_.Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.exact_openAugmentation (hT : Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.IsOpenProCovering S W T)
    (G : Sheaf (Stacks.Crystalline.GlobalCrystallineSituation.smallTopology S) AddCommGrpCat.{u + 1}) :
    (ShortComplex.mk _ _ (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openAugmentation_comp_d hT G)).Exact ∧
      Mono (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openAugmentation hT G) := by
  have h1 := Stacks.ProCech.augmentation_exact G (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.liesOver_of_hom S W) hT.liesOver
    hT.affine_covers hT.reach hT.isProProductAt
  have h2 := Stacks.ProCech.mono_augmentation G (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.liesOver_of_hom S W) hT.liesOver
    hT.affine_covers hT.reach
  let e : ShortComplex.mk _ _ (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openAugmentation_comp_d hT G) ≅
      ShortComplex.mk _ _ (Stacks.ProCech.augmentation_comp_d hT.liesOver G.obj) :=
    ShortComplex.isoMk (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.zariskiSectionsIso S W G) (Iso.refl _) (Iso.refl _)
      ((Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openAugmentation_eq hT G).symm.trans (Category.comp_id _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  refine ⟨(ShortComplex.exact_iff_of_iso e).2 h1, ?_⟩
  have : Mono ((Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.zariskiSectionsIso S W G).hom ≫ Stacks.ProCech.augmentation hT.liesOver G.obj) :=
    mono_comp _ _
  exact (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openAugmentation_eq hT G) ▸ this

/-- **The Čech complex of an injective abelian sheaf along a pro-covering is exact in positive
degrees**, `Stacks.ProCech.isZero_homology_sectionsComplex`. -/
theorem _root_.Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.isZero_homology_sectionsComplex_of_injective (hT : Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.IsOpenProCovering S W T)
    (G : Sheaf (Stacks.Crystalline.GlobalCrystallineSituation.smallTopology S) AddCommGrpCat.{u + 1}) [Injective G] (n : ℕ) (hn : 1 ≤ n) :
    IsZero ((Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.sectionsComplex T G.obj).homology n) :=
  Stacks.ProCech.isZero_homology_sectionsComplex G hT.affine_covers hT.isProProductAt n hn

/-- The augmentation is natural in the sheaf. -/
theorem _root_.Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openAugmentation_naturality (hT : Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.IsOpenProCovering S W T)
    {G H : Sheaf (Stacks.Crystalline.GlobalCrystallineSituation.smallTopology S) AddCommGrpCat.{u + 1}} (φ : G ⟶ H) :
    Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openAugmentation hT G ≫ limMap (Functor.whiskerLeft (T.obj (op ⦋0⦌)).op φ.hom) =
      ((Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.zariskiDirectImage S).map φ).hom.app (op W) ≫ Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openAugmentation hT H :=
  limit.hom_ext fun e => by
    rw [Category.assoc, limMap_π, Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openAugmentation_π_assoc, Category.assoc, Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openAugmentation_π]
    exact (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.zariskiDirectImageEval_naturality S _ φ).symm

/-- **The complex `Γ(W, u_{X/S, *}K^•)`** of a complex of abelian sheaves on `Cris(X/S)`. -/
abbrev _root_.Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openSectionsComplex (W : S.X.Opens)
    (K : CochainComplex (Sheaf (Stacks.Crystalline.GlobalCrystallineSituation.smallTopology S) AddCommGrpCat.{u + 1}) ℕ) :
    CochainComplex AddCommGrpCat.{u + 1} ℕ :=
  (((sheafSections (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.opensTopology S) AddCommGrpCat.{u + 1}).obj (op W)).mapHomologicalComplex
    _).obj (((Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.zariskiDirectImage S).mapHomologicalComplex _).obj K)

/-- The augmentation `Γ(W, u_{X/S, *}K^•) ⟶ lim_e K^•(T(0)_e)` of `ℕ`-indexed complexes, the
target being the row `0` of the complex of cosimplicial groups of `K^•`. -/
def _root_.Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openAugmentationNat (hT : Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.IsOpenProCovering S W T)
    (K : CochainComplex (Sheaf (Stacks.Crystalline.GlobalCrystallineSituation.smallTopology S) AddCommGrpCat.{u + 1}) ℕ) :
    Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openSectionsComplex W K ⟶ Stacks.Crystalline.cosimplicialRowComplex ((Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechCosimplicialComplex T).obj K) 0 where
  f a := Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openAugmentation hT (K.X a)
  comm' a a' _ := Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openAugmentation_naturality hT (K.d a a')

/-- The identification of the row `0` of the double complex with the extension of the row `0` of
`cechCosimplicialComplex T K`, read through `cechDoubleComplexXXIso`, is the canonical one. -/
theorem _root_.Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cosimplicialDoubleComplexRowIso_inv_f_comp
    (K : CochainComplex (Sheaf (Stacks.Crystalline.GlobalCrystallineSituation.smallTopology S) AddCommGrpCat.{u + 1}) ℕ) (a : ℕ) :
    (Stacks.Crystalline.cosimplicialDoubleComplexRowIso ((Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechCosimplicialComplex T).obj K) 0).inv.f (a : ℤ) ≫
        (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechDoubleComplexXXIso T K 0 a).hom =
      ((Stacks.Crystalline.cosimplicialRowComplex ((Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechCosimplicialComplex T).obj K) 0).extendXIso
          ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f a)).hom := by
  let K' := (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechCosimplicialComplex T).obj K
  have h := Stacks.HomologicalComplex.extendMap_mapHomologicalComplexExtendIso_f
    (HomologicalComplex.eval AddCommGrpCat.{u + 1} (ComplexShape.up ℤ) ((0 : ℕ) : ℤ))
    (Stacks.Crystalline.cosimplicialDoubleComplexInner K') (Stacks.Crystalline.cosimplicialRowInnerIso K' 0).inv
    ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f a)
  change (HomologicalComplex.extendMap (Stacks.Crystalline.cosimplicialRowInnerIso K' 0).inv
      ComplexShape.embeddingUpNat ≫ (Stacks.Crystalline.cosimplicialRowOuterIso K' 0).hom).f (a : ℤ) ≫
      ((Stacks.Crystalline.cosimplicialDoubleComplexColumnIso K' a).hom.f ((0 : ℕ) : ℤ) ≫
        (((alternatingCofaceMapComplex AddCommGrpCat.{u + 1}).obj (K'.X a)).extendXIso
          ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f 0)).hom) = _
  refine (congrArg (· ≫ ((Stacks.Crystalline.cosimplicialDoubleComplexColumnIso K' a).hom.f ((0 : ℕ) : ℤ) ≫
      (((alternatingCofaceMapComplex AddCommGrpCat.{u + 1}).obj (K'.X a)).extendXIso
        ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f 0)).hom)) h).trans ?_
  have k1 : (HomologicalComplex.eval AddCommGrpCat.{u + 1} (ComplexShape.up ℤ)
      ((0 : ℕ) : ℤ)).map ((Stacks.Crystalline.cosimplicialDoubleComplexInner K').extendXIso
        ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f a)).inv ≫
      (Stacks.Crystalline.cosimplicialDoubleComplexColumnIso K' a).hom.f ((0 : ℕ) : ℤ) = 𝟙 _ :=
    (congrArg (fun φ => HomologicalComplex.Hom.f φ ((0 : ℕ) : ℤ))
      (Iso.inv_hom_id (Stacks.Crystalline.cosimplicialDoubleComplexColumnIso K' a))).trans
        (HomologicalComplex.id_f _ _)
  have k2 : (Stacks.Crystalline.cosimplicialRowInnerIso K' 0).inv.f a ≫
      (((alternatingCofaceMapComplex AddCommGrpCat.{u + 1}).obj (K'.X a)).extendXIso
        ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f 0)).hom = 𝟙 _ :=
    Iso.inv_hom_id (((alternatingCofaceMapComplex AddCommGrpCat.{u + 1}).obj (K'.X a)).extendXIso
        ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f 0))
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) k1)).trans
      (Category.id_comp _)))))).trans ((congrArg (_ ≫ ·) k2).trans (Category.comp_id _))

/-- **The augmentation into the row `n = 0` of the flip of the Čech double complex**: the
extension of `openAugmentationNat`, read in the row through
`Crystalline.cosimplicialDoubleComplexRowIso`. -/
def _root_.Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openRowAugmentation (hT : Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.IsOpenProCovering S W T)
    (K : CochainComplex (Sheaf (Stacks.Crystalline.GlobalCrystallineSituation.smallTopology S) AddCommGrpCat.{u + 1}) ℕ) :
    (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openSectionsComplex W K).extend ComplexShape.embeddingUpNat ⟶
      Stacks.rowZero ((Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechDoubleComplex T).obj K).flip :=
  HomologicalComplex.extendMap (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openAugmentationNat hT K) ComplexShape.embeddingUpNat ≫
    (Stacks.Crystalline.cosimplicialDoubleComplexRowIso ((Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechCosimplicialComplex T).obj K) 0).inv

/-- The augmentation in degree `a`, read through `cechDoubleComplexXXIso`. -/
theorem _root_.Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openRowAugmentation_f_comp (hT : Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.IsOpenProCovering S W T)
    (K : CochainComplex (Sheaf (Stacks.Crystalline.GlobalCrystallineSituation.smallTopology S) AddCommGrpCat.{u + 1}) ℕ) (a : ℕ) :
    (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openRowAugmentation hT K).f (a : ℤ) ≫ (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechDoubleComplexXXIso T K 0 a).hom =
      ((Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openSectionsComplex W K).extendXIso ComplexShape.embeddingUpNat
          (ComplexShape.embeddingUpNat_f a)).hom ≫ Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openAugmentation hT (K.X a) := by
  have h1 := HomologicalComplex.extendMap_f (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openAugmentationNat hT K)
    ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f a)
  have h2 := Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cosimplicialDoubleComplexRowIso_inv_f_comp (T := T) K a
  change (HomologicalComplex.extendMap (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openAugmentationNat hT K) ComplexShape.embeddingUpNat).f
      (a : ℤ) ≫ ((Stacks.Crystalline.cosimplicialDoubleComplexRowIso ((Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechCosimplicialComplex T).obj K) 0).inv.f
        (a : ℤ) ≫ (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechDoubleComplexXXIso T K 0 a).hom) = _
  rw [h2, h1]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _))))

/-- In degree `a` the augmentation identifies `Γ(W, u_* K^a)` with the kernel of the first
Čech differential. -/
theorem _root_.Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openRowAugmentation_inducesIsoKernel_nat (hT : Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.IsOpenProCovering S W T)
    (K : CochainComplex (Sheaf (Stacks.Crystalline.GlobalCrystallineSituation.smallTopology S) AddCommGrpCat.{u + 1}) ℕ) (a : ℕ) :
    ∃ hα : (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openRowAugmentation hT K).f (a : ℤ) ≫
        ((((Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechDoubleComplex T).obj K).flip).X (a : ℤ)).d 0 1 = 0,
      IsIso (kernel.lift _ _ hα) := by
  obtain ⟨hex, hm⟩ := Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.exact_openAugmentation hT (K.X a)
  have sq1 := Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openRowAugmentation_f_comp hT K a
  have sq2 := Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechDoubleComplex_d_f_comp (T := T) K 0 1 a
  have hα : (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openRowAugmentation hT K).f (a : ℤ) ≫
      ((((Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechDoubleComplex T).obj K).flip).X (a : ℤ)).d 0 1 = 0 := by
    have h2 : (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openRowAugmentation hT K).f (a : ℤ) ≫
        ((((Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechDoubleComplex T).obj K).flip).X (a : ℤ)).d 0 1 ≫
          (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechDoubleComplexXXIso T K 1 a).hom = 0 :=
      (congrArg (_ ≫ ·) sq2).trans <| (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ _) sq1).trans <| (Category.assoc _ _ _).trans <|
          (congrArg (_ ≫ ·) (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openAugmentation_comp_d hT (K.X a))).trans Limits.comp_zero
    exact (cancel_mono (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechDoubleComplexXXIso T K 1 a).hom).1
      ((Category.assoc _ _ _).trans (h2.trans Limits.zero_comp.symm))
  refine ⟨hα, ?_⟩
  let e : ShortComplex.mk _ _ hα ≅ ShortComplex.mk _ _ (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openAugmentation_comp_d hT (K.X a)) :=
    ShortComplex.isoMk ((Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openSectionsComplex W K).extendXIso ComplexShape.embeddingUpNat
      (ComplexShape.embeddingUpNat_f a))
      (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechDoubleComplexXXIso T K 0 a) (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechDoubleComplexXXIso T K 1 a) sq1.symm sq2.symm
  have : Mono ((Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openRowAugmentation hT K).f (a : ℤ)) := by
    have : Mono ((Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openRowAugmentation hT K).f (a : ℤ) ≫
        (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechDoubleComplexXXIso T K 0 a).hom) := by
      rw [sq1]
      exact @mono_comp _ _ _ _ _ _ _ _ hm
    exact mono_of_mono _ (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechDoubleComplexXXIso T K 0 a).hom
  exact Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.isIso_kernelLift_of_exact _ _ hα ((ShortComplex.exact_iff_of_iso e).2 hex)

/-- **The flip of the Čech double complex of a complex of injectives resolves
`Γ(W, u_{X/S, *}K^•)`**: the hypotheses of [Stacks, Tag 0133]. -/
theorem _root_.Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openRowAugmentation_hypotheses (hT : Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.IsOpenProCovering S W T)
    (K : CochainComplex (Sheaf (Stacks.Crystalline.GlobalCrystallineSituation.smallTopology S) AddCommGrpCat.{u + 1}) ℕ)
    [∀ a, Injective (K.X a)] :
    Stacks.Hypotheses ((Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openSectionsComplex W K).extend ComplexShape.embeddingUpNat)
      ((Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechDoubleComplex T).obj K).flip (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openRowAugmentation hT K) := by
  let K' := (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechCosimplicialComplex T).obj K
  have hz : ∀ p q : ℤ, (p < 0 ∨ q < 0) →
      IsZero (((((Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechDoubleComplex T).obj K).flip).X p).X q) := by
    rintro p q (hp | hq)
    · exact (HomologicalComplex.eval _ _ q).map_isZero
        (Stacks.Crystalline.isZero_cosimplicialDoubleComplex_X_of_neg K' hp)
    · exact Stacks.Crystalline.isZero_cosimplicialDoubleComplex_X_X_of_neg K' p hq
  refine ⟨fun n => ?_, fun p q hq => hz p q (Or.inr hq), fun p q hq => ?_, fun p => ?_⟩
  · refine (Set.finite_Icc 0 n).subset fun p hp => ?_
    by_contra h
    exact hp (hz p (n - p) (by simp only [Set.mem_Icc, not_and_or, not_le] at h; omega))
  · by_cases hp : p < 0
    · exact ShortComplex.exact_of_isZero_X₂ _ (hz p q (Or.inl hp))
    · obtain ⟨a, rfl⟩ : ∃ a : ℕ, p = a := ⟨p.toNat, by omega⟩
      refine HomologicalComplex.ExactAt.of_iso ?_ (Stacks.Crystalline.cosimplicialDoubleComplexColumnIso K' a).symm
      by_cases hq' : q < 0
      · exact HomologicalComplex.extend_exactAt _ _ _
          (fun i hi => by simp only [ComplexShape.embeddingUpNat_f] at hi; omega)
      · obtain ⟨m, rfl⟩ : ∃ m : ℕ, q = m := ⟨q.toNat, by omega⟩
        refine (HomologicalComplex.extend_exactAt_iff _ _ (ComplexShape.embeddingUpNat_f m)).2 ?_
        rw [HomologicalComplex.exactAt_iff_isZero_homology]
        exact Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.isZero_homology_sectionsComplex_of_injective hT (K.X a) m (by omega)
  · by_cases hp : p < 0
    · have h0 : IsZero (((Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openSectionsComplex W K).extend ComplexShape.embeddingUpNat).X p) :=
        HomologicalComplex.isZero_extend_X _ _ _
          (fun i hi => by simp only [ComplexShape.embeddingUpNat_f] at hi; omega)
      refine ⟨h0.eq_of_src _ _, Stacks.StacksDraft.TotalComplexQuasiIso.isIso_of_isZero _ h0 ?_⟩
      exact IsZero.of_mono (kernel.ι _) (hz p 0 (Or.inl hp))
    · obtain ⟨a, rfl⟩ : ∃ a : ℕ, p = a := ⟨p.toNat, by omega⟩
      exact Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openRowAugmentation_inducesIsoKernel_nat hT K a

/-- **The comparison `Γ(W, u_{X/S, *}K^•) ⟶ Tot(lim_e K^•(T(•)_e))`** for a complex `K^•` of
injective abelian sheaves: `comparisonMapP` for the flip of the Čech double complex, followed by
`HomologicalComplex₂.totalFlipIso`. -/
def _root_.Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechAugmentationOpen (hT : Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.IsOpenProCovering S W T)
    (K : CochainComplex (Sheaf (Stacks.Crystalline.GlobalCrystallineSituation.smallTopology S) AddCommGrpCat.{u + 1}) ℕ)
    [∀ a, Injective (K.X a)] :
    (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openSectionsComplex W K).extend ComplexShape.embeddingUpNat ⟶
      ((Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechDoubleComplex T).obj K).total (ComplexShape.up ℤ) :=
  Stacks.comparisonMapP _ _ (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openRowAugmentation hT K) (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openRowAugmentation_hypotheses hT K) ≫
    (((Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechDoubleComplex T).obj K).totalFlipIso (ComplexShape.up ℤ)).hom

/-- **The comparison is a quasi-isomorphism**, by [Stacks, Tag 0133]. -/
instance _root_.Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.quasiIso_cechAugmentationOpen (hT : Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.IsOpenProCovering S W T)
    (K : CochainComplex (Sheaf (Stacks.Crystalline.GlobalCrystallineSituation.smallTopology S) AddCommGrpCat.{u + 1}) ℕ)
    [∀ a, Injective (K.X a)] : QuasiIso (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechAugmentationOpen hT K) := by
  unfold Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechAugmentationOpen
  infer_instance

/-- The augmentation in degree `a`. -/
theorem _root_.Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openRowAugmentation_f (hT : Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.IsOpenProCovering S W T)
    (K : CochainComplex (Sheaf (Stacks.Crystalline.GlobalCrystallineSituation.smallTopology S) AddCommGrpCat.{u + 1}) ℕ) (a : ℕ) :
    (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openRowAugmentation hT K).f (a : ℤ) =
      (((Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openSectionsComplex W K).extendXIso ComplexShape.embeddingUpNat
          (ComplexShape.embeddingUpNat_f a)).hom ≫ Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openAugmentation hT (K.X a)) ≫
        (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechDoubleComplexXXIso T K 0 a).inv :=
  (Iso.eq_comp_inv _).2 (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openRowAugmentation_f_comp hT K a)

/-- The comparison in degree `a` is the augmentation followed by the inclusion of the summand in
bidegree `(0, a)`. -/
theorem _root_.Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechAugmentationOpen_f (hT : Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.IsOpenProCovering S W T)
    (K : CochainComplex (Sheaf (Stacks.Crystalline.GlobalCrystallineSituation.smallTopology S) AddCommGrpCat.{u + 1}) ℕ)
    [∀ a, Injective (K.X a)] (a : ℕ) :
    (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechAugmentationOpen hT K).f (a : ℤ) =
      (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openRowAugmentation hT K).f (a : ℤ) ≫
        ((Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechDoubleComplex T).obj K).ιTotal (ComplexShape.up ℤ) 0 a a (by simp) := by
  change (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openRowAugmentation hT K).f (a : ℤ) ≫
      ((Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechDoubleComplex T).obj K).flip.ιTotal (ComplexShape.up ℤ) a 0 a (by simp) ≫
        (((Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechDoubleComplex T).obj K).totalFlipIso (ComplexShape.up ℤ)).hom.f a = _
  rw [HomologicalComplex₂.ιTotal_totalFlipIso_f_hom]
  simp

/-- **The component formula of `cechAugmentationOpen`**: in degree `a` it is the augmentation
`Γ(W, u_* K^a) ⟶ lim_e K^a(T(0)_e)` — whose projection to the level `e` is
`zariskiDirectImageEval`, `openAugmentation_π` — read into the term of bidegree `(0, a)` of the
Čech double complex by `cechDoubleComplexXXIso` and included into the total complex. -/
theorem _root_.Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechAugmentationOpen_f_eq (hT : Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.IsOpenProCovering S W T)
    (K : CochainComplex (Sheaf (Stacks.Crystalline.GlobalCrystallineSituation.smallTopology S) AddCommGrpCat.{u + 1}) ℕ)
    [∀ a, Injective (K.X a)] (a : ℕ) :
    (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechAugmentationOpen hT K).f (a : ℤ) =
      ((((Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openSectionsComplex W K).extendXIso ComplexShape.embeddingUpNat
          (ComplexShape.embeddingUpNat_f a)).hom ≫ Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openAugmentation hT (K.X a)) ≫
        (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechDoubleComplexXXIso T K 0 a).inv) ≫
          ((Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechDoubleComplex T).obj K).ιTotal (ComplexShape.up ℤ) 0 a a (by simp) :=
  (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechAugmentationOpen_f hT K a).trans (congrArg (· ≫ _) (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openRowAugmentation_f hT K a))

/-- The map of complexes `Γ(W, u_{X/S, *}K^•) ⟶ Γ(W, u_{X/S, *}L^•)` induced by `K^• ⟶ L^•`. -/
abbrev _root_.Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openSectionsComplexMap (W : S.X.Opens)
    {K L : CochainComplex (Sheaf (Stacks.Crystalline.GlobalCrystallineSituation.smallTopology S) AddCommGrpCat.{u + 1}) ℕ} (φ : K ⟶ L) :
    Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openSectionsComplex W K ⟶ Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openSectionsComplex W L :=
  (((sheafSections (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.opensTopology S) AddCommGrpCat.{u + 1}).obj (op W)).mapHomologicalComplex
    _).map (((Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.zariskiDirectImage S).mapHomologicalComplex _).map φ)

/-- The augmentation of `ℕ`-indexed complexes is natural. -/
theorem _root_.Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openAugmentationNat_naturality (hT : Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.IsOpenProCovering S W T)
    {K L : CochainComplex (Sheaf (Stacks.Crystalline.GlobalCrystallineSituation.smallTopology S) AddCommGrpCat.{u + 1}) ℕ} (φ : K ⟶ L) :
    Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openAugmentationNat hT K ≫ Stacks.Crystalline.cosimplicialRowMap ((Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechCosimplicialComplex T).map φ) 0 =
      Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openSectionsComplexMap W φ ≫ Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openAugmentationNat hT L := by
  ext a : 1
  exact Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openAugmentation_naturality hT (φ.f a)

/-- **The comparison is natural** in the complex of injectives: for `φ : K^• ⟶ L^•` the square
formed with `Tot` of the Čech double complex of `φ` and the map `Γ(W, u_* φ)` commutes. -/
theorem _root_.Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechAugmentationOpen_naturality (hT : Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.IsOpenProCovering S W T)
    {K L : CochainComplex (Sheaf (Stacks.Crystalline.GlobalCrystallineSituation.smallTopology S) AddCommGrpCat.{u + 1}) ℕ}
    [∀ a, Injective (K.X a)] [∀ a, Injective (L.X a)] (φ : K ⟶ L) :
    Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechAugmentationOpen hT K ≫
        HomologicalComplex₂.total.map ((Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechDoubleComplex T).map φ) (ComplexShape.up ℤ) =
      HomologicalComplex.extendMap (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openSectionsComplexMap W φ) ComplexShape.embeddingUpNat ≫
        Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechAugmentationOpen hT L := by
  have hnat := Stacks.Crystalline.cosimplicialDoubleComplexRowIso_naturality ((Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechCosimplicialComplex T).map φ) 0
  have hnat' : (Stacks.Crystalline.cosimplicialDoubleComplexRowIso ((Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechCosimplicialComplex T).obj K) 0).inv ≫
      (Stacks.StacksDraft.TotalRowComparison.flipMap
        (Stacks.Crystalline.cosimplicialDoubleComplexFunctor.map ((Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechCosimplicialComplex T).map φ))).f
          ((0 : ℕ) : ℤ) =
      HomologicalComplex.extendMap (Stacks.Crystalline.cosimplicialRowMap ((Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechCosimplicialComplex T).map φ) 0)
          ComplexShape.embeddingUpNat ≫
        (Stacks.Crystalline.cosimplicialDoubleComplexRowIso ((Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechCosimplicialComplex T).obj L) 0).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have hcomm : Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openRowAugmentation hT K ≫
      Stacks.rowZeroMap (Stacks.StacksDraft.TotalComplexQuasiIso.flipHom ((Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechDoubleComplex T).map φ)) =
        HomologicalComplex.extendMap (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openSectionsComplexMap W φ) ComplexShape.embeddingUpNat ≫
          Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openRowAugmentation hT L := by
    change (HomologicalComplex.extendMap (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openAugmentationNat hT K) ComplexShape.embeddingUpNat ≫
        (Stacks.Crystalline.cosimplicialDoubleComplexRowIso ((Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechCosimplicialComplex T).obj K) 0).inv) ≫
      (Stacks.StacksDraft.TotalRowComparison.flipMap
        (Stacks.Crystalline.cosimplicialDoubleComplexFunctor.map ((Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechCosimplicialComplex T).map φ))).f
          ((0 : ℕ) : ℤ) =
      HomologicalComplex.extendMap (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openSectionsComplexMap W φ) ComplexShape.embeddingUpNat ≫
        (HomologicalComplex.extendMap (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openAugmentationNat hT L) ComplexShape.embeddingUpNat ≫
          (Stacks.Crystalline.cosimplicialDoubleComplexRowIso ((Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechCosimplicialComplex T).obj L) 0).inv)
    rw [Category.assoc, hnat', ← HomologicalComplex.extendMap_comp_assoc,
      ← HomologicalComplex.extendMap_comp_assoc, Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openAugmentationNat_naturality]
  have hP := Stacks.comparisonMapP_naturality _ _ _ (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openRowAugmentation_hypotheses hT K)
    (Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.openRowAugmentation_hypotheses hT L) _ _ hcomm
  rw [Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechAugmentationOpen, Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.cechAugmentationOpen, Category.assoc,
    ← Stacks.StacksDraft.TotalComplexQuasiIso.totalFlipIso_naturality, ← Category.assoc, hP,
    Category.assoc]

end Crystalline.GlobalCrystallineSituation.SmallSite
