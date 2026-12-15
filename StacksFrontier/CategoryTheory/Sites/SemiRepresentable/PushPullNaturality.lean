module

public import StacksFrontier.CategoryTheory.Sites.Glueing.SheafHomContravariant
public import StacksFrontier.CategoryTheory.Sites.SemiRepresentable.OverPushPull
public import StacksFrontier.CategoryTheory.Sites.SemiRepresentable.PushPull
public import StacksFrontier.CategoryTheory.Sites.SemiRepresentable.Sheaves
public import StacksFrontier.CategoryTheory.Sites.Simplicial.SimplicialSemiRepresentableSite

/-!
# Stacks 0D86 is natural in the semi-representable object

For a semi-representable object `K` of a site `(C, J)`, Stacks 0D86 identifies the product of
the push-pull functors of the components of `K` with the internal hom out of the sheafification
`F(K)^#`,

`∏ i, j_{K_i,*} j_{K_i}^{-1} ≅ SheafHom(F(K)^#, -)`,

naturally in the sheaf. This file proves that the identification is also natural in `K`: a
morphism `f : K ⟶ L` of semi-representable objects induces a restriction map on the left and
`SheafHom(F(f)^#, -)` on the right, and the square commutes.

The file also identifies the left-hand side above with a single push-pull. The componentwise
localization functor `j_K : C/K ⥤ C` is continuous and cocontinuous, so it has a morphism of
topoi whose push-pull `j_{K,*} j_K^{-1}` is a functor on sheaves on `(C, J)`; under the product
description of sheaves on `C/K` it is the product of the push-pulls of the components, hence by
Stacks 0D86 it is `SheafHom(F(K)^#, -)`.

## Main definitions

* `CategoryTheory.SemiRepresentable.pushPullContraMap`: restriction along `g : U ⟶ V` on
  push-pull, `j_{V,*} j_V^{-1} ⟶ j_{U,*} j_U^{-1}`, the conjugate of `h_g^# × -` under the two
  push-pull adjunctions of Stacks 0D7X.
* `CategoryTheory.SemiRepresentable.piPushPullMap`: the induced map on the product over the
  components, the left-hand vertical of the naturality square.
* `CategoryTheory.SemiRepresentable.piSheafHomMap` and `.coproductProdFunctorMap`: the
  corresponding maps on the product of internal homs and on the coproduct of the left adjoints.
* `CategoryTheory.SemiRepresentable.selfLocalizationSites`: the localization datum of a
  semi-representable object against itself, whose localization functor is `j_K`.
* `CategoryTheory.SemiRepresentable.componentPushforwardSliceIso`: the product of the
  componentwise pushforwards is pushforward along `j_K`, read through the product description of
  sheaves on `C/K`.
* `CategoryTheory.SemiRepresentable.pushPullProductIso`: push-pull along `j_K` is the product of
  the push-pulls of the components of `K`, the left-hand side of Stacks 0D86.
* `CategoryTheory.SemiRepresentable.pushPullSheafHomIso`: push-pull along `j_K` is
  `SheafHom(F(K)^#, -)`.

## Main results

* `CategoryTheory.SemiRepresentable.localizationPushforwardPullbackNatIsoSheafHom_naturality`:
  **the naturality square**, that the Stacks 0D86 isomorphism carries `piPushPullMap f` to
  `SheafHom(F(f)^#, -)`.
* `CategoryTheory.SemiRepresentable.pushPullContraMap_comp_sheafHomYonedaSheafify`: the
  single-object case, Stacks 0D7X natural in the object.
* `CategoryTheory.SemiRepresentable.pushPullContraMap_id`, `.pushPullContraMap_comp` and
  `.piPushPullMap_id`: functoriality, which is what identifies these maps as restriction rather
  than something degenerate.
* `CategoryTheory.SemiRepresentable.componentOverForget_isContinuous` and
  `.componentOverForget_isCocontinuous`: the componentwise localization functor `j_K` is
  continuous and cocontinuous for the componentwise localized topology, which is Stacks 0D85
  read through `selfLocalizationSites`.
* `CategoryTheory.SemiRepresentable.componentPushforwardSliceIso_inv_app_counit`: the counit
  property that characterises `componentPushforwardSliceIso`, i.e. uniqueness of adjoints in the
  form a diagram chase can use.
* `CategoryTheory.SemiRepresentable.pushPullProductIso_hom_app`: the component of
  `pushPullProductIso`, which is `rfl` because the isomorphism is built as a single composite of
  two whiskerings rather than as a chain through associators.

## Implementation notes

This is an input of the *source's* fork proof of the fullness clause of Stacks 0D8E: the fork
exhibiting `a_* a^{-1} G` as an equalizer has its two legs indexed by the two face maps
`K_1 ⟶ K_0`, and without naturality in the semi-representable object those face maps cannot be
carried across the Stacks 0D86 isomorphism. For a hypercovering of the final presheaf that
clause is proved from local fullness of `j_total` instead, in
`StacksFrontier/CategoryTheory/Sites/Simplicial/HypercoveringUnit.lean`; what the fork route is
still wanted for is the hypercovering-of-an-object setting of Stacks 0D8K, where that input is
not available and the gap is recorded in
`StacksFrontier/CategoryTheory/Sites/Simplicial/HypercoveringObjectDescent.lean`.

Every map here is a mate: `pushPullContraMap` is the conjugate of `h_g^# × -`, and the proof of
the naturality square is the corresponding `CategoryTheory.conjugateEquiv` calculus, reduced to
two computations — that the internal-hom transition is the mate of the coproduct transition
(`piSheafHomMap_eq_conjugateEquiv`), and that the coproduct transition corresponds to
`F(f)^# × -` (`coproductProdFunctorMap_comp_coproductProdFunctorIso`).

Proofs here must `show` the fully unfolded `∏ᶜ` or `∐` form before applying
`CategoryTheory.Limits.Pi.hom_ext` or `.Sigma.hom_ext`: `Pi.functor` and `Sigma.functor` are
semireducible, so `rw` and `simp` otherwise refuse to fire on a goal mixing
`(productPushPullFunctor J K).obj X` with `∏ᶜ (fun i ↦ …)`. This is the discipline
`StacksFrontier/CategoryTheory/Sites/SemiRepresentable/PushPull.lean` itself uses.

`pushPullProductIso` takes the topology of `C/K` as a parameter together with a proof that it is
the componentwise localized topology, rather than using that topology directly. The reason is
the intended consumer: the component site of a simplicial semi-representable object carries its
topology as the topology generated by a family of coverings, which is only *propositionally* the
componentwise localized one, so a statement about the latter would not apply to it without a
transport of the whole isomorphism. With the topology as a parameter the transport is the single
`subst` at the head of the proof.

Three `example`s record the definitional identifications the construction of
`pushPullProductIso` relies on: that restriction along `j_K` followed by the product description
of sheaves on `C/K` *is* the family of componentwise restrictions, that the functor of
`formalCoproductSliceSheavesEquivalence` *is* `restrictSheaf`, and that the composite of the
componentwise restrictions with the product of the componentwise pushforwards *is*
`productPushPullFunctor`. None of the three is provable by `simp`, and each is silently relied on,
so a change to any of the definitions involved should fail here rather than inside the proof.

## References

* [Stacks Project, Tag 0D86](https://stacks.math.columbia.edu/tag/0D86)
* [Stacks Project, Tag 0D85](https://stacks.math.columbia.edu/tag/0D85)
* [Stacks Project, Tag 0D7X](https://stacks.math.columbia.edu/tag/0D7X)
* [Stacks Project, Tag 0D8E](https://stacks.math.columbia.edu/tag/0D8E)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open _root_.Stacks.CategoryTheory.OverShriek

universe u₁ u₂ v₁ v₂ u

namespace Stacks.CategoryTheory

open CategoryTheory

/-- Conjugation and transport of both adjunctions along isomorphisms of their left adjoints. -/
theorem conjugateEquiv_ofNatIsoLeft {A : Type u₁} {B : Type u₂} [Category.{v₁} A]
    [Category.{v₂} B] {L₁ L₁' L₂ L₂' : A ⥤ B} {R₁ R₂ : B ⥤ A}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (e₁ : L₁ ≅ L₁') (e₂ : L₂ ≅ L₂') (α : L₂' ⟶ L₁') :
    conjugateEquiv (adj₁.ofNatIsoLeft e₁) (adj₂.ofNatIsoLeft e₂) α =
      conjugateEquiv adj₁ adj₂ (e₂.hom ≫ α ≫ e₁.inv) := by
  ext d
  simp only [conjugateEquiv_apply_app, Adjunction.ofNatIsoLeft_unit,
    Adjunction.ofNatIsoLeft_counit, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.map_comp, Category.assoc]

/-- A transformation of right adjoints whose adjunct is the obvious one is the conjugate. -/
theorem eq_conjugateEquiv {A : Type u₁} {B : Type u₂} [Category.{v₁} A] [Category.{v₂} B]
    {L₁ L₂ : A ⥤ B} {R₁ R₂ : B ⥤ A} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (α : L₂ ⟶ L₁) (t : R₁ ⟶ R₂)
    (h : ∀ d, L₂.map (t.app d) ≫ adj₂.counit.app d = α.app (R₁.obj d) ≫ adj₁.counit.app d) :
    t = conjugateEquiv adj₁ adj₂ α := by
  ext d
  refine (adj₂.homEquiv (R₁.obj d) d).symm.injective ?_
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, h d,
    conjugateEquiv_counit adj₁ adj₂ α d]

/-- Conjugating by `α` and comparing two right adjoints of each left adjoint commutes. -/
private theorem conjugateEquiv_comp_comm_of_id {A : Type u₁} {B : Type u₂} [Category.{v₁} A]
    [Category.{v₂} B] {L₁ L₂ : A ⥤ B} {R₁ R₂ R₃ R₄ : B ⥤ A} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (adj₃ : L₂ ⊣ R₃) (adj₄ : L₁ ⊣ R₄) (α : L₂ ⟶ L₁) :
    conjugateEquiv adj₁ adj₂ α ≫ conjugateEquiv adj₂ adj₃ (𝟙 _) =
      conjugateEquiv adj₁ adj₄ (𝟙 _) ≫ conjugateEquiv adj₄ adj₃ α := by
  rw [conjugateEquiv_comp, conjugateEquiv_comp, Category.id_comp, Category.comp_id]

end Stacks.CategoryTheory

namespace CategoryTheory.SemiRepresentable

open CategoryTheory _root_.Stacks.CategoryTheory CategoryTheory.Limits _root_.Stacks.CategoryTheory.OverShriek
open Stacks.CategoryTheory

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)

/-! ### Naming the data of Stacks 0D86 -/

/-- The sheafified representable of a component. -/
abbrev _root_.Stacks.CategoryTheory.SemiRepresentable.componentSheafifiedYoneda (K : FormalCoproduct.{u} C) (i : K.I) : Sheaf J (Type u) :=
  (presheafToSheaf J (Type u)).obj ((yoneda (C := C)).obj (K.obj i))

/-- `F(K)^#`. -/
abbrev _root_.Stacks.CategoryTheory.SemiRepresentable.formalCoproductSheafifiedYoneda (K : FormalCoproduct.{u} C) : Sheaf J (Type u) :=
  (presheafToSheaf J (Type u)).obj ((FormalCoproduct.yoneda (C := C)).obj K)

/-- `L_K = ∐ i, (F(K_i)^# × -)`. -/
abbrev _root_.Stacks.CategoryTheory.SemiRepresentable.coproductProdFunctor (K : FormalCoproduct.{u} C) : Sheaf J (Type u) ⥤ Sheaf J (Type u) :=
  Functor.pi' (fun i ↦ prod.functor.obj (SemiRepresentable.componentSheafifiedYoneda J K i)) ⋙ Sigma.functor K.I

/-- `R_K = ∏ i, SheafHom(F(K_i)^#, -)`. -/
abbrev _root_.Stacks.CategoryTheory.SemiRepresentable.productSheafHomFunctor (K : FormalCoproduct.{u} C) : Sheaf J (Type u) ⥤ Sheaf J (Type u) :=
  Functor.pi' (fun i ↦ SheafHomAdj.sheafHomFunctor (SemiRepresentable.componentSheafifiedYoneda J K i)) ⋙
    Pi.functor K.I

/-- `PP_K = ∏ i, j_{i,*} j_i^{-1}`, the left-hand side of Stacks 0D86. -/
abbrev _root_.Stacks.CategoryTheory.SemiRepresentable.productPushPullFunctor (K : FormalCoproduct.{u} C) : Sheaf J (Type u) ⥤ Sheaf J (Type u) :=
  Functor.pi' (fun i : K.I ↦
      localizationPullback (K.obj i) J ⋙ localizationPushforward (K.obj i) J) ⋙
    Pi.functor K.I

/-- The push-pull adjunction at a single object, Stacks 0D7X's left adjoint. -/
abbrev _root_.Stacks.CategoryTheory.SemiRepresentable.prodPushPullAdjunctionObj (U : C) :
    prod.functor.obj ((presheafToSheaf J (Type u)).obj (yoneda.obj U)) ⊣
      localizationPullback U J ⋙ localizationPushforward U J :=
  prodOverPullbackOverPushforwardAdjunction U J

/-- The internal-hom adjunction at a single object. -/
abbrev _root_.Stacks.CategoryTheory.SemiRepresentable.prodSheafHomAdjunctionObj (U : C) :
    prod.functor.obj ((presheafToSheaf J (Type u)).obj (yoneda.obj U)) ⊣
      SheafHomAdj.sheafHomFunctor ((presheafToSheaf J (Type u)).obj (yoneda.obj U)) :=
  SheafHomAdj.prodSheafHomAdjunction _

/-- The coproduct/product adjunction of Stacks 0D86. -/
abbrev _root_.Stacks.CategoryTheory.SemiRepresentable.coproductProductAdjunction (K : FormalCoproduct.{u} C) :
    SemiRepresentable.coproductProdFunctor J K ⊣ SemiRepresentable.productSheafHomFunctor J K :=
  SemiRepresentable.localizationProductSheafHomAdjunction J K (fun i ↦ SemiRepresentable.componentSheafifiedYoneda J K i)

/-- The comparison of the two left adjoints used in Stacks 0D86. -/
abbrev _root_.Stacks.CategoryTheory.SemiRepresentable.coproductProdFunctorIso (K : FormalCoproduct.{u} C) :
    SemiRepresentable.coproductProdFunctor J K ≅ prod.functor.obj (SemiRepresentable.formalCoproductSheafifiedYoneda J K) :=
  SemiRepresentable.coproductOfProductsNatIso J (fun i ↦ SemiRepresentable.componentSheafifiedYoneda J K i) ≪≫ NatIso.ofComponents
    (fun X ↦ (show (prod.functor.obj (∐ (fun i ↦ SemiRepresentable.componentSheafifiedYoneda J K i))).obj X ≅
        (prod.functor.obj (SemiRepresentable.formalCoproductSheafifiedYoneda J K)).obj X from
      Limits.prod.mapIso (SemiRepresentable.sheafifiedFormalCoproductIso J K).symm (Iso.refl X))) (by
      intro X Y f
      exact Limits.prod.map_swap f (SemiRepresentable.sheafifiedFormalCoproductIso J K).symm.hom)

/-- The internal-hom adjunction out of `F(K)^#`. -/
abbrev _root_.Stacks.CategoryTheory.SemiRepresentable.prodSheafHomAdjunctionTotal (K : FormalCoproduct.{u} C) :
    prod.functor.obj (SemiRepresentable.formalCoproductSheafifiedYoneda J K) ⊣
      SheafHomAdj.sheafHomFunctor (SemiRepresentable.formalCoproductSheafifiedYoneda J K) :=
  SheafHomAdj.prodSheafHomAdjunction (SemiRepresentable.formalCoproductSheafifiedYoneda J K)

/-- The internal-hom adjunction out of `F(K)^#`, with its left adjoint spelled as a coproduct. -/
abbrev _root_.Stacks.CategoryTheory.SemiRepresentable.coproductSheafHomAdjunction (K : FormalCoproduct.{u} C) :
    SemiRepresentable.coproductProdFunctor J K ⊣ SheafHomAdj.sheafHomFunctor (SemiRepresentable.formalCoproductSheafifiedYoneda J K) :=
  (SemiRepresentable.prodSheafHomAdjunctionTotal J K).ofNatIsoLeft (SemiRepresentable.coproductProdFunctorIso J K).symm

/-- The product of the Stacks 0D7X isomorphisms. -/
abbrev _root_.Stacks.CategoryTheory.SemiRepresentable.productPushPullIsoSheafHom (K : FormalCoproduct.{u} C) :
    SemiRepresentable.productPushPullFunctor J K ≅ SemiRepresentable.productSheafHomFunctor J K :=
  Functor.isoWhiskerRight
    (NatIso.pi' (fun i ↦ (OverShriek.sheafHomYonedaSheafifyNatIso (K.obj i) J).symm))
    (Pi.functor K.I)

/-- The isomorphism `localizationPushforwardPullbackNatIsoSheafHom J K` is the composite of the
product of the componentwise isomorphisms `productPushPullIsoSheafHom J K` with the comparison of
the right adjoints of `coproductProductAdjunction J K` and `coproductSheafHomAdjunction J K`. -/
theorem _root_.Stacks.CategoryTheory.SemiRepresentable.localizationPushforwardPullbackNatIsoSheafHom_eq (K : FormalCoproduct.{u} C) :
    SemiRepresentable.localizationPushforwardPullbackNatIsoSheafHom J K =
      SemiRepresentable.productPushPullIsoSheafHom J K ≪≫
        Adjunction.rightAdjointUniq (SemiRepresentable.coproductProductAdjunction J K)
          (SemiRepresentable.coproductSheafHomAdjunction J K) :=
  rfl

/-! ### Stacks 0D7X is natural in the object -/

/-- The sheafified representable morphism attached to `g : U ⟶ V`. -/
abbrev _root_.Stacks.CategoryTheory.SemiRepresentable.sheafifiedYonedaMap {U V : C} (g : U ⟶ V) :
    (presheafToSheaf J (Type u)).obj (yoneda.obj U) ⟶
      (presheafToSheaf J (Type u)).obj (yoneda.obj V) :=
  (presheafToSheaf J (Type u)).map ((yoneda (C := C)).map g)

/-- **Restriction along `g : U ⟶ V`, on push-pull.** The conjugate, under the two push-pull
adjunctions of Stacks 0D7X, of `h_g^# × - : h_U^# × - ⟶ h_V^# × -`. -/
def _root_.Stacks.CategoryTheory.SemiRepresentable.pushPullContraMap {U V : C} (g : U ⟶ V) :
    localizationPullback V J ⋙ localizationPushforward V J ⟶
      localizationPullback U J ⋙ localizationPushforward U J :=
  conjugateEquiv (SemiRepresentable.prodPushPullAdjunctionObj J V) (SemiRepresentable.prodPushPullAdjunctionObj J U)
    (prod.functor.map (SemiRepresentable.sheafifiedYonedaMap J g))

/-- **Stacks 0D7X, naturally in the object.** -/
theorem _root_.Stacks.CategoryTheory.SemiRepresentable.pushPullContraMap_comp_sheafHomYonedaSheafify {U V : C} (g : U ⟶ V) :
    SemiRepresentable.pushPullContraMap J g ≫ (sheafHomYonedaSheafifyNatIso U J).inv =
      (sheafHomYonedaSheafifyNatIso V J).inv ≫
        SheafHomAdj.sheafHomContraMap (SemiRepresentable.sheafifiedYonedaMap J g) := by
  exact conjugateEquiv_comp_comm_of_id (SemiRepresentable.prodPushPullAdjunctionObj J V)
    (SemiRepresentable.prodPushPullAdjunctionObj J U) (SemiRepresentable.prodSheafHomAdjunctionObj J U)
    (SemiRepresentable.prodSheafHomAdjunctionObj J V) (prod.functor.map (SemiRepresentable.sheafifiedYonedaMap J g))

/-- Restriction along an identity is the identity. -/
theorem _root_.Stacks.CategoryTheory.SemiRepresentable.pushPullContraMap_id (U : C) :
    SemiRepresentable.pushPullContraMap J (𝟙 U) =
      𝟙 (localizationPullback U J ⋙ localizationPushforward U J) := by
  rw [SemiRepresentable.pushPullContraMap, show SemiRepresentable.sheafifiedYonedaMap J (𝟙 U) =
      𝟙 ((presheafToSheaf J (Type u)).obj (yoneda.obj U)) by
    rw [SemiRepresentable.sheafifiedYonedaMap, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id],
    CategoryTheory.Functor.map_id, conjugateEquiv_id]

/-- Restriction along a composite is the composite of the restrictions, in the other order. -/
theorem _root_.Stacks.CategoryTheory.SemiRepresentable.pushPullContraMap_comp {U V W : C} (g : U ⟶ V) (h : V ⟶ W) :
    SemiRepresentable.pushPullContraMap J (g ≫ h) =
      SemiRepresentable.pushPullContraMap J h ≫ SemiRepresentable.pushPullContraMap J g := by
  rw [SemiRepresentable.pushPullContraMap, SemiRepresentable.pushPullContraMap, SemiRepresentable.pushPullContraMap,
    show SemiRepresentable.sheafifiedYonedaMap J (g ≫ h) = SemiRepresentable.sheafifiedYonedaMap J g ≫ SemiRepresentable.sheafifiedYonedaMap J h by
      rw [SemiRepresentable.sheafifiedYonedaMap, SemiRepresentable.sheafifiedYonedaMap, SemiRepresentable.sheafifiedYonedaMap,
        CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp],
    CategoryTheory.Functor.map_comp,
    conjugateEquiv_comp (SemiRepresentable.prodPushPullAdjunctionObj J W) (SemiRepresentable.prodPushPullAdjunctionObj J V)
      (SemiRepresentable.prodPushPullAdjunctionObj J U)]

/-! ### The three transitions attached to a morphism of semi-representable objects -/

variable {K L : FormalCoproduct.{u} C}

/-- The component of `f` as a map of sheafified representables. -/
abbrev _root_.Stacks.CategoryTheory.SemiRepresentable.phiSheafify (f : K ⟶ L) (i : K.I) :
    SemiRepresentable.componentSheafifiedYoneda J K i ⟶ SemiRepresentable.componentSheafifiedYoneda J L (f.f i) :=
  SemiRepresentable.sheafifiedYonedaMap J (f.φ i)

/-- `F(f)^# : F(K)^# ⟶ F(L)^#`. -/
abbrev _root_.Stacks.CategoryTheory.SemiRepresentable.totSheafify (f : K ⟶ L) :
    SemiRepresentable.formalCoproductSheafifiedYoneda J K ⟶ SemiRepresentable.formalCoproductSheafifiedYoneda J L :=
  (presheafToSheaf J (Type u)).map ((FormalCoproduct.yoneda (C := C)).map f)

/-- **The transition on push-pull induced by a morphism of semi-representable objects.**
Project to the component `f.f i`, then restrict along `f.φ i`. -/
def _root_.Stacks.CategoryTheory.SemiRepresentable.piPushPullMap (f : K ⟶ L) : SemiRepresentable.productPushPullFunctor J L ⟶ SemiRepresentable.productPushPullFunctor J K where
  app X := Pi.lift (fun i : K.I ↦
    Pi.π (fun j : L.I ↦ (localizationPullback (L.obj j) J ⋙
      localizationPushforward (L.obj j) J).obj X) (f.f i) ≫
      (SemiRepresentable.pushPullContraMap J (f.φ i)).app X)
  naturality X Y h := by
    change Limits.Pi.map (fun j : L.I ↦ (localizationPullback (L.obj j) J ⋙
          localizationPushforward (L.obj j) J).map h) ≫
        Pi.lift (fun i : K.I ↦
          Pi.π (fun j : L.I ↦ (localizationPullback (L.obj j) J ⋙
            localizationPushforward (L.obj j) J).obj Y) (f.f i) ≫
            (SemiRepresentable.pushPullContraMap J (f.φ i)).app Y) =
      Pi.lift (fun i : K.I ↦
          Pi.π (fun j : L.I ↦ (localizationPullback (L.obj j) J ⋙
            localizationPushforward (L.obj j) J).obj X) (f.f i) ≫
            (SemiRepresentable.pushPullContraMap J (f.φ i)).app X) ≫
        Limits.Pi.map (fun j : K.I ↦ (localizationPullback (K.obj j) J ⋙
          localizationPushforward (K.obj j) J).map h)
    apply Limits.Pi.hom_ext
    intro i
    simp only [Category.assoc, Limits.Pi.lift_comp_π, Limits.Pi.map_π, Limits.Pi.lift_comp_π_assoc,
      Limits.Pi.map_π_assoc]
    rw [(SemiRepresentable.pushPullContraMap J (f.φ i)).naturality h]

/-- The `i`-th component of the push-pull transition. -/
@[reassoc]
theorem _root_.Stacks.CategoryTheory.SemiRepresentable.piPushPullMap_app_π (f : K ⟶ L) (X : Sheaf J (Type u)) (i : K.I) :
    (SemiRepresentable.piPushPullMap J f).app X ≫
        Pi.π (fun j : K.I ↦ (localizationPullback (K.obj j) J ⋙
          localizationPushforward (K.obj j) J).obj X) i =
      Pi.π (fun j : L.I ↦ (localizationPullback (L.obj j) J ⋙
        localizationPushforward (L.obj j) J).obj X) (f.f i) ≫
        (SemiRepresentable.pushPullContraMap J (f.φ i)).app X :=
  Limits.Pi.lift_comp_π _ _

/-- **The transition on internal homs induced by a morphism of semi-representable objects.** -/
def _root_.Stacks.CategoryTheory.SemiRepresentable.piSheafHomMap (f : K ⟶ L) : SemiRepresentable.productSheafHomFunctor J L ⟶ SemiRepresentable.productSheafHomFunctor J K where
  app X := Pi.lift (fun i : K.I ↦
    Pi.π (fun j : L.I ↦
      (SheafHomAdj.sheafHomFunctor (SemiRepresentable.componentSheafifiedYoneda J L j)).obj X) (f.f i) ≫
      (SheafHomAdj.sheafHomContraMap (SemiRepresentable.phiSheafify J f i)).app X)
  naturality X Y h := by
    change Limits.Pi.map (fun j : L.I ↦
          (SheafHomAdj.sheafHomFunctor (SemiRepresentable.componentSheafifiedYoneda J L j)).map h) ≫
        Pi.lift (fun i : K.I ↦
          Pi.π (fun j : L.I ↦
            (SheafHomAdj.sheafHomFunctor (SemiRepresentable.componentSheafifiedYoneda J L j)).obj Y) (f.f i) ≫
            (SheafHomAdj.sheafHomContraMap (SemiRepresentable.phiSheafify J f i)).app Y) =
      Pi.lift (fun i : K.I ↦
          Pi.π (fun j : L.I ↦
            (SheafHomAdj.sheafHomFunctor (SemiRepresentable.componentSheafifiedYoneda J L j)).obj X) (f.f i) ≫
            (SheafHomAdj.sheafHomContraMap (SemiRepresentable.phiSheafify J f i)).app X) ≫
        Limits.Pi.map (fun j : K.I ↦
          (SheafHomAdj.sheafHomFunctor (SemiRepresentable.componentSheafifiedYoneda J K j)).map h)
    apply Limits.Pi.hom_ext
    intro i
    simp only [Category.assoc, Limits.Pi.lift_comp_π, Limits.Pi.map_π, Limits.Pi.lift_comp_π_assoc,
      Limits.Pi.map_π_assoc]
    rw [(SheafHomAdj.sheafHomContraMap (SemiRepresentable.phiSheafify J f i)).naturality h]

/-- The `i`-th component of the internal-hom transition. -/
@[reassoc]
theorem _root_.Stacks.CategoryTheory.SemiRepresentable.piSheafHomMap_app_π (f : K ⟶ L) (X : Sheaf J (Type u)) (i : K.I) :
    (SemiRepresentable.piSheafHomMap J f).app X ≫
        Pi.π (fun j : K.I ↦
          (SheafHomAdj.sheafHomFunctor (SemiRepresentable.componentSheafifiedYoneda J K j)).obj X) i =
      Pi.π (fun j : L.I ↦
        (SheafHomAdj.sheafHomFunctor (SemiRepresentable.componentSheafifiedYoneda J L j)).obj X) (f.f i) ≫
        (SheafHomAdj.sheafHomContraMap (SemiRepresentable.phiSheafify J f i)).app X :=
  Limits.Pi.lift_comp_π _ _

/-- The transition on the coproduct left adjoints. -/
def _root_.Stacks.CategoryTheory.SemiRepresentable.coproductProdFunctorMap (f : K ⟶ L) : SemiRepresentable.coproductProdFunctor J K ⟶ SemiRepresentable.coproductProdFunctor J L where
  app X := Limits.Sigma.desc (fun i : K.I ↦
    (prod.functor.map (SemiRepresentable.phiSheafify J f i)).app X ≫
      Limits.Sigma.ι (fun j : L.I ↦
        (prod.functor.obj (SemiRepresentable.componentSheafifiedYoneda J L j)).obj X) (f.f i))
  naturality X Y h := by
    change Limits.Sigma.map (fun j : K.I ↦
          (prod.functor.obj (SemiRepresentable.componentSheafifiedYoneda J K j)).map h) ≫
        Limits.Sigma.desc (fun i : K.I ↦
          (prod.functor.map (SemiRepresentable.phiSheafify J f i)).app Y ≫
            Limits.Sigma.ι (fun j : L.I ↦
              (prod.functor.obj (SemiRepresentable.componentSheafifiedYoneda J L j)).obj Y) (f.f i)) =
      Limits.Sigma.desc (fun i : K.I ↦
          (prod.functor.map (SemiRepresentable.phiSheafify J f i)).app X ≫
            Limits.Sigma.ι (fun j : L.I ↦
              (prod.functor.obj (SemiRepresentable.componentSheafifiedYoneda J L j)).obj X) (f.f i)) ≫
        Limits.Sigma.map (fun j : L.I ↦ (prod.functor.obj (SemiRepresentable.componentSheafifiedYoneda J L j)).map h)
    apply Limits.Sigma.hom_ext
    intro i
    simp only [Category.assoc, Limits.Sigma.ι_comp_desc, Limits.Sigma.ι_map,
      Limits.Sigma.ι_comp_desc_assoc, Limits.Sigma.ι_map_assoc]
    rw [NatTrans.naturality_assoc]

/-- The `i`-th component of the coproduct transition. -/
@[reassoc]
theorem _root_.Stacks.CategoryTheory.SemiRepresentable.coproductProdFunctorMap_ι_app (f : K ⟶ L) (X : Sheaf J (Type u)) (i : K.I) :
    Limits.Sigma.ι (fun j : K.I ↦ (prod.functor.obj (SemiRepresentable.componentSheafifiedYoneda J K j)).obj X) i ≫
        (SemiRepresentable.coproductProdFunctorMap J f).app X =
      (prod.functor.map (SemiRepresentable.phiSheafify J f i)).app X ≫
        Limits.Sigma.ι (fun j : L.I ↦
          (prod.functor.obj (SemiRepresentable.componentSheafifiedYoneda J L j)).obj X) (f.f i) :=
  Limits.Sigma.ι_comp_desc _ _

/-! ### The three squares -/

/-- The `i`-th component of the product of the Stacks 0D7X isomorphisms. -/
theorem _root_.Stacks.CategoryTheory.SemiRepresentable.productPushPullIsoSheafHom_hom_app_π
    (K : FormalCoproduct.{u} C) (X : Sheaf J (Type u)) (i : K.I) :
    (SemiRepresentable.productPushPullIsoSheafHom J K).hom.app X ≫
        Pi.π (fun j : K.I ↦
          (SheafHomAdj.sheafHomFunctor (SemiRepresentable.componentSheafifiedYoneda J K j)).obj X) i =
      Pi.π (fun j : K.I ↦ (localizationPullback (K.obj j) J ⋙
        localizationPushforward (K.obj j) J).obj X) i ≫
        (OverShriek.sheafHomYonedaSheafifyNatIso (K.obj i) J).inv.app X :=
  Limits.Pi.map_π _ i

/-- **The `productPushPullIsoSheafHom` square.** The push-pull transition and the internal-hom
transition agree under the product of the Stacks 0D7X isomorphisms. -/
theorem _root_.Stacks.CategoryTheory.SemiRepresentable.piPushPullMap_comp_productPushPullIsoSheafHom (f : K ⟶ L) :
    SemiRepresentable.piPushPullMap J f ≫ (SemiRepresentable.productPushPullIsoSheafHom J K).hom =
      (SemiRepresentable.productPushPullIsoSheafHom J L).hom ≫ SemiRepresentable.piSheafHomMap J f := by
  apply NatTrans.ext
  funext X
  change Pi.lift (fun i : K.I ↦
        Pi.π (fun j : L.I ↦ (localizationPullback (L.obj j) J ⋙
          localizationPushforward (L.obj j) J).obj X) (f.f i) ≫
          (SemiRepresentable.pushPullContraMap J (f.φ i)).app X) ≫
      Limits.Pi.map (fun j : K.I ↦
        (OverShriek.sheafHomYonedaSheafifyNatIso (K.obj j) J).inv.app X) =
    Limits.Pi.map (fun j : L.I ↦
        (OverShriek.sheafHomYonedaSheafifyNatIso (L.obj j) J).inv.app X) ≫
      Pi.lift (fun i : K.I ↦
        Pi.π (fun j : L.I ↦
          (SheafHomAdj.sheafHomFunctor (SemiRepresentable.componentSheafifiedYoneda J L j)).obj X) (f.f i) ≫
          (SheafHomAdj.sheafHomContraMap (SemiRepresentable.phiSheafify J f i)).app X)
  apply Limits.Pi.hom_ext
  intro i
  have key : (SemiRepresentable.pushPullContraMap J (f.φ i)).app X ≫
        (OverShriek.sheafHomYonedaSheafifyNatIso (K.obj i) J).inv.app X =
      (OverShriek.sheafHomYonedaSheafifyNatIso (L.obj (f.f i)) J).inv.app X ≫
        (SheafHomAdj.sheafHomContraMap (SemiRepresentable.phiSheafify J f i)).app X :=
    congrFun (congrArg NatTrans.app
      (SemiRepresentable.pushPullContraMap_comp_sheafHomYonedaSheafify J (f.φ i))) X
  simp only [Category.assoc, Limits.Pi.lift_comp_π, Limits.Pi.map_π, Limits.Pi.lift_comp_π_assoc,
    Limits.Pi.map_π_assoc]
  rw [key]

/-- The counit of the coproduct/product adjunction of Stacks 0D86, written out. -/
theorem _root_.Stacks.CategoryTheory.SemiRepresentable.coproductProductAdjunction_counit_eq (K : FormalCoproduct.{u} C) (X : Sheaf J (Type u)) :
    (SemiRepresentable.coproductProductAdjunction J K).counit.app X =
      Limits.Sigma.desc (fun j : K.I ↦
        (prod.functor.obj (SemiRepresentable.componentSheafifiedYoneda J K j)).map
            (Pi.π (fun l : K.I ↦
              (SheafHomAdj.sheafHomFunctor (SemiRepresentable.componentSheafifiedYoneda J K l)).obj X) j) ≫
          (SheafHomAdj.prodSheafHomAdjunction (SemiRepresentable.componentSheafifiedYoneda J K j)).counit.app X) := by
  have h : (SemiRepresentable.coproductProductAdjunction J K).counit.app X =
      Limits.Sigma.desc (fun j : K.I ↦
        (prod.functor.obj (SemiRepresentable.componentSheafifiedYoneda J K j)).map
            (𝟙 (∏ᶜ fun l : K.I ↦
                (SheafHomAdj.sheafHomFunctor (SemiRepresentable.componentSheafifiedYoneda J K l)).obj X) ≫
              Pi.π (fun l : K.I ↦
                (SheafHomAdj.sheafHomFunctor (SemiRepresentable.componentSheafifiedYoneda J K l)).obj X) j) ≫
          (SheafHomAdj.prodSheafHomAdjunction (SemiRepresentable.componentSheafifiedYoneda J K j)).counit.app X) :=
    rfl
  rw [h]
  simp only [Category.id_comp]
  rfl

/-- The counit form of the contravariant action of the internal hom. -/
theorem _root_.Stacks.CategoryTheory.SemiRepresentable.sheafHomContraMap_counit {G G' : Sheaf J (Type u)} (g : G ⟶ G')
    (X : Sheaf J (Type u)) :
    (prod.functor.obj G).map ((SheafHomAdj.sheafHomContraMap g).app X) ≫
        (SheafHomAdj.prodSheafHomAdjunction G).counit.app X =
      (prod.functor.map g).app ((SheafHomAdj.sheafHomFunctor G').obj X) ≫
        (SheafHomAdj.prodSheafHomAdjunction G').counit.app X :=
  conjugateEquiv_counit (SheafHomAdj.prodSheafHomAdjunction G')
    (SheafHomAdj.prodSheafHomAdjunction G) (prod.functor.map g) X

/-- **The internal-hom transition is the conjugate of the coproduct transition.** -/
theorem _root_.Stacks.CategoryTheory.SemiRepresentable.piSheafHomMap_eq_conjugateEquiv (f : K ⟶ L) :
    SemiRepresentable.piSheafHomMap J f = conjugateEquiv (SemiRepresentable.coproductProductAdjunction J L)
      (SemiRepresentable.coproductProductAdjunction J K) (SemiRepresentable.coproductProdFunctorMap J f) := by
  refine eq_conjugateEquiv _ _ _ _ (fun X ↦ ?_)
  change Limits.Sigma.map (fun j : K.I ↦ (prod.functor.obj (SemiRepresentable.componentSheafifiedYoneda J K j)).map
        (Pi.lift (fun i : K.I ↦
          Pi.π (fun l : L.I ↦
            (SheafHomAdj.sheafHomFunctor (SemiRepresentable.componentSheafifiedYoneda J L l)).obj X) (f.f i) ≫
            (SheafHomAdj.sheafHomContraMap (SemiRepresentable.phiSheafify J f i)).app X))) ≫
      Limits.Sigma.desc (fun j : K.I ↦
        (prod.functor.obj (SemiRepresentable.componentSheafifiedYoneda J K j)).map
            (𝟙 (∏ᶜ fun l : K.I ↦
                (SheafHomAdj.sheafHomFunctor (SemiRepresentable.componentSheafifiedYoneda J K l)).obj X) ≫
              Pi.π (fun l : K.I ↦
                (SheafHomAdj.sheafHomFunctor (SemiRepresentable.componentSheafifiedYoneda J K l)).obj X) j) ≫
          (SheafHomAdj.prodSheafHomAdjunction (SemiRepresentable.componentSheafifiedYoneda J K j)).counit.app X) =
    Limits.Sigma.desc (fun i : K.I ↦
        (prod.functor.map (SemiRepresentable.phiSheafify J f i)).app
            (∏ᶜ fun l : L.I ↦
              (SheafHomAdj.sheafHomFunctor (SemiRepresentable.componentSheafifiedYoneda J L l)).obj X) ≫
          Limits.Sigma.ι
            (fun j : L.I ↦ (prod.functor.obj (SemiRepresentable.componentSheafifiedYoneda J L j)).obj
              (∏ᶜ fun l : L.I ↦
                (SheafHomAdj.sheafHomFunctor (SemiRepresentable.componentSheafifiedYoneda J L l)).obj X)) (f.f i)) ≫
      Limits.Sigma.desc (fun j : L.I ↦
        (prod.functor.obj (SemiRepresentable.componentSheafifiedYoneda J L j)).map
            (𝟙 (∏ᶜ fun l : L.I ↦
                (SheafHomAdj.sheafHomFunctor (SemiRepresentable.componentSheafifiedYoneda J L l)).obj X) ≫
              Pi.π (fun l : L.I ↦
                (SheafHomAdj.sheafHomFunctor (SemiRepresentable.componentSheafifiedYoneda J L l)).obj X) j) ≫
          (SheafHomAdj.prodSheafHomAdjunction (SemiRepresentable.componentSheafifiedYoneda J L j)).counit.app X)
  apply Limits.Sigma.hom_ext
  intro i
  simp only [Category.id_comp, Category.assoc, Limits.Sigma.ι_map_assoc,
    Limits.Sigma.ι_comp_desc_assoc, Limits.Sigma.ι_comp_desc]
  rw [← Functor.map_comp_assoc, Limits.Pi.lift_comp_π, Functor.map_comp, Category.assoc,
    SemiRepresentable.sheafHomContraMap_counit, NatTrans.naturality_assoc]

/-! ### Compatibility of the coproduct transition with the comparison of left adjoints -/

/-- The sheafified coproduct injections are compatible with `F(f)^#`. -/
theorem _root_.Stacks.CategoryTheory.SemiRepresentable.sheafifiedFormalCoproductIso_inv_map (f : K ⟶ L) (i : K.I) :
    SemiRepresentable.phiSheafify J f i ≫ Limits.Sigma.ι (fun j : L.I ↦ SemiRepresentable.componentSheafifiedYoneda J L j) (f.f i) ≫
        (SemiRepresentable.sheafifiedFormalCoproductIso J L).inv =
      Limits.Sigma.ι (fun j : K.I ↦ SemiRepresentable.componentSheafifiedYoneda J K j) i ≫
        (SemiRepresentable.sheafifiedFormalCoproductIso J K).inv ≫ SemiRepresentable.totSheafify J f := by
  have hinv : ∀ (M : FormalCoproduct.{u} C) (j : M.I) {Z : Sheaf J (Type u)}
      (g : SemiRepresentable.formalCoproductSheafifiedYoneda J M ⟶ Z),
      Limits.Sigma.ι (fun l : M.I ↦ SemiRepresentable.componentSheafifiedYoneda J M l) j ≫
          (SemiRepresentable.sheafifiedFormalCoproductIso J M).inv ≫ g =
        (presheafToSheaf J (Type u)).map
            (Limits.Sigma.ι (fun l : M.I ↦ (yoneda (C := C)).obj (M.obj l)) j) ≫ g := by
    intro M j Z g
    rw [← Category.assoc]
    exact congrArg (· ≫ g) (ι_comp_sigmaComparison (presheafToSheaf J (Type u))
      (fun l : M.I ↦ (yoneda (C := C)).obj (M.obj l)) j)
  rw [hinv K i (SemiRepresentable.totSheafify J f)]
  refine Eq.trans (congrArg (SemiRepresentable.phiSheafify J f i ≫ ·)
    (ι_comp_sigmaComparison (presheafToSheaf J (Type u))
      (fun l : L.I ↦ (yoneda (C := C)).obj (L.obj l)) (f.f i))) ?_
  change (presheafToSheaf J (Type u)).map ((yoneda (C := C)).map (f.φ i)) ≫
      (presheafToSheaf J (Type u)).map
        (Limits.Sigma.ι (fun l : L.I ↦ (yoneda (C := C)).obj (L.obj l)) (f.f i)) =
    (presheafToSheaf J (Type u)).map
        (Limits.Sigma.ι (fun l : K.I ↦ (yoneda (C := C)).obj (K.obj l)) i) ≫
      (presheafToSheaf J (Type u)).map ((FormalCoproduct.yoneda (C := C)).map f)
  have hyon : Limits.Sigma.ι (fun l : K.I ↦ (yoneda (C := C)).obj (K.obj l)) i ≫
        (FormalCoproduct.yoneda (C := C)).map f =
      (yoneda (C := C)).map (f.φ i) ≫
        Limits.Sigma.ι (fun l : L.I ↦ (yoneda (C := C)).obj (L.obj l)) (f.f i) :=
    Limits.Sigma.ι_comp_desc _ i
  rw [← Functor.map_comp]
  exact (congrArg (presheafToSheaf J (Type u)).map hyon.symm).trans
    ((presheafToSheaf J (Type u)).map_comp _ _)

/-- **The coproduct transition corresponds to `F(f)^# × -`.** -/
theorem _root_.Stacks.CategoryTheory.SemiRepresentable.coproductProdFunctorMap_comp_coproductProdFunctorIso (f : K ⟶ L) :
    (SemiRepresentable.coproductProdFunctorIso J K).inv ≫ SemiRepresentable.coproductProdFunctorMap J f ≫
      (SemiRepresentable.coproductProdFunctorIso J L).hom =
      prod.functor.map (SemiRepresentable.totSheafify J f) := by
  have hcop : ∀ (M : FormalCoproduct.{u} C) (j : M.I) (X : Sheaf J (Type u))
      {Z : Sheaf J (Type u)}
      (g : (prod.functor.obj (∐ (fun l : M.I ↦ SemiRepresentable.componentSheafifiedYoneda J M l))).obj X ⟶ Z),
      Limits.Sigma.ι (fun l : M.I ↦ (prod.functor.obj (SemiRepresentable.componentSheafifiedYoneda J M l)).obj X) j ≫
          (SemiRepresentable.coproductOfProductsIso J (fun l : M.I ↦ SemiRepresentable.componentSheafifiedYoneda J M l) X).hom ≫ g =
        (prod.functor.map
          (Limits.Sigma.ι (fun l : M.I ↦ SemiRepresentable.componentSheafifiedYoneda J M l) j)).app X ≫ g := by
    intro M j X Z g
    rw [← Category.assoc]
    exact congrArg (· ≫ g)
      (SemiRepresentable.coproductOfProductsIso_ι_hom J (fun l : M.I ↦ SemiRepresentable.componentSheafifiedYoneda J M l) X j)
  rw [Iso.inv_comp_eq]
  apply NatTrans.ext
  funext X
  change Limits.Sigma.desc (fun i : K.I ↦ (prod.functor.map (SemiRepresentable.phiSheafify J f i)).app X ≫
          Limits.Sigma.ι (fun j : L.I ↦
            (prod.functor.obj (SemiRepresentable.componentSheafifiedYoneda J L j)).obj X) (f.f i)) ≫
        (SemiRepresentable.coproductOfProductsIso J (fun l : L.I ↦ SemiRepresentable.componentSheafifiedYoneda J L l) X).hom ≫
          (prod.functor.map (SemiRepresentable.sheafifiedFormalCoproductIso J L).inv).app X =
      ((SemiRepresentable.coproductOfProductsIso J (fun l : K.I ↦ SemiRepresentable.componentSheafifiedYoneda J K l) X).hom ≫
          (prod.functor.map (SemiRepresentable.sheafifiedFormalCoproductIso J K).inv).app X) ≫
        (prod.functor.map (SemiRepresentable.totSheafify J f)).app X
  apply Limits.Sigma.hom_ext
  intro i
  rw [Limits.Sigma.ι_comp_desc_assoc, Category.assoc, hcop L (f.f i) X, Category.assoc,
    hcop K i X]
  simp only [← NatTrans.comp_app, ← Functor.map_comp]
  exact congrArg (fun h ↦ (prod.functor.map h).app X)
    (SemiRepresentable.sheafifiedFormalCoproductIso_inv_map J f i)

/-! ### Stacks 0D86, naturally in the semi-representable object -/

/-- The conjugate of the coproduct transition, read through the internal-hom adjunctions, is the
contravariant action of the internal hom on `F(f)^#`. -/
theorem _root_.Stacks.CategoryTheory.SemiRepresentable.conjugateEquiv_coproductSheafHomAdjunction_coproductProdFunctorMap (f : K ⟶ L) :
    conjugateEquiv (SemiRepresentable.coproductSheafHomAdjunction J L) (SemiRepresentable.coproductSheafHomAdjunction J K)
        (SemiRepresentable.coproductProdFunctorMap J f) =
      SheafHomAdj.sheafHomContraMap (SemiRepresentable.totSheafify J f) := by
  rw [show SemiRepresentable.coproductSheafHomAdjunction J L =
        (SemiRepresentable.prodSheafHomAdjunctionTotal J L).ofNatIsoLeft (SemiRepresentable.coproductProdFunctorIso J L).symm from rfl,
    show SemiRepresentable.coproductSheafHomAdjunction J K =
        (SemiRepresentable.prodSheafHomAdjunctionTotal J K).ofNatIsoLeft (SemiRepresentable.coproductProdFunctorIso J K).symm from rfl,
    conjugateEquiv_ofNatIsoLeft]
  exact congrArg
    (conjugateEquiv (SemiRepresentable.prodSheafHomAdjunctionTotal J L) (SemiRepresentable.prodSheafHomAdjunctionTotal J K))
    (SemiRepresentable.coproductProdFunctorMap_comp_coproductProdFunctorIso J f)

/-- **Stacks 0D86, natural in the semi-representable object.** For a morphism `f : K ⟶ L` of
semi-representable objects of a small site `(C, J)`, the square

```
∏ j, j_{L_j,*} j_{L_j}^{-1} ----≅----> SheafHom(F(L)^#, -)
         |                                    |
   piPushPullMap f                 SheafHom(F(f)^#, -)
         v                                    v
∏ i, j_{K_i,*} j_K_i^{-1} ----≅----> SheafHom(F(K)^#, -)
```

commutes, the two horizontal isomorphisms being
`CategoryTheory.SemiRepresentable.localizationPushforwardPullbackNatIsoSheafHom`, i.e. Stacks
0D86 at `L` and at `K`. -/
theorem _root_.Stacks.CategoryTheory.SemiRepresentable.localizationPushforwardPullbackNatIsoSheafHom_naturality (f : K ⟶ L) :
    SemiRepresentable.piPushPullMap J f ≫ (SemiRepresentable.localizationPushforwardPullbackNatIsoSheafHom J K).hom =
      (SemiRepresentable.localizationPushforwardPullbackNatIsoSheafHom J L).hom ≫
        SheafHomAdj.sheafHomContraMap (SemiRepresentable.totSheafify J f) := by
  have hK : (SemiRepresentable.localizationPushforwardPullbackNatIsoSheafHom J K).hom =
      (SemiRepresentable.productPushPullIsoSheafHom J K).hom ≫
        (Adjunction.rightAdjointUniq (SemiRepresentable.coproductProductAdjunction J K)
          (SemiRepresentable.coproductSheafHomAdjunction J K)).hom := rfl
  have hL : (SemiRepresentable.localizationPushforwardPullbackNatIsoSheafHom J L).hom =
      (SemiRepresentable.productPushPullIsoSheafHom J L).hom ≫
        (Adjunction.rightAdjointUniq (SemiRepresentable.coproductProductAdjunction J L)
          (SemiRepresentable.coproductSheafHomAdjunction J L)).hom := rfl
  have hsq : SemiRepresentable.piSheafHomMap J f ≫
        (Adjunction.rightAdjointUniq (SemiRepresentable.coproductProductAdjunction J K)
          (SemiRepresentable.coproductSheafHomAdjunction J K)).hom =
      (Adjunction.rightAdjointUniq (SemiRepresentable.coproductProductAdjunction J L)
        (SemiRepresentable.coproductSheafHomAdjunction J L)).hom ≫
        SheafHomAdj.sheafHomContraMap (SemiRepresentable.totSheafify J f) := by
    rw [SemiRepresentable.piSheafHomMap_eq_conjugateEquiv,
      ← SemiRepresentable.conjugateEquiv_coproductSheafHomAdjunction_coproductProdFunctorMap]
    exact conjugateEquiv_comp_comm_of_id (SemiRepresentable.coproductProductAdjunction J L)
      (SemiRepresentable.coproductProductAdjunction J K) (SemiRepresentable.coproductSheafHomAdjunction J K)
      (SemiRepresentable.coproductSheafHomAdjunction J L) (SemiRepresentable.coproductProdFunctorMap J f)
  rw [hK, hL, ← Category.assoc, SemiRepresentable.piPushPullMap_comp_productPushPullIsoSheafHom, Category.assoc,
    hsq, ← Category.assoc]

/-- The push-pull transition of an identity morphism is the identity: the transition is not
degenerate. -/
theorem _root_.Stacks.CategoryTheory.SemiRepresentable.piPushPullMap_id (K : FormalCoproduct.{u} C) :
    SemiRepresentable.piPushPullMap J (𝟙 K) = 𝟙 (SemiRepresentable.productPushPullFunctor J K) := by
  apply NatTrans.ext
  funext X
  change Pi.lift (fun i : K.I ↦
      Pi.π (fun j : K.I ↦ (localizationPullback (K.obj j) J ⋙
        localizationPushforward (K.obj j) J).obj X) i ≫
        (SemiRepresentable.pushPullContraMap J (𝟙 (K.obj i))).app X) =
    𝟙 (∏ᶜ fun j : K.I ↦ (localizationPullback (K.obj j) J ⋙
      localizationPushforward (K.obj j) J).obj X)
  apply Limits.Pi.hom_ext
  intro i
  rw [Limits.Pi.lift_comp_π, SemiRepresentable.pushPullContraMap_id, NatTrans.id_app, Category.comp_id,
    Category.id_comp]

/-! ### Push-pull along the componentwise localization functor -/

/-- The localization datum of a semi-representable object against itself: the site `(C, J)`, the
object `M` in both slots and the identity morphism between them. Its localization functor is the
componentwise localization functor `j_M : C/M ⥤ C` and its source topology is the componentwise
localized topology, so it is what produces the continuity and cocontinuity of `j_M`. -/
abbrev _root_.Stacks.CategoryTheory.SemiRepresentable.selfLocalizationSites (M : FormalCoproduct.{u} C) : SemiRepresentable.LocalizationSites.{u} C J :=
  ⟨M, M, 𝟙 M⟩

/-- **Stacks 0D85.** The componentwise localization functor `j_M : C/M ⥤ C` is continuous for the
componentwise localized topology. -/
instance _root_.Stacks.CategoryTheory.SemiRepresentable.componentOverForget_isContinuous (M : FormalCoproduct.{u} C) :
    (SemiRepresentable.componentOverForget M).IsContinuous (SemiRepresentable.componentwiseTopology J M) J :=
  SemiRepresentable.LocalizationSites.localizationFunctor_isContinuous (SemiRepresentable.selfLocalizationSites J M)

/-- **Stacks 0D85.** The componentwise localization functor `j_M : C/M ⥤ C` is cocontinuous for
the componentwise localized topology. -/
instance _root_.Stacks.CategoryTheory.SemiRepresentable.componentOverForget_isCocontinuous (M : FormalCoproduct.{u} C) :
    (SemiRepresentable.componentOverForget M).IsCocontinuous (SemiRepresentable.componentwiseTopology J M) J :=
  SemiRepresentable.LocalizationSites.localizationFunctor_isCocontinuous (SemiRepresentable.selfLocalizationSites J M)

section DefinitionalProbes

variable (M : FormalCoproduct.{u} C)

example : (SemiRepresentable.componentOverForget M).sheafPushforwardContinuous (Type u)
      (SemiRepresentable.componentwiseTopology J M) J ⋙ SemiRepresentable.restrictSheaf J M (Type u) =
    Functor.pi' (fun i : M.I => localizationPullback (M.obj i) J) := rfl

example : (SemiRepresentable.formalCoproductSliceSheavesEquivalence J M (Type u)).val.functor =
    SemiRepresentable.restrictSheaf J M (Type u) := rfl

example : Functor.pi' (fun i : M.I => localizationPullback (M.obj i) J) ⋙
      (Functor.pi (fun i : M.I => localizationPushforward (M.obj i) J) ⋙ Pi.functor M.I) =
    SemiRepresentable.productPushPullFunctor J M := rfl

end DefinitionalProbes

/-- **The product of the componentwise pushforwards is pushforward along `j_M`, read through the
product description of sheaves on `C/M`.** Restriction along `j_M` followed by the product
description is the family of componentwise restrictions, so the two functors here are both right
adjoint to that family and therefore agree. -/
def _root_.Stacks.CategoryTheory.SemiRepresentable.componentPushforwardSliceIso (M : FormalCoproduct.{u} C) :
    Functor.pi (fun i : M.I => localizationPushforward (M.obj i) J) ⋙ Pi.functor M.I ≅
      (SemiRepresentable.formalCoproductSliceSheavesEquivalence J M (Type u)).val.inverse ⋙
        (SemiRepresentable.componentOverForget M).sheafPushforwardCocontinuous (Type u)
          (SemiRepresentable.componentwiseTopology J M) J :=
  (SemiRepresentable.componentLocalizationAdjunction J M).rightAdjointUniq
    ((((SemiRepresentable.componentOverForget M).sheafAdjunctionCocontinuous (Type u)
          (SemiRepresentable.componentwiseTopology J M) J).comp
        (SemiRepresentable.formalCoproductSliceSheavesEquivalence J M (Type u)).val.toAdjunction).ofNatIsoLeft
      (Iso.refl _))

/-- **The defining property of `componentPushforwardSliceIso`**: it is the comparison of two
right adjoints of the family of componentwise restrictions, so its inverse carries the counit of
the componentwise localization adjunction to the counit of push-pull along `j_M` composed with
the counit of the product description of sheaves on `C/M`. -/
theorem _root_.Stacks.CategoryTheory.SemiRepresentable.componentPushforwardSliceIso_inv_app_counit (M : FormalCoproduct.{u} C)
    (Z : (i : M.I) → Sheaf (J.over (M.obj i)) (Type u)) :
    (Functor.pi' fun i : M.I => localizationPullback (M.obj i) J).map
          ((SemiRepresentable.componentPushforwardSliceIso J M).inv.app Z) ≫
        (SemiRepresentable.componentLocalizationAdjunction J M).counit.app Z =
      (SemiRepresentable.formalCoproductSliceSheavesEquivalence J M (Type u)).val.functor.map
          (((SemiRepresentable.componentOverForget M).sheafAdjunctionCocontinuous (Type u)
              (SemiRepresentable.componentwiseTopology J M) J).counit.app
            ((SemiRepresentable.formalCoproductSliceSheavesEquivalence J M (Type u)).val.inverse.obj Z)) ≫
        (SemiRepresentable.formalCoproductSliceSheavesEquivalence J M (Type u)).val.counit.app Z := by
  have h : (Functor.pi' fun i : M.I => localizationPullback (M.obj i) J).map
        ((SemiRepresentable.componentPushforwardSliceIso J M).inv.app Z) ≫
      (SemiRepresentable.componentLocalizationAdjunction J M).counit.app Z =
      ((((SemiRepresentable.componentOverForget M).sheafAdjunctionCocontinuous (Type u)
            (SemiRepresentable.componentwiseTopology J M) J).comp
          (SemiRepresentable.formalCoproductSliceSheavesEquivalence J M (Type u)).val.toAdjunction).ofNatIsoLeft
        (Iso.refl _)).counit.app Z :=
    Adjunction.rightAdjointUniq_hom_app_counit _ _ Z
  rw [h]
  simp only [Adjunction.ofNatIsoLeft_counit, Iso.refl_inv, NatTrans.comp_app,
    Functor.whiskerLeft_app, NatTrans.id_app, Adjunction.comp_counit_app,
    Equivalence.toAdjunction_counit, Functor.comp_obj, Category.id_comp]
  rfl

/-- **Push-pull along `j_M` is the left-hand side of Stacks 0D86.** Push-pull along the
componentwise localization functor `j_M : C/M ⥤ C` of a semi-representable object `M` is the
product of the push-pull functors of the components of `M`.

It is the unit of the product description of sheaves on `C/M`, inserted between the restriction
and the pushforward, followed by `componentPushforwardSliceIso`; the latter is where uniqueness
of adjoints is used.

The topology on `C/M` is a parameter, together with a proof that it is the componentwise
localized topology, so that the statement applies verbatim to a site whose topology is only
propositionally that one. -/
def _root_.Stacks.CategoryTheory.SemiRepresentable.pushPullProductIso (M : FormalCoproduct.{u} C)
    (Jc : GrothendieckTopology (SemiRepresentable.ComponentOver M)) (hJc : Jc = SemiRepresentable.componentwiseTopology J M)
    [(SemiRepresentable.componentOverForget M).IsContinuous Jc J]
    [(SemiRepresentable.componentOverForget M).IsCocontinuous Jc J] :
    (SemiRepresentable.componentOverForget M).sheafPushforwardContinuous (Type u) Jc J ⋙
        (SemiRepresentable.componentOverForget M).sheafPushforwardCocontinuous (Type u) Jc J ≅
      SemiRepresentable.productPushPullFunctor J M := by
  subst hJc
  exact Functor.isoWhiskerLeft
        ((SemiRepresentable.componentOverForget M).sheafPushforwardContinuous (Type u)
          (SemiRepresentable.componentwiseTopology J M) J)
        (Functor.isoWhiskerRight (SemiRepresentable.formalCoproductSliceSheavesEquivalence J M (Type u)).val.unitIso
          ((SemiRepresentable.componentOverForget M).sheafPushforwardCocontinuous (Type u)
            (SemiRepresentable.componentwiseTopology J M) J)) ≪≫
      Functor.isoWhiskerLeft (Functor.pi' fun i : M.I => localizationPullback (M.obj i) J)
        (SemiRepresentable.componentPushforwardSliceIso J M).symm

/-- The component of `pushPullProductIso` at the componentwise localized topology: the unit of
the product description of sheaves on `C/M`, pushed forward along `j_M`, then
`componentPushforwardSliceIso`. -/
theorem _root_.Stacks.CategoryTheory.SemiRepresentable.pushPullProductIso_hom_app (M : FormalCoproduct.{u} C) (X : Sheaf J (Type u)) :
    (SemiRepresentable.pushPullProductIso J M (SemiRepresentable.componentwiseTopology J M) rfl).hom.app X =
      ((SemiRepresentable.componentOverForget M).sheafPushforwardCocontinuous (Type u)
            (SemiRepresentable.componentwiseTopology J M) J).map
          ((SemiRepresentable.formalCoproductSliceSheavesEquivalence J M (Type u)).val.unitIso.hom.app
            (((SemiRepresentable.componentOverForget M).sheafPushforwardContinuous (Type u)
              (SemiRepresentable.componentwiseTopology J M) J).obj X)) ≫
        (SemiRepresentable.componentPushforwardSliceIso J M).inv.app
          ((SemiRepresentable.formalCoproductSliceSheavesEquivalence J M (Type u)).val.functor.obj
            (((SemiRepresentable.componentOverForget M).sheafPushforwardContinuous (Type u)
              (SemiRepresentable.componentwiseTopology J M) J).obj X)) :=
  rfl

/-- **Push-pull along `j_M` is the internal hom out of `F(M)^#`.** Composing
`pushPullProductIso` with Stacks 0D86 identifies push-pull along the componentwise localization
functor of a semi-representable object `M` with `SheafHom(F(M)^#, -)`. -/
def _root_.Stacks.CategoryTheory.SemiRepresentable.pushPullSheafHomIso (M : FormalCoproduct.{u} C)
    (Jc : GrothendieckTopology (SemiRepresentable.ComponentOver M)) (hJc : Jc = SemiRepresentable.componentwiseTopology J M)
    [(SemiRepresentable.componentOverForget M).IsContinuous Jc J]
    [(SemiRepresentable.componentOverForget M).IsCocontinuous Jc J] :
    (SemiRepresentable.componentOverForget M).sheafPushforwardContinuous (Type u) Jc J ⋙
        (SemiRepresentable.componentOverForget M).sheafPushforwardCocontinuous (Type u) Jc J ≅
      SheafHomAdj.sheafHomFunctor (SemiRepresentable.formalCoproductSheafifiedYoneda J M) :=
  SemiRepresentable.pushPullProductIso J M Jc hJc ≪≫ SemiRepresentable.localizationPushforwardPullbackNatIsoSheafHom J M

end CategoryTheory.SemiRepresentable

end
