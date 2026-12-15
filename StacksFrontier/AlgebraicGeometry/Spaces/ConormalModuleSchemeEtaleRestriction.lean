module

public import StacksFrontier.AlgebraicGeometry.Spaces.ConormalLeadingIdentityStack
public import StacksFrontier.AlgebraicGeometry.Spaces.ConormalModuleOfImmersionRestrictionCanonical
public import StacksFrontier.AlgebraicGeometry.Spaces.ConormalSquarePieceMapCompositionLaw

/-!
# Stacks 04CO: the conormal sheaf restricted to an étale scheme chart

Let `i : Z ⟶ X` be an immersion of algebraic spaces over a scheme `S` contained in a big fppf
site `B`, let `U` be a scheme of the site and `φ : U ⟶ X` an étale morphism, and let

```
Z_U --p--> Z
|j         |i
U  --φ-->  X
```

be a cartesian square in which `Z_U = U ×_X Z` is a scheme `R` of the site and `j : R ⟶ U` a
morphism of schemes.  [Stacks Project, Tag 04CO] says that `Z_U` is a locally closed subscheme
of `U` and that

`𝒞_{Z/X}|_{Z_U} = 𝒞_{Z_U/U}`

canonically and functorially in `U`, where on the right `𝒞_{Z_U/U}` is the conormal sheaf of the
immersion of **schemes** `Z_U ⟶ U` of Morphisms, Definition [Stacks Project, Tag 01R2]
(`Stacks.Conormal.conormalSheaf`), read as a module on the small étale site of the algebraic
space `Z_U` (its associated module, `AlgebraicGeometry.SmallEtale.associatedModule`, transported
by `AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence`).

## Main results

* `AlgebraicGeometry.Space.isImmersion_toScheme_of_isPullback`: `Z_U ⟶ U` is an immersion of
  schemes.
* `AlgebraicGeometry.Space.exists_isPullback_representedSpaceMap`: the fibre product `U ×_X Z` is
  represented by a scheme of the site.
* `AlgebraicGeometry.Space.isIso_conormalModuleSchemeEtaleRestriction`: the canonical map
  `𝒞_{Z/X}|_{Z_U} ⟶ 𝒞_{Z_U/U}` is an isomorphism.
* `AlgebraicGeometry.Space.conormalModuleSchemeEtaleRestriction_comp`: functoriality in `U`.
* `AlgebraicGeometry.Space.conormalModuleSchemeEtaleRestriction`: **Stacks 04CO**, all clauses
  in one statement.

The canonical map is the composite
`conormalMapOfImmersions … ≫ (conormalModuleOfImmersionRepresentedIso …).hom` of the canonical
map of [Stacks Project, Tag 04CP] at the cartesian square and the identification of part (1) of
[Stacks Project, Tag 04G2].

## References

* [Stacks Project, Tag 04CO](https://stacks.math.columbia.edu/tag/04CO)
* [Stacks Project, Tag 04CP](https://stacks.math.columbia.edu/tag/04CP)
* [Stacks Project, Tag 04G2](https://stacks.math.columbia.edu/tag/04G2)
* [Stacks Project, Tag 01R2](https://stacks.math.columbia.edu/tag/01R2)
* [Stacks Project, Tag 01R4](https://stacks.math.columbia.edu/tag/01R4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace Stacks.CategoryTheory

/-- For a functor `M`, if `c' = a ≫ M(c₁) ≫ c₂` and `c₂ ≫ e' = M(e) ≫ t`, then
`c' ≫ e' = a ≫ M(c₁ ≫ e) ≫ t`. -/
theorem comp_eq_comp_map_comp_of {C : Type*} {D : Type*} [Category C] [Category D] (M : C ⥤ D)
    {P Y₁ Y₂ : C} {Q W W' : D} (a : Q ⟶ M.obj P) (c₁ : P ⟶ Y₁) (e : Y₁ ⟶ Y₂)
    (c₂ : M.obj Y₁ ⟶ W) (e' : W ⟶ W') (t : M.obj Y₂ ⟶ W') (c' : Q ⟶ W)
    (hcomp : c' = a ≫ M.map c₁ ≫ c₂) (hnat : c₂ ≫ e' = M.map e ≫ t) :
    c' ≫ e' = a ≫ M.map (c₁ ≫ e) ≫ t := by
  rw [hcomp, Category.assoc, Category.assoc, hnat, Functor.map_comp, Category.assoc]

end Stacks.CategoryTheory

namespace AlgebraicGeometry.Space

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {Z X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} {R V : Stacks.AlgebraicGeometry.BigFppfOver B S hS}

/-- **`Z_U = U ×_X Z` is a locally closed subscheme of `U`.**  In a cartesian square whose lower
left corner is a scheme `U` and whose upper left corner is a scheme `R`, the morphism of schemes
`R ⟶ U` is an immersion when `i` is. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isImmersion_toScheme_of_isPullback {i : Z ⟶ X}
    {φ : (⟨yoneda.obj V, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS V⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) ⟶ X}
    {j : R ⟶ V}
    {p : (⟨yoneda.obj R, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS R⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) ⟶ Z}
    (sq : IsPullback p (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS j) i φ) (hi : Stacks.AlgebraicGeometry.Space.IsImmersion B S hS i.hom) :
    AlgebraicGeometry.IsImmersion ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map j) :=
  (Stacks.AlgebraicGeometry.BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS
    (@AlgebraicGeometry.IsImmersion.{u} : MorphismProperty Scheme.{u}) j).1
    (Stacks.AlgebraicGeometry.Space.isImmersion_of_isPullback B S hS sq hi)

/-- **The fibre product `U ×_X Z` is a scheme.**  The base change of an immersion along a
morphism from a scheme `U` of the site is represented by a scheme of the site. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.exists_isPullback_representedSpaceMap (i : Z ⟶ X) (hi : Stacks.AlgebraicGeometry.Space.IsImmersion B S hS i.hom)
    (φ : (⟨yoneda.obj V, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS V⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) ⟶ X) :
    ∃ (R : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (j : R ⟶ V)
      (p : (⟨yoneda.obj R, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS R⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) ⟶ Z),
      IsPullback p (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS j) i φ :=
  ⟨hi.rep.pullback φ.hom, hi.rep.snd φ.hom, ObjectProperty.homMk (hi.rep.fst φ.hom),
    IsPullback.of_map_of_faithful
      (F := ObjectProperty.ι (fun T : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u =>
        Stacks.AlgebraicGeometry.IsAlgebraicSpace B S hS T))
      (hi.rep.isPullback φ.hom)⟩

section Square

attribute [local irreducible] Stacks.AlgebraicGeometry.Space.modulePullback Stacks.AlgebraicGeometry.Space.modulePullbackCompIso Stacks.AlgebraicGeometry.Space.modulePullbackIdIso
  Stacks.AlgebraicGeometry.Space.representedModuleObjPullbackIso Stacks.AlgebraicGeometry.Space.representedAssociatedModulePullbackIso
  Stacks.AlgebraicGeometry.Space.squarePullbackCompIso Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence

variable {i : Z ⟶ X}
    {φ : (⟨yoneda.obj V, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS V⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) ⟶ X}
    {j : R ⟶ V}
    {p : (⟨yoneda.obj R, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS R⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) ⟶ Z}

/-- **Stacks 04CO, the identification is an isomorphism.**  For `φ` étale the canonical map
`𝒞_{Z/X}|_{Z_U} = p^*𝒞_{Z/X} ⟶ 𝒞_{Z_U/U}` — the canonical map of [Stacks Project, Tag 04CP] of
the square, followed by the identification of part (1) of [Stacks Project, Tag 04G2] of the
conormal module of the represented immersion `Z_U ⟶ U` with the conormal sheaf of the immersion of
schemes of Morphisms, Definition [Stacks Project, Tag 01R2] — is an isomorphism. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_conormalModuleSchemeEtaleRestriction
    (sq : IsPullback p (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS j) i φ) (hi : Stacks.AlgebraicGeometry.Space.IsImmersion B S hS i.hom)
    (hφ : Stacks.AlgebraicGeometry.Space.IsEtale B S hS φ.hom) :
    haveI := Stacks.AlgebraicGeometry.Space.isImmersion_toScheme_of_isPullback B S hS sq hi
    IsIso (Stacks.AlgebraicGeometry.Space.conormalMapOfImmersions B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS j) i
        p φ
        (Stacks.AlgebraicGeometry.Space.isImmersion_representedSpaceMap B S hS j) hi sq.w.symm ≫
      (Stacks.AlgebraicGeometry.Space.conormalModuleOfImmersionRepresentedIso B S hS j).hom) :=
  have := Stacks.AlgebraicGeometry.Space.isImmersion_toScheme_of_isPullback B S hS sq hi
  have : IsIso (Stacks.AlgebraicGeometry.Space.conormalMapOfImmersions B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS j) i
        p φ
        (Stacks.AlgebraicGeometry.Space.isImmersion_representedSpaceMap B S hS j) hi sq.w.symm) := by
    rw [← Stacks.AlgebraicGeometry.Space.conormalModuleOfImmersionEtaleRestrictionIso_hom B S hS p (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS j)
      i φ sq hi hφ]
    infer_instance
  @IsIso.comp_isIso _ _ _ _ _ _ _ this (Iso.isIso_hom _)

/-- **Stacks 04CO, functoriality in `U`.**  Let `ψ : U' ⟶ U` be a morphism of schemes of the
site over `X`, let `Z_{U'} = U' ×_X Z` be represented by `j' : R' ⟶ V'`, and let `b : R' ⟶ R` be
the induced morphism, with `j' ≫ ψ = b ≫ j` and the square for `U'` the pasting of the square of
`ψ` with the square for `U`.  Then the identification of Stacks 04CO for `U'` is the composition
comparison of [Stacks Project, Tag 03LU], followed by the restriction along `b` of the
identification for `U`, followed by the base change of associated modules and the associated
module of the canonical map of Morphisms, Lemma [Stacks Project, Tag 01R4] of the square of
immersions of schemes `Z_{U'} ⟶ U'`, `Z_U ⟶ U`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.conormalModuleSchemeEtaleRestriction_comp
    (sq : IsPullback p (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS j) i φ) (hi : Stacks.AlgebraicGeometry.Space.IsImmersion B S hS i.hom)
    {R' V' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (ψ : V' ⟶ V) (j' : R' ⟶ V') (b : R' ⟶ R)
    (hb : j' ≫ ψ = b ≫ j)
    (sq' : IsPullback (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS b ≫ p) (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS j') i
      (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS ψ ≫ φ)) :
    haveI := Stacks.AlgebraicGeometry.Space.isImmersion_toScheme_of_isPullback B S hS sq hi
    haveI := Stacks.AlgebraicGeometry.Space.isImmersion_toScheme_of_isPullback B S hS sq' hi
    Stacks.AlgebraicGeometry.Space.conormalMapOfImmersions B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS j') i
        (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS b ≫ p) (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS ψ ≫ φ)
        (Stacks.AlgebraicGeometry.Space.isImmersion_representedSpaceMap B S hS j') hi sq'.w.symm ≫
      (Stacks.AlgebraicGeometry.Space.conormalModuleOfImmersionRepresentedIso B S hS j').hom =
      (Stacks.AlgebraicGeometry.Space.modulePullbackCompIso B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS b) p).inv.app
          (Stacks.AlgebraicGeometry.Space.immersionConormalModule B S hS i hi) ≫
        (Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS b)).map
          (Stacks.AlgebraicGeometry.Space.conormalMapOfImmersions B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS j) i
        p φ
        (Stacks.AlgebraicGeometry.Space.isImmersion_representedSpaceMap B S hS j) hi sq.w.symm ≫
            (Stacks.AlgebraicGeometry.Space.conormalModuleOfImmersionRepresentedIso B S hS j).hom) ≫
        (Stacks.AlgebraicGeometry.Space.representedAssociatedModulePullbackIso B S hS b
            (Stacks.AlgebraicGeometry.Space.relativelyRepresentable_yoneda_map B S hS b)
            (Stacks.Conormal.conormalSheaf ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map j))).hom ≫
        (Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS R').functor.map
          ((Stacks.AlgebraicGeometry.SmallEtale.associatedModule (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
              ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj R') R'.left.property).map
            (Stacks.Immersion.immersionConormalSheafMap
              ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map j')
              ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map j)
              ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map b)
              ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map ψ)
              (Stacks.AlgebraicGeometry.Space.toShHom_square_of_comp_eq B S hS j' j b ψ hb))) :=
  haveI := Stacks.AlgebraicGeometry.Space.isImmersion_toScheme_of_isPullback B S hS sq hi
  haveI := Stacks.AlgebraicGeometry.Space.isImmersion_toScheme_of_isPullback B S hS sq' hi
  Stacks.CategoryTheory.comp_eq_comp_map_comp_of
    (Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS b)) _ _ _ _ _ _ _
    (Stacks.AlgebraicGeometry.Space.conormalMapOfImmersions_comp B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS j')
      (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS j) i (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS b)
      (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS ψ) p φ (Stacks.AlgebraicGeometry.Space.isImmersion_representedSpaceMap B S hS j')
      (Stacks.AlgebraicGeometry.Space.isImmersion_representedSpaceMap B S hS j) hi
      (Stacks.AlgebraicGeometry.Space.representedSpaceMap_square_of_comp_eq B S hS j' j b ψ hb) sq.w.symm sq'.w.symm)
    (Stacks.AlgebraicGeometry.Space.conormalModuleOfImmersionRepresentedIso_naturality B S hS j' j b ψ hb)

end Square

/-- **Stacks 04CO.**  Let `i : Z ⟶ X` be an immersion of algebraic spaces over `S`, let `U` be a
scheme of the site and `φ : U ⟶ X` étale.  Then

* the fibre product `Z_U = U ×_X Z` is a scheme `R` of the site, and for every presentation of
  it by a cartesian square with `j : R ⟶ U` and `p : Z_U ⟶ Z`:
* `j` is an immersion of schemes, so `Z_U` is a locally closed subscheme of `U`;
* the canonical map `𝒞_{Z/X}|_{Z_U} = p^*𝒞_{Z/X} ⟶ 𝒞_{Z_U/U}` — the canonical map of
  [Stacks Project, Tag 04CP] of the square followed by part (1) of [Stacks Project, Tag 04G2],
  whose target is the conormal sheaf `Stacks.Conormal.conormalSheaf` of the immersion of schemes
  `j` of Morphisms, Definition [Stacks Project, Tag 01R2] read on the small étale site — is an
  isomorphism;
* this identification is functorial in `U`: for a morphism `ψ : U' ⟶ U` of schemes over `X`
  with induced `b : Z_{U'} ⟶ Z_U`, the identification for `U'` is the restriction along `b` of
  the identification for `U` followed by the canonical map of Morphisms, Lemma
  [Stacks Project, Tag 01R4] of the schemes. -/
@[stacks 04CO]
theorem _root_.Stacks.AlgebraicGeometry.Space.conormalModuleSchemeEtaleRestriction (i : Z ⟶ X) (hi : Stacks.AlgebraicGeometry.Space.IsImmersion B S hS i.hom)
    (φ : (⟨yoneda.obj V, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS V⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) ⟶ X)
    (hφ : Stacks.AlgebraicGeometry.Space.IsEtale B S hS φ.hom) :
    (∃ (R : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (j : R ⟶ V)
      (p : (⟨yoneda.obj R, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS R⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) ⟶ Z),
      IsPullback p (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS j) i φ) ∧
    ∀ {R : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (j : R ⟶ V)
      (p : (⟨yoneda.obj R, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS R⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) ⟶ Z)
      (sq : IsPullback p (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS j) i φ),
      AlgebraicGeometry.IsImmersion ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map j) ∧
      (haveI := Stacks.AlgebraicGeometry.Space.isImmersion_toScheme_of_isPullback B S hS sq hi
      IsIso (Stacks.AlgebraicGeometry.Space.conormalMapOfImmersions B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS j) i
        p φ
        (Stacks.AlgebraicGeometry.Space.isImmersion_representedSpaceMap B S hS j) hi sq.w.symm ≫
        (Stacks.AlgebraicGeometry.Space.conormalModuleOfImmersionRepresentedIso B S hS j).hom)) ∧
      ∀ {R' V' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (ψ : V' ⟶ V) (j' : R' ⟶ V') (b : R' ⟶ R)
        (hb : j' ≫ ψ = b ≫ j)
        (sq' : IsPullback (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS b ≫ p) (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS j') i
          (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS ψ ≫ φ)),
        haveI := Stacks.AlgebraicGeometry.Space.isImmersion_toScheme_of_isPullback B S hS sq hi
        haveI := Stacks.AlgebraicGeometry.Space.isImmersion_toScheme_of_isPullback B S hS sq' hi
        Stacks.AlgebraicGeometry.Space.conormalMapOfImmersions B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS j') i
            (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS b ≫ p) (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS ψ ≫ φ)
            (Stacks.AlgebraicGeometry.Space.isImmersion_representedSpaceMap B S hS j') hi sq'.w.symm ≫
          (Stacks.AlgebraicGeometry.Space.conormalModuleOfImmersionRepresentedIso B S hS j').hom =
          (Stacks.AlgebraicGeometry.Space.modulePullbackCompIso B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS b) p).inv.app
              (Stacks.AlgebraicGeometry.Space.immersionConormalModule B S hS i hi) ≫
            (Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS b)).map
              (Stacks.AlgebraicGeometry.Space.conormalMapOfImmersions B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS j) i
            p φ
            (Stacks.AlgebraicGeometry.Space.isImmersion_representedSpaceMap B S hS j) hi sq.w.symm ≫
                (Stacks.AlgebraicGeometry.Space.conormalModuleOfImmersionRepresentedIso B S hS j).hom) ≫
            (Stacks.AlgebraicGeometry.Space.representedAssociatedModulePullbackIso B S hS b
                (Stacks.AlgebraicGeometry.Space.relativelyRepresentable_yoneda_map B S hS b)
                (Stacks.Conormal.conormalSheaf ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map j))).hom ≫
            (Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS R').functor.map
              ((Stacks.AlgebraicGeometry.SmallEtale.associatedModule (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
                  ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj R') R'.left.property).map
                (Stacks.Immersion.immersionConormalSheafMap
                  ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map j')
                  ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map j)
                  ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map b)
                  ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map ψ)
                  (Stacks.AlgebraicGeometry.Space.toShHom_square_of_comp_eq B S hS j' j b ψ hb))) :=
  ⟨Stacks.AlgebraicGeometry.Space.exists_isPullback_representedSpaceMap B S hS i hi φ, fun _ _ sq =>
    ⟨Stacks.AlgebraicGeometry.Space.isImmersion_toScheme_of_isPullback B S hS sq hi,
      Stacks.AlgebraicGeometry.Space.isIso_conormalModuleSchemeEtaleRestriction B S hS sq hi hφ,
      fun ψ j' b hb sq' => Stacks.AlgebraicGeometry.Space.conormalModuleSchemeEtaleRestriction_comp B S hS sq hi ψ j' b hb sq'⟩⟩

end AlgebraicGeometry.Space

end
