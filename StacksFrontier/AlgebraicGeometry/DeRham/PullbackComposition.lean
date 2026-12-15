module

public import StacksFrontier.AlgebraicGeometry.DeRham.FormsPushforwardComp
public import StacksFrontier.AlgebraicGeometry.DeRham.FirstChernClass.DerivedSectionsPullback
public import StacksFrontier.Algebra.Homology.DerivedCategory.CompositionComparisonAssoc

/-!
# Pullback in de Rham cohomology along a composite of squares

Let

```
X'' --f'--> X' --f--> X
 |p''       |p'       |p
 v          v         v
S'' --g'--> S' --g--> S
```

be two commutative squares of schemes. The pullback maps of Section 0FL6,
`f^* : H^i_{dR}(X/S) ⟶ H^i_{dR}(X'/S')`, are functorial: the pullback of the outer square is the
pullback of the right square followed by the pullback of the left square. This is what turns a
statement about fibres of `X/S` into one about fibres of `X/Y` for a morphism `X ⟶ Y` over `S`
(as in the proof of [Stacks, Tag 0FUM]).

## Main results

* `AlgebraicGeometry.Scheme.Hom.deRhamCohomologyPullback_comp`: **pullback in de Rham cohomology
  along a composite of squares is the composite of the pullbacks.**
* `AlgebraicGeometry.Scheme.Hom.deRhamDerivedSectionsPullback_comp`: the same on derived global
  sections of the de Rham complexes.
* `AlgebraicGeometry.Scheme.Hom.deRhamAbelianPushforwardMapPlus_comp`: the canonical maps of de
  Rham complexes `Ω^•_{X/S} ⟶ f_*Ω^•_{X'/S'}` of Section 07HX compose.
* `AlgebraicGeometry.Scheme.Hom.derivedSectionsPullback_comp_derivedSectionsPullback`: pullback
  on derived global sections along morphisms of complexes `K ⟶ f_*K'` and `K' ⟶ f'_*K''` composes
  to pullback along `K ⟶ f_*f'_*K'' = (f' ≫ f)_*K''`.
* `Stacks.Cohomology.DerivedPushforwardSections.mapCochainComplexPlusDerivedUnit_comp_compIso_inv`:
  for additive `F`, `G`, `H` with the acyclicity hypotheses of [Stacks, Tag 015M], `H` of the unit
  of `R(G ∘ F)` read through `R(H ∘ G ∘ F) ≅ RH ∘ R(G ∘ F)` is the unit of `RG` read through
  `R(H ∘ G) ≅ RH ∘ RG`, followed by the unit of `RF` read through `R(H ∘ G ∘ F) ≅ R(H ∘ G) ∘ RF`.

## Implementation notes

The derived half is formal: the comparison of [Stacks, Tag 05T2] is associative
(`CategoryTheory.Functor.rightDerivedFunctorPlusComp_assoc_app`) and the derived-functor unit on
bounded-below complexes factors through it
(`CategoryTheory.Functor.mapCochainComplexPlusDerivedUnit_comp`); taking `F = f'_*`, `G = f_*` and
`H = Γ(X, -)` gives the composition law, because `(f' ≫ f)_* = f'_* ⋙ f_*` and
`Γ(X', -) = f_* ⋙ Γ(X, -)` hold definitionally. The underived half is checked degreewise, where
it is `AlgebraicGeometry.Scheme.Hom.deRhamFormsPushforwardHom_comp_apply` on sections.

Several steps compose morphisms whose endpoints are written `(f' ≫ f)_*K` on one side and
`f_*(f'_*K)` on the other (or `((F ⋙ G) ⋙ H)` and `F ⋙ G ⋙ H`); the two agree only by unfolding,
so these steps are made with `Eq.trans`, `whisker_eq` and `eq_whisker`, which are checked at
default transparency, rather than with `rw` or `simp`.

## References

* [Stacks Project, Section 0FL6](https://stacks.math.columbia.edu/tag/0FL6)
* [Stacks Project, Section 07HX](https://stacks.math.columbia.edu/tag/07HX)
* [Stacks Project, Tag 05T2](https://stacks.math.columbia.edu/tag/05T2)
* [Stacks Project, Tag 015M](https://stacks.math.columbia.edu/tag/015M)
-/

attribute [local instance high]
  Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

@[expose] public noncomputable section

open CategoryTheory Category Limits Opposite TopologicalSpace
open Stacks.Cohomology.Leray Stacks.Cohomology.LerayLowDegree
open Stacks.Cohomology.DerivedPushforwardSections

universe u

namespace Stacks.Cohomology.DerivedPushforwardSections

attribute [local instance] HasDerivedCategory.standard

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives C]
  (F : A ⥤ B) (G : B ⥤ C) (H : C ⥤ D) [F.Additive] [G.Additive] [H.Additive]

/-- The associativity of the comparison of [Stacks, Tag 05T2], read through the isomorphisms
`compIso` of [Stacks, Tag 015M]: `RH` of the comparison `R(G ∘ F) ⟶ RG ∘ RF`, followed by the
inverse of `R(H ∘ G) ≅ RH ∘ RG`, is the inverse of `R(H ∘ G ∘ F) ≅ RH ∘ R(G ∘ F)` followed by
`R(H ∘ G ∘ F) ≅ R(H ∘ G) ∘ RF`. -/
theorem compIso_inv_assoc_app
    (h₁ : ∀ I : A, Injective I → (CategoryTheory.Functor.rightAcyclic H ((F ⋙ G).obj I)))
    (h₂ : ∀ I : B, Injective I → (CategoryTheory.Functor.rightAcyclic H (G.obj I)))
    (h₃ : ∀ I : A, Injective I → (CategoryTheory.Functor.rightAcyclic (G ⋙ H) (F.obj I)))
    (K : DerivedCategory.Plus A) :
    H.rightDerivedFunctorPlus.map ((CategoryTheory.Functor.rightDerivedFunctorPlusComp F G).app K) ≫
        (compIso G H h₂).inv.app (F.rightDerivedFunctorPlus.obj K) =
      (compIso (F ⋙ G) H h₁).inv.app K ≫ (compIso F (G ⋙ H) h₃).hom.app K := by
  rw [← cancel_epi ((compIso (F ⋙ G) H h₁).hom.app K), Iso.hom_inv_id_app_assoc,
    compIso_hom, compIso_hom, reassoc_of% (CategoryTheory.Functor.rightDerivedFunctorPlusComp_assoc_app F G H K)]
  rw [← compIso_hom G H h₂, Iso.hom_inv_id_app, comp_id]

/-- **The derived-functor unit of a composite, read through the comparisons of
[Stacks, Tag 015M].** `RH` of the unit of `R(G ∘ F)` at a bounded-below complex `M`, followed by
the inverse of `R(H ∘ G ∘ F) ≅ RH ∘ R(G ∘ F)`, is `RH` of the unit of `RG` at `F(M)` followed by
the inverse of `R(H ∘ G) ≅ RH ∘ RG`, then `R(H ∘ G)` of the unit of `RF` at `M` followed by the
inverse of `R(H ∘ G ∘ F) ≅ R(H ∘ G) ∘ RF`. -/
theorem mapCochainComplexPlusDerivedUnit_comp_compIso_inv
    (h₁ : ∀ I : A, Injective I → (CategoryTheory.Functor.rightAcyclic H ((F ⋙ G).obj I)))
    (h₂ : ∀ I : B, Injective I → (CategoryTheory.Functor.rightAcyclic H (G.obj I)))
    (h₃ : ∀ I : A, Injective I → (CategoryTheory.Functor.rightAcyclic (G ⋙ H) (F.obj I)))
    (M : CochainComplex.Plus A) :
    H.rightDerivedFunctorPlus.map ((CategoryTheory.Functor.mapCochainComplexPlusDerivedUnit (F ⋙ G)).app M) ≫
        (compIso (F ⋙ G) H h₁).inv.app (DerivedCategory.Plus.Q.obj M) =
      H.rightDerivedFunctorPlus.map
          ((CategoryTheory.Functor.mapCochainComplexPlusDerivedUnit G).app (F.mapCochainComplexPlus.obj M)) ≫
        (compIso G H h₂).inv.app (DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj M)) ≫
        (G ⋙ H).rightDerivedFunctorPlus.map
          ((CategoryTheory.Functor.mapCochainComplexPlusDerivedUnit F).app M) ≫
        (compIso F (G ⋙ H) h₃).inv.app (DerivedCategory.Plus.Q.obj M) := by
  have h1 : (compIso (F ⋙ G) H h₁).inv.app (DerivedCategory.Plus.Q.obj M) =
      H.rightDerivedFunctorPlus.map
          ((CategoryTheory.Functor.rightDerivedFunctorPlusComp F G).app (DerivedCategory.Plus.Q.obj M)) ≫
        (compIso G H h₂).inv.app (F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj M)) ≫
        (compIso F (G ⋙ H) h₃).inv.app (DerivedCategory.Plus.Q.obj M) :=
    (Category.comp_id _).symm.trans ((whisker_eq _
      ((compIso F (G ⋙ H) h₃).hom_inv_id_app (DerivedCategory.Plus.Q.obj M))).symm.trans
      ((Category.assoc _ _ _).symm.trans ((eq_whisker
        (compIso_inv_assoc_app F G H h₁ h₂ h₃ (DerivedCategory.Plus.Q.obj M)).symm _).trans
          (Category.assoc _ _ _))))
  have hN := (compIso G H h₂).inv.naturality ((CategoryTheory.Functor.mapCochainComplexPlusDerivedUnit F).app M)
  dsimp only [Functor.comp_map] at hN
  rw [h1, ← Functor.map_comp_assoc,
    CategoryTheory.Functor.mapCochainComplexPlusDerivedUnit_comp F G _
      (CategoryTheory.Functor.rightDerivedFunctorPlusComp_fac F G) M]
  exact (eq_whisker (H.rightDerivedFunctorPlus.map_comp _ _) _).trans
    ((Category.assoc _ _ _).trans (whisker_eq _ ((reassoc_of% hN) _)))

end Stacks.Cohomology.DerivedPushforwardSections

namespace AlgebraicGeometry.Scheme.Hom

attribute [local instance] HasDerivedCategory.standard

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {X'' X' X : Scheme.{u}} (f' : X'' ⟶ X') (f : X' ⟶ X)


/-- Derived global sections of the unit of `R(f' ≫ f)_*`, read through the comparison of
[Stacks, Tag 01EZ] for the composite, is the unit of `Rf_*` read through the comparison for `f`
followed by the unit of `Rf'_*` read through the comparison for `f'`. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.sections_map_derivedUnit_comp_derivedSectionsPushforwardIso_inv
    (M : CochainComplex.Plus (AbelianSheaf X''.toRingedSpace.carrier)) :
    (sectionsFunctor X.toRingedSpace.carrier ⊤).rightDerivedFunctorPlus.map
        ((Stacks.CategoryTheory.Functor.mapCochainComplexPlusDerivedUnit
          (abelianPushforward.{u, u} (f' ≫ f).base)).app M) ≫
        (Stacks.AlgebraicGeometry.Scheme.Hom.derivedSectionsPushforwardIso (f' ≫ f)).inv.app (DerivedCategory.Plus.Q.obj M) =
      (sectionsFunctor X.toRingedSpace.carrier ⊤).rightDerivedFunctorPlus.map
          ((Stacks.CategoryTheory.Functor.mapCochainComplexPlusDerivedUnit (abelianPushforward.{u, u} f.base)).app
            ((abelianPushforward.{u, u} f'.base).mapCochainComplexPlus.obj M)) ≫
        (Stacks.AlgebraicGeometry.Scheme.Hom.derivedSectionsPushforwardIso f).inv.app
          (DerivedCategory.Plus.Q.obj
            ((abelianPushforward.{u, u} f'.base).mapCochainComplexPlus.obj M)) ≫
        (sectionsFunctor X'.toRingedSpace.carrier ⊤).rightDerivedFunctorPlus.map
          ((Stacks.CategoryTheory.Functor.mapCochainComplexPlusDerivedUnit (abelianPushforward.{u, u} f'.base)).app M) ≫
        (Stacks.AlgebraicGeometry.Scheme.Hom.derivedSectionsPushforwardIso f').inv.app (DerivedCategory.Plus.Q.obj M) :=
  mapCochainComplexPlusDerivedUnit_comp_compIso_inv (abelianPushforward.{u, u} f'.base)
    (abelianPushforward.{u, u} f.base) (sectionsFunctor X.toRingedSpace.carrier ⊤)
    (Stacks.AlgebraicGeometry.Scheme.Hom.rightAcyclic_abelianPushforward_obj (f' ≫ f)) (Stacks.AlgebraicGeometry.Scheme.Hom.rightAcyclic_abelianPushforward_obj f)
    (Stacks.AlgebraicGeometry.Scheme.Hom.rightAcyclic_abelianPushforward_obj f') M

/-- **Pullback on derived global sections along a composite.** For `φ : K ⟶ f_*K'` on `X` and
`ψ : K' ⟶ f'_*K''` on `X'`, pulling back along `φ` and then along `ψ` is pulling back along the
composite `K ⟶ f_*K' ⟶ f_*f'_*K'' = (f' ≫ f)_*K''`. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.derivedSectionsPullback_comp_derivedSectionsPullback
    {K : CochainComplex.Plus (AbelianSheaf X.toRingedSpace.carrier)}
    {K' : CochainComplex.Plus (AbelianSheaf X'.toRingedSpace.carrier)}
    {K'' : CochainComplex.Plus (AbelianSheaf X''.toRingedSpace.carrier)}
    (φ : K ⟶ (abelianPushforward.{u, u} f.base).mapCochainComplexPlus.obj K')
    (ψ : K' ⟶ (abelianPushforward.{u, u} f'.base).mapCochainComplexPlus.obj K'') :
    Stacks.AlgebraicGeometry.Scheme.Hom.derivedSectionsPullback f φ ≫ Stacks.AlgebraicGeometry.Scheme.Hom.derivedSectionsPullback f' ψ =
      Stacks.AlgebraicGeometry.Scheme.Hom.derivedSectionsPullback (f' ≫ f)
        (φ ≫ (abelianPushforward.{u, u} f.base).mapCochainComplexPlus.map ψ) := by
  have hu := (Stacks.CategoryTheory.Functor.mapCochainComplexPlusDerivedUnit
    (abelianPushforward.{u, u} f.base)).naturality ψ
  have hc := (Stacks.AlgebraicGeometry.Scheme.Hom.derivedSectionsPushforwardIso f).inv.naturality (DerivedCategory.Plus.Q.map ψ)
  dsimp only [Functor.comp_map] at hu hc
  have e : (sectionsFunctor X.toRingedSpace.carrier ⊤).rightDerivedFunctorPlus.map
      (DerivedCategory.Plus.Q.map
        (φ ≫ (abelianPushforward.{u, u} f.base).mapCochainComplexPlus.map ψ)) =
      (sectionsFunctor X.toRingedSpace.carrier ⊤).rightDerivedFunctorPlus.map
          (DerivedCategory.Plus.Q.map φ) ≫
        (sectionsFunctor X.toRingedSpace.carrier ⊤).rightDerivedFunctorPlus.map
          (DerivedCategory.Plus.Q.map
            ((abelianPushforward.{u, u} f.base).mapCochainComplexPlus.map ψ)) := by
    rw [DerivedCategory.Plus.Q.map_comp, Functor.map_comp]
  have key : (sectionsFunctor X.toRingedSpace.carrier ⊤).rightDerivedFunctorPlus.map
        ((Stacks.CategoryTheory.Functor.mapCochainComplexPlusDerivedUnit (abelianPushforward.{u, u} f.base)).app K') ≫
      (Stacks.AlgebraicGeometry.Scheme.Hom.derivedSectionsPushforwardIso f).inv.app (DerivedCategory.Plus.Q.obj K') ≫
      (sectionsFunctor X'.toRingedSpace.carrier ⊤).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map ψ) =
      (sectionsFunctor X.toRingedSpace.carrier ⊤).rightDerivedFunctorPlus.map
          (DerivedCategory.Plus.Q.map
            ((abelianPushforward.{u, u} f.base).mapCochainComplexPlus.map ψ)) ≫
        (sectionsFunctor X.toRingedSpace.carrier ⊤).rightDerivedFunctorPlus.map
          ((Stacks.CategoryTheory.Functor.mapCochainComplexPlusDerivedUnit (abelianPushforward.{u, u} f.base)).app
            ((abelianPushforward.{u, u} f'.base).mapCochainComplexPlus.obj K'')) ≫
        (Stacks.AlgebraicGeometry.Scheme.Hom.derivedSectionsPushforwardIso f).inv.app
          (DerivedCategory.Plus.Q.obj
            ((abelianPushforward.{u, u} f'.base).mapCochainComplexPlus.obj K'')) := by
    simp only [← hc]
    simp only [← Functor.map_comp_assoc]
    simp only [← hu]
  simp only [Stacks.AlgebraicGeometry.Scheme.Hom.derivedSectionsPullback_eq]
  refine Eq.trans ?_ (whisker_eq _
    (Stacks.AlgebraicGeometry.Scheme.Hom.sections_map_derivedUnit_comp_derivedSectionsPushforwardIso_inv f' f K'').symm)
  refine Eq.trans ?_ (eq_whisker e _).symm
  simp only [Category.assoc]
  exact whisker_eq _ ((reassoc_of% key) _)

/-- Reassociation used for the degreewise components of extended complexes. -/
private lemma _root_.Stacks.AlgebraicGeometry.Scheme.Hom.comp_map_inv_comp_map_hom {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {W X : D} {P Q R T : C} (a : W ⟶ X) (b : X ⟶ F.obj P) (i : Q ≅ P) (d : P ⟶ R)
    (j : R ⟶ T) :
    (a ≫ b ≫ F.map i.inv) ≫ F.map (i.hom ≫ d ≫ j) = a ≫ (b ≫ F.map d) ≫ F.map j := by
  simp only [Functor.map_comp, Category.assoc]
  rw [← F.map_comp_assoc i.inv i.hom, Iso.inv_hom_id, F.map_id, Category.id_comp]

section DeRham

variable {S'' S' S : Scheme.{u}} (p : X ⟶ S) (p' : X' ⟶ S') (p'' : X'' ⟶ S'')
  (g : S' ⟶ S) (g' : S'' ⟶ S')

/-- **The canonical maps of de Rham complexes compose**, degreewise: along `X'' ⟶ X' ⟶ X`, the
canonical map `Ω^k_{X/S} ⟶ (f' ≫ f)_*Ω^k_{X''/S''}` of the outer square is the canonical map of
the right square followed by the direct image along `f` of the canonical map of the left one. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.deRhamAbelianPushforwardMap_comp_f (h : f ≫ p = p' ≫ g) (h' : f' ≫ p' = p'' ≫ g')
    (h'' : (f' ≫ f) ≫ p = p'' ≫ (g' ≫ g)) (k : ℕ) :
    (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamAbelianPushforwardMap f p p' g h).f k ≫
        (abelianPushforward.{u, u} f.base).map ((Stacks.AlgebraicGeometry.Scheme.Hom.deRhamAbelianPushforwardMap f' p' p'' g' h').f k) =
      (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamAbelianPushforwardMap (f' ≫ f) p p'' (g' ≫ g) h'').f k := by
  ext U x
  exact Stacks.AlgebraicGeometry.Scheme.Hom.deRhamFormsPushforwardHom_comp_apply f' f p p' p'' g g' h h' h'' k U x

/-- The degree-`k` component of the canonical map of bounded-below de Rham complexes is the
degree-`k` component of the map of complexes, read through the extension isomorphisms. -/
private lemma _root_.Stacks.AlgebraicGeometry.Scheme.Hom.deRhamAbelianPushforwardMapPlus_hom_f {X' X S' S : Scheme.{u}} (f : X' ⟶ X)
    (p : X ⟶ S) (p' : X' ⟶ S') (g : S' ⟶ S) (h : f ≫ p = p' ≫ g) (k : ℕ) :
    (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamAbelianPushforwardMapPlus f p p' g h).hom.f k =
      (HomologicalComplex.extendXIso _ ComplexShape.embeddingUpNat
        (rfl : ComplexShape.embeddingUpNat.f k = (k : ℤ))).hom ≫
        (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamAbelianPushforwardMap f p p' g h).f k ≫
        (abelianPushforward.{u, u} f.base).map
          (HomologicalComplex.extendXIso _ ComplexShape.embeddingUpNat
            (rfl : ComplexShape.embeddingUpNat.f k = (k : ℤ))).inv :=
  Stacks.HomologicalComplex.extendMap_mapHomologicalComplexExtendIso_f
    (abelianPushforward.{u, u} f.base) _ (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamAbelianPushforwardMap f p p' g h)
    ComplexShape.embeddingUpNat rfl

/-- **The canonical maps of bounded-below de Rham complexes compose**: along `X'' ⟶ X' ⟶ X`,
the canonical map `Ω^•_{X/S} ⟶ (f' ≫ f)_*Ω^•_{X''/S''}` of the outer square is the canonical
map of the right square followed by the direct image along `f` of the canonical map of the left
one. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.deRhamAbelianPushforwardMapPlus_comp (h : f ≫ p = p' ≫ g) (h' : f' ≫ p' = p'' ≫ g')
    (h'' : (f' ≫ f) ≫ p = p'' ≫ (g' ≫ g)) :
    Stacks.AlgebraicGeometry.Scheme.Hom.deRhamAbelianPushforwardMapPlus f p p' g h ≫
        (abelianPushforward.{u, u} f.base).mapCochainComplexPlus.map
          (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamAbelianPushforwardMapPlus f' p' p'' g' h') =
      Stacks.AlgebraicGeometry.Scheme.Hom.deRhamAbelianPushforwardMapPlus (f' ≫ f) p p'' (g' ≫ g) h'' := by
  apply ObjectProperty.hom_ext
  refine HomologicalComplex.hom_ext _ _ (fun i => ?_)
  by_cases hi : 0 ≤ i
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    refine (congrArg₂ (fun x y => x ≫ (abelianPushforward.{u, u} f.base).map y)
      (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamAbelianPushforwardMapPlus_hom_f f p p' g h k)
      (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamAbelianPushforwardMapPlus_hom_f f' p' p'' g' h' k)).trans
      (Eq.trans ?_ (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamAbelianPushforwardMapPlus_hom_f (f' ≫ f) p p'' (g' ≫ g) h'' k).symm)
    exact (Stacks.AlgebraicGeometry.Scheme.Hom.comp_map_inv_comp_map_hom (abelianPushforward.{u, u} f.base) _ _ _ _ _).trans
      (whisker_eq _ (eq_whisker
        (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamAbelianPushforwardMap_comp_f f' f p p' p'' g g' h h' h'' k) _))
  · refine (HomologicalComplex.isZero_extend_X _ _ _ (fun j hj => hi ?_)).eq_of_src _ _
    rw [← hj]
    exact Int.natCast_nonneg j

/-- **The pullback maps on derived global sections of the de Rham complex compose**: along
`X'' ⟶ X' ⟶ X` over `S'' ⟶ S' ⟶ S`, the pullback `RΓ(X, Ω^•_{X/S}) ⟶ RΓ(X', Ω^•_{X'/S'})` of
the right square followed by the pullback of the left square is the pullback of the composite
square. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.deRhamDerivedSectionsPullback_comp (h : f ≫ p = p' ≫ g) (h' : f' ≫ p' = p'' ≫ g')
    (h'' : (f' ≫ f) ≫ p = p'' ≫ (g' ≫ g)) :
    Stacks.AlgebraicGeometry.Scheme.Hom.deRhamDerivedSectionsPullback f p p' g h ≫ Stacks.AlgebraicGeometry.Scheme.Hom.deRhamDerivedSectionsPullback f' p' p'' g' h' =
      Stacks.AlgebraicGeometry.Scheme.Hom.deRhamDerivedSectionsPullback (f' ≫ f) p p'' (g' ≫ g) h'' := by
  rw [Stacks.AlgebraicGeometry.Scheme.Hom.deRhamDerivedSectionsPullback_eq, Stacks.AlgebraicGeometry.Scheme.Hom.deRhamDerivedSectionsPullback_eq,
    Stacks.AlgebraicGeometry.Scheme.Hom.deRhamDerivedSectionsPullback_eq]
  exact (Stacks.AlgebraicGeometry.Scheme.Hom.derivedSectionsPullback_comp_derivedSectionsPullback f' f
      (K := Stacks.AlgebraicGeometry.SheafOfModules.deRhamAbelianComplexPlus (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamAlgebras p)
        (Stacks.AlgebraicGeometry.SheafOfModules.deRhamDifferential (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamAlgebras p)))
      (K' := Stacks.AlgebraicGeometry.SheafOfModules.deRhamAbelianComplexPlus (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamAlgebras p')
        (Stacks.AlgebraicGeometry.SheafOfModules.deRhamDifferential (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamAlgebras p')))
      (K'' := Stacks.AlgebraicGeometry.SheafOfModules.deRhamAbelianComplexPlus (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamAlgebras p'')
        (Stacks.AlgebraicGeometry.SheafOfModules.deRhamDifferential (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamAlgebras p'')))
      (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamAbelianPushforwardMapPlus f p p' g h)
      (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamAbelianPushforwardMapPlus f' p' p'' g' h')).trans
    (congrArg (Stacks.AlgebraicGeometry.Scheme.Hom.derivedSectionsPullback (f' ≫ f))
      (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamAbelianPushforwardMapPlus_comp f' f p p' p'' g g' h h' h''))

/-- **Pullback in de Rham cohomology is functorial for composites of squares**: along
`X'' ⟶ X' ⟶ X` over `S'' ⟶ S' ⟶ S`, the pullback `H^i_{dR}(X/S) ⟶ H^i_{dR}(X'/S')` of the right
square followed by the pullback `H^i_{dR}(X'/S') ⟶ H^i_{dR}(X''/S'')` of the left square is the
pullback of the composite square. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.deRhamCohomologyPullback_comp (h : f ≫ p = p' ≫ g) (h' : f' ≫ p' = p'' ≫ g')
    (h'' : (f' ≫ f) ≫ p = p'' ≫ (g' ≫ g)) (i : ℤ) :
    Stacks.AlgebraicGeometry.Scheme.Hom.deRhamCohomologyPullback f p p' g h i ≫ Stacks.AlgebraicGeometry.Scheme.Hom.deRhamCohomologyPullback f' p' p'' g' h' i =
      Stacks.AlgebraicGeometry.Scheme.Hom.deRhamCohomologyPullback (f' ≫ f) p p'' (g' ≫ g) h'' i :=
  ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u} i).map_comp _ _).symm.trans
    (congrArg (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u} i).map
      (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamDerivedSectionsPullback_comp f' f p p' p'' g g' h h' h''))

end DeRham

end AlgebraicGeometry.Scheme.Hom

end
