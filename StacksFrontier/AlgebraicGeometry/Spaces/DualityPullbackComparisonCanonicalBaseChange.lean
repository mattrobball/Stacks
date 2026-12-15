module

public import StacksFrontier.AlgebraicGeometry.Spaces.DualityBaseChangeMap
public import StacksFrontier.AlgebraicGeometry.Spaces.DualityPullbackComparisonBaseChange
public import StacksFrontier.AlgebraicGeometry.Spaces.DualityPullbackComparisonCanonical
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedPullbackLocallyFree
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedPullbackTensorComp
public import StacksFrontier.CategoryTheory.Adjunction.ProjectionFormulaMapSndBaseChange
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedPullback.DerivedPullbackRightUnitor

/-!
# The map of Stacks 0E5P under Tor independent base change

For a cartesian square of quasi-compact quasi-separated algebraic spaces with `X` and `Y'` Tor
independent over `Y`, and `K ∈ D_QCoh(𝒪_Y)`, the square

```
L(g')^*(Lf^*K ⊗^L a(𝒪_Y)) ⟶ L(g')^* a(K)
          |                         |
L(f')^*Lg^*K ⊗^L a'(𝒪_{Y'}) ⟶ a'(Lg^*K)
```

commutes; the horizontal arrows are the maps of Stacks 0E5P, the right one is the base change map
of Stacks 0E5D, and the left one is Stacks 07A4 for `g'`, the identification of the two iterated
pullbacks around the square, and Stacks 0E5D at `𝒪_Y` followed by `Lg^*𝒪_Y ≅ 𝒪_{Y'}`.

## Main results

* `AlgebraicGeometry.Space.quasicoherentDualityData_projectionFormulaMap_baseChange`: the hexagon
  of Stacks 0E48 on `D_QCoh`.
* `AlgebraicGeometry.Space.quasicoherentDerivedPullbackTensorComparison_unit`: Stacks 07A4 and
  the right unitors on `D_QCoh`.
* `AlgebraicGeometry.Space.quasicoherentDerivedCompareWithPullback_baseChange`: the map of
  Stacks 0E5P commutes with Tor independent base change (Stacks 0E5R).

## References

* [Stacks Project, Tag 0E5R](https://stacks.math.columbia.edu/tag/0E5R)
* [Stacks Project, Tag 0E48](https://stacks.math.columbia.edu/tag/0E48)
-/

attribute [local instance 10000] Stacks.AlgebraicGeometry.Space.modules_abelian
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Prod

universe u

namespace Stacks.AffineProjectionFormula

variable {S : Type*} {T : Type*} {S' : Type*} {T' : Type*}
  [Category S] [Category T] [Category S'] [Category T']
  {Lf : S ⥤ T} {Rf : T ⥤ S} {Lf' : S' ⥤ T'} {Rf' : T' ⥤ S'}
  {Lg : S ⥤ S'} {Lg' : T ⥤ T'} {Lc : S ⥤ T'}
  (adjf : Lf ⊣ Rf) (adjf' : Lf' ⊣ Rf') (eg : Lg ⋙ Lf' ≅ Lc) (ef : Lf ⋙ Lg' ≅ Lc)
  (A : S ⥤ S ⥤ S) (A' : S' ⥤ S' ⥤ S') (B : T ⥤ T ⥤ T) (B' : T' ⥤ T' ⥤ T')
  (αf : Functor.uncurry.obj A ⋙ Lf ⟶ Lf.prod Lf ⋙ Functor.uncurry.obj B)
  (αf' : Functor.uncurry.obj A' ⋙ Lf' ⟶ Lf'.prod Lf' ⋙ Functor.uncurry.obj B')
  (αg : Functor.uncurry.obj A ⋙ Lg ⟶ Lg.prod Lg ⋙ Functor.uncurry.obj A')
  (αg' : Functor.uncurry.obj B ⋙ Lg' ⟶ Lg'.prod Lg' ⋙ Functor.uncurry.obj B')

/-- `adjunctionTensorMapSnd_baseChange_square` for curried bifunctors. -/
theorem adjunctionTensorMapSnd_baseChange_square_curried (H : S) (G : T)
    (hsq : TensorComparisonCompatible eg ef (Functor.uncurry.obj A) (Functor.uncurry.obj A')
      (Functor.uncurry.obj B) (Functor.uncurry.obj B') αf αf' αg αg' H (Rf.obj G)) :
    αg.app (H, Rf.obj G) ≫
        (A'.obj (Lg.obj H)).map (Stacks.CategoryTheory.BaseChange.map adjf adjf' eg ef G) ≫
          Stacks.ProjectionFormula.adjunctionTensorMapSnd adjf' (Functor.uncurry.obj A')
            (Functor.uncurry.obj B') αf' (Lg.obj H) (Lg'.obj G) =
      Lg.map (Stacks.ProjectionFormula.adjunctionTensorMapSnd adjf (Functor.uncurry.obj A)
          (Functor.uncurry.obj B) αf H G) ≫
        Stacks.CategoryTheory.BaseChange.map adjf adjf' eg ef ((B.obj (Lf.obj H)).obj G) ≫
          Rf'.map (αg'.app (Lf.obj H, G) ≫
            (B'.map (ef.hom.app H ≫ eg.inv.app H)).app (Lg'.obj G)) := by
  have h := adjunctionTensorMapSnd_baseChange_square adjf adjf' eg ef _ _ _ _ αf αf' αg αg' H G hsq
  simp only [Functor.uncurry_obj_map, Functor.prod_obj, CategoryTheory.Functor.map_id,
    NatTrans.id_app, Category.id_comp, Category.comp_id, squareCompositeIso_inv_app] at h
  exact h

end Stacks.AffineProjectionFormula

namespace CategoryTheory.ObjectProperty

/-- An equation between two composites of three morphisms of a full subcategory holds as soon
as it holds for the underlying morphisms. -/
lemma _root_.Stacks.CategoryTheory.ObjectProperty.comp₃_eq_comp₃_of_hom {C : Type*} [Category C] {P : ObjectProperty C}
    {X₁ X₂ X₃ X₄ Y₂ Y₃ : P.FullSubcategory} (a : X₁ ⟶ X₂) (b : X₂ ⟶ X₃) (c : X₃ ⟶ X₄)
    (d : X₁ ⟶ Y₂) (e : Y₂ ⟶ Y₃) (f : Y₃ ⟶ X₄)
    {c' : X₃.obj ⟶ X₄.obj} {d' : X₁.obj ⟶ Y₂.obj} {f' : Y₃.obj ⟶ X₄.obj} (hc : c.hom = c')
    (hd : d.hom = d') (hf : f.hom = f')
    (h : a.hom ≫ b.hom ≫ c' = d' ≫ e.hom ≫ f') : a ≫ b ≫ c = d ≫ e ≫ f := by
  subst hc hd hf
  exact P.hom_ext h

end CategoryTheory.ObjectProperty

namespace CategoryTheory.NatTrans

/-- Naturality of a comparison `F(T(K₂, K₁)) ⟶ T'(F K₂, F K₁)` in its first variable, for
the exchanged uncurried bifunctors. -/
lemma _root_.Stacks.CategoryTheory.NatTrans.swap_uncurry_naturality_fst {C D : Type*} [Category C] [Category D] {T : C ⥤ C ⥤ C}
    {T' : D ⥤ D ⥤ D} {F : C ⥤ D}
    (α : (CategoryTheory.Prod.swap C C ⋙ Functor.uncurry.obj T) ⋙ F ⟶
      F.prod F ⋙ (CategoryTheory.Prod.swap D D ⋙ Functor.uncurry.obj T'))
    (K : C) {L L' : C} (φ : L ⟶ L') :
    α.app (L, K) ≫ (T'.obj (F.obj K)).map (F.map φ) =
      F.map ((T.obj K).map φ) ≫ α.app (L', K) := by
  simpa only [Functor.comp_map, Functor.uncurry_obj_map, Prod.swap_map, Functor.prod_map,
    CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, Functor.comp_obj,
    Prod.swap_obj, Functor.prod_obj] using
    (α.naturality ((φ, 𝟙 K) : ((L, K) : C × C) ⟶ (L', K))).symm

end CategoryTheory.NatTrans

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  (hZ : B.Contains (⊤_ Scheme.{u}))

/-! ### The hexagon of Stacks 0E48 on `D_QCoh` -/

section Hexagon

variable {X Y X' Y' : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'}
  {g' : X' ⟶ X} (sq : IsPullback g' f' f g)
  (hXqc : Stacks.AlgebraicGeometry.Space.IsQuasiCompactSpace B S hS X.obj) (hXqs : Stacks.AlgebraicGeometry.Space.IsAbsolutelyQuasiSeparated B S hS hZ X.obj)
  (hYqs : Stacks.AlgebraicGeometry.Space.IsAbsolutelyQuasiSeparated B S hS hZ Y.obj)
  (hY'qc : Stacks.AlgebraicGeometry.Space.IsQuasiCompactSpace B S hS Y'.obj) (hY'qs : Stacks.AlgebraicGeometry.Space.IsAbsolutelyQuasiSeparated B S hS hZ Y'.obj)

/-- **The hexagon of Stacks 0E48 on `D_QCoh`** for the projection formula maps of the data of
Stacks 0E5P along `f` and `f'` and the base change map of the square. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.quasicoherentDualityData_projectionFormulaMap_baseChange
    (E : Stacks.AlgebraicGeometry.Space.QuasicoherentDerivedCategory.{u, u} B S hS X.obj X.property)
    (K : Stacks.AlgebraicGeometry.Space.QuasicoherentDerivedCategory.{u, u} B S hS Y.obj Y.property) :
    (Stacks.AlgebraicGeometry.Space.quasicoherentDerivedPullbackTensorComparison g).app
          ((Stacks.AlgebraicGeometry.Space.quasicoherentDualityData hZ f hXqc hXqs hYqs).pushforward.obj E, K) ≫
        ((Stacks.AlgebraicGeometry.Space.quasicoherentDerivedTensor B S hS Y').obj
            ((Stacks.AlgebraicGeometry.Space.quasicoherentDerivedModulePullback g).obj K)).map
          ((Stacks.AlgebraicGeometry.Space.squareBaseChange hZ sq hXqc hXqs hYqs hY'qc hY'qs).app E) ≫
          (Stacks.AlgebraicGeometry.Space.quasicoherentDualityData hZ f' (Stacks.AlgebraicGeometry.Space.isQuasiCompactSpace_of_isPullback hZ sq hXqc hYqs hY'qc)
            (Stacks.AlgebraicGeometry.Space.isAbsolutelyQuasiSeparated_of_isPullback hZ sq hXqs hY'qs) hY'qs).projectionFormulaMap
            ((Stacks.AlgebraicGeometry.Space.quasicoherentDerivedModulePullback g').obj E)
            ((Stacks.AlgebraicGeometry.Space.quasicoherentDerivedModulePullback g).obj K) =
      (Stacks.AlgebraicGeometry.Space.quasicoherentDerivedModulePullback g).map
          ((Stacks.AlgebraicGeometry.Space.quasicoherentDualityData hZ f hXqc hXqs hYqs).projectionFormulaMap E K) ≫
        (Stacks.AlgebraicGeometry.Space.squareBaseChange hZ sq hXqc hXqs hYqs hY'qc hY'qs).app
          (((Stacks.AlgebraicGeometry.Space.quasicoherentDerivedTensor B S hS X).obj
            ((Stacks.AlgebraicGeometry.Space.quasicoherentDerivedModulePullback f).obj K)).obj E) ≫
          (Stacks.AlgebraicGeometry.Space.quasicoherentDualityData hZ f' (Stacks.AlgebraicGeometry.Space.isQuasiCompactSpace_of_isPullback hZ sq hXqc hYqs hY'qc)
            (Stacks.AlgebraicGeometry.Space.isAbsolutelyQuasiSeparated_of_isPullback hZ sq hXqs hY'qs) hY'qs).pushforward.map
            ((Stacks.AlgebraicGeometry.Space.quasicoherentDerivedPullbackTensorComparison g').app
                (E, (Stacks.AlgebraicGeometry.Space.quasicoherentDerivedModulePullback f).obj K) ≫
              ((Stacks.AlgebraicGeometry.Space.quasicoherentDerivedTensor B S hS X').map
                (ObjectProperty.homMk
                  ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackSquareIso B S hS f g f' g' sq.w).hom.app K.obj ≫
                    (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso B S hS f' g).inv.app K.obj) :
                  (Stacks.AlgebraicGeometry.Space.quasicoherentDerivedModulePullback g').obj
                      ((Stacks.AlgebraicGeometry.Space.quasicoherentDerivedModulePullback f).obj K) ⟶
                    (Stacks.AlgebraicGeometry.Space.quasicoherentDerivedModulePullback f').obj
                      ((Stacks.AlgebraicGeometry.Space.quasicoherentDerivedModulePullback g).obj K))).app
                ((Stacks.AlgebraicGeometry.Space.quasicoherentDerivedModulePullback g').obj E)) := by
  have h := Stacks.AffineProjectionFormula.adjunctionTensorMapSnd_baseChange_square_curried
    (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModuleAdjunction B S hS f) (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModuleAdjunction B S hS f')
    (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso B S hS f' g)
    (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackSquareIso B S hS f g f' g' sq.w)
    (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedTensor B S hS Y) (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedTensor B S hS Y')
    (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedTensor B S hS X) (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedTensor B S hS X')
    (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso f).hom (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso f').hom
    (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso g).hom (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso g').hom
    K.obj E.obj
    (Stacks.AlgebraicGeometry.Space.tensorComparisonCompatible_smallEtaleDerivedPullbackTensorIso f g f' g' sq.w K.obj _)
  have hf : ((Stacks.AlgebraicGeometry.Space.quasicoherentDualityData hZ f'
      (Stacks.AlgebraicGeometry.Space.isQuasiCompactSpace_of_isPullback hZ sq hXqc hYqs hY'qc)
            (Stacks.AlgebraicGeometry.Space.isAbsolutelyQuasiSeparated_of_isPullback hZ sq hXqs hY'qs) hY'qs).pushforward.map
      ((Stacks.AlgebraicGeometry.Space.quasicoherentDerivedPullbackTensorComparison g').app
          (E, (Stacks.AlgebraicGeometry.Space.quasicoherentDerivedModulePullback f).obj K) ≫
        ((Stacks.AlgebraicGeometry.Space.quasicoherentDerivedTensor B S hS X').map
          (ObjectProperty.homMk
                  ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackSquareIso B S hS f g f' g' sq.w).hom.app K.obj ≫
                    (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso B S hS f' g).inv.app K.obj) :
                  (Stacks.AlgebraicGeometry.Space.quasicoherentDerivedModulePullback g').obj
                      ((Stacks.AlgebraicGeometry.Space.quasicoherentDerivedModulePullback f).obj K) ⟶
                    (Stacks.AlgebraicGeometry.Space.quasicoherentDerivedModulePullback f').obj
                      ((Stacks.AlgebraicGeometry.Space.quasicoherentDerivedModulePullback g).obj K))).app
          ((Stacks.AlgebraicGeometry.Space.quasicoherentDerivedModulePullback g').obj E))).hom =
      (Stacks.AlgebraicGeometry.Space.derivedModulePushforward B S hS f').map
        (((Stacks.AlgebraicGeometry.Space.quasicoherentDerivedPullbackTensorComparison g').app
          (E, (Stacks.AlgebraicGeometry.Space.quasicoherentDerivedModulePullback f).obj K)).hom ≫
            ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedTensor B S hS X').map
              ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackSquareIso B S hS f g f' g' sq.w).hom.app K.obj ≫
                (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso B S hS f' g).inv.app K.obj)).app
              ((Stacks.AlgebraicGeometry.Space.quasicoherentDerivedModulePullback g').obj E).obj) :=
    rfl
  exact Stacks.CategoryTheory.ObjectProperty.comp₃_eq_comp₃_of_hom _ _ _ _ _ _
    (Stacks.AlgebraicGeometry.Space.quasicoherentPullbackComparisonData_projectionFormulaMap_hom f' _ _ _ _)
    (congrArg (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullback B S hS g).map
      (Stacks.AlgebraicGeometry.Space.quasicoherentPullbackComparisonData_projectionFormulaMap_hom f _ _ E K)) hf h

omit hZ in
/-- **Stacks 07A4 and the right unitors on `D_QCoh`**: `Lg^*(K ⊗^L 𝒪_Y) ⟶ Lg^*K ⊗^L Lg^*𝒪_Y`,
followed by `Lg^*𝒪_Y ≅ 𝒪_{Y'}` and the unit law, is `Lg^*` of the unit law. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.quasicoherentDerivedPullbackTensorComparison_unit
    (K : Stacks.AlgebraicGeometry.Space.QuasicoherentDerivedCategory.{u, u} B S hS Y.obj Y.property) :
    (Stacks.AlgebraicGeometry.Space.quasicoherentDerivedPullbackTensorComparison g).app (Stacks.AlgebraicGeometry.Space.derivedStructureSheaf B S hS Y.obj
        Y.property, K) ≫
        ((Stacks.AlgebraicGeometry.Space.quasicoherentDerivedTensor B S hS Y').obj
            ((Stacks.AlgebraicGeometry.Space.quasicoherentDerivedModulePullback g).obj K)).map
          (ObjectProperty.homMk
            (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackUnitIso (B := B) (S := S) (hS := hS) g).hom :
            (Stacks.AlgebraicGeometry.Space.quasicoherentDerivedModulePullback g).obj
                (Stacks.AlgebraicGeometry.Space.derivedStructureSheaf B S hS Y.obj Y.property) ⟶
              Stacks.AlgebraicGeometry.Space.derivedStructureSheaf B S hS Y'.obj Y'.property) ≫
          (Stacks.AlgebraicGeometry.Space.quasicoherentDerivedTensorRightUnitor B S hS Y').hom.app
            ((Stacks.AlgebraicGeometry.Space.quasicoherentDerivedModulePullback g).obj K) =
      (Stacks.AlgebraicGeometry.Space.quasicoherentDerivedModulePullback g).map
        ((Stacks.AlgebraicGeometry.Space.quasicoherentDerivedTensorRightUnitor B S hS Y).hom.app K) :=
  ObjectProperty.hom_ext _
    (Stacks.Cohomology.DerivedPullbackOfToposHom.derivedPullbackTensorIso_hom_app_unit
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS g) (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedTensorProduct B S hS Y')
      (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedTensorProduct B S hS Y) K.obj)

end Hexagon

/-! ### Stacks 0E5R -/

section CompareWithPullback

variable {X Y X' Y' : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'}
  {g' : X' ⟶ X} (sq : IsPullback g' f' f g)
  (hXqc : Stacks.AlgebraicGeometry.Space.IsQuasiCompactSpace B S hS X.obj) (hXqs : Stacks.AlgebraicGeometry.Space.IsAbsolutelyQuasiSeparated B S hS hZ X.obj)
  (hYqs : Stacks.AlgebraicGeometry.Space.IsAbsolutelyQuasiSeparated B S hS hZ Y.obj)
  (hY'qc : Stacks.AlgebraicGeometry.Space.IsQuasiCompactSpace B S hS Y'.obj) (hY'qs : Stacks.AlgebraicGeometry.Space.IsAbsolutelyQuasiSeparated B S hS hZ Y'.obj)
  (hTor : Stacks.AlgebraicGeometry.Space.TorIndependent X.property Y'.property Y.property f.hom g.hom)

include hTor in
/-- For a cartesian square of quasi-compact quasi-separated algebraic spaces
with `X` and `Y'` Tor independent over `Y` and `K ∈ D_QCoh(𝒪_Y)`, the square

`L(g')^*(Lf^*K ⊗^L a(𝒪_Y)) ⟶ L(g')^*a(K) ⟶ a'(Lg^*K)` (`L(g')^*` of Stacks 0E5P, then the base
change map of Stacks 0E5D)

equals `L(g')^*(Lf^*K ⊗^L a(𝒪_Y)) ⟶ L(g')^*Lf^*K ⊗^L L(g')^*a(𝒪_Y) ⟶ L(f')^*Lg^*K ⊗^L a'(𝒪_{Y'})
⟶ a'(Lg^*K)`: Stacks 07A4 for `g'`, the identification of the two iterated pullbacks around the
square and Stacks 0E5D at `𝒪_Y` followed by `a'(Lg^*𝒪_Y ≅ 𝒪_{Y'})`, then Stacks 0E5P for `f'`. -/
@[stacks 0E5R]
theorem _root_.Stacks.AlgebraicGeometry.Space.quasicoherentDerivedCompareWithPullback_baseChange
    (K : Stacks.AlgebraicGeometry.Space.QuasicoherentDerivedCategory.{u, u} B S hS Y.obj Y.property) :
    (Stacks.AlgebraicGeometry.Space.quasicoherentDerivedModulePullback g').map
          ((Stacks.AlgebraicGeometry.Space.quasicoherentDerivedCompareWithPullback hZ f hXqc hXqs hYqs).app K) ≫
        (Stacks.AlgebraicGeometry.Space.quasicoherentDerivedRightAdjointBaseChangeMap hZ sq hXqc hXqs hYqs hY'qc hY'qs
          hTor).app K =
      (Stacks.AlgebraicGeometry.Space.quasicoherentDerivedPullbackTensorComparison g').app
          ((Stacks.AlgebraicGeometry.Space.quasicoherentDerivedRightAdjoint hZ f hXqc hXqs hYqs).obj
            (Stacks.AlgebraicGeometry.Space.derivedStructureSheaf B S hS Y.obj Y.property),
                (Stacks.AlgebraicGeometry.Space.quasicoherentDerivedModulePullback f).obj K) ≫
        ((Stacks.AlgebraicGeometry.Space.quasicoherentDerivedTensor B S hS X').map
            (ObjectProperty.homMk
              ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackSquareIso B S hS f g f' g' sq.w).hom.app K.obj ≫
                (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso B S hS f' g).inv.app K.obj) :
              (Stacks.AlgebraicGeometry.Space.quasicoherentDerivedModulePullback g').obj
                  ((Stacks.AlgebraicGeometry.Space.quasicoherentDerivedModulePullback f).obj K) ⟶
                (Stacks.AlgebraicGeometry.Space.quasicoherentDerivedModulePullback f').obj
                  ((Stacks.AlgebraicGeometry.Space.quasicoherentDerivedModulePullback g).obj K))).app
            ((Stacks.AlgebraicGeometry.Space.quasicoherentDerivedModulePullback g').obj
              ((Stacks.AlgebraicGeometry.Space.quasicoherentDerivedRightAdjoint hZ f hXqc hXqs hYqs).obj
                (Stacks.AlgebraicGeometry.Space.derivedStructureSheaf B S hS Y.obj Y.property))) ≫
          ((Stacks.AlgebraicGeometry.Space.quasicoherentDerivedTensor B S hS X').obj ((Stacks.AlgebraicGeometry.Space.quasicoherentDerivedModulePullback f').obj
              ((Stacks.AlgebraicGeometry.Space.quasicoherentDerivedModulePullback g).obj K))).map
            ((Stacks.AlgebraicGeometry.Space.quasicoherentDerivedRightAdjointBaseChangeMap hZ sq hXqc hXqs hYqs hY'qc hY'qs
                hTor).app (Stacks.AlgebraicGeometry.Space.derivedStructureSheaf B S hS Y.obj Y.property) ≫
              (Stacks.AlgebraicGeometry.Space.quasicoherentDerivedRightAdjoint hZ f'
                (Stacks.AlgebraicGeometry.Space.isQuasiCompactSpace_of_isPullback hZ sq hXqc hYqs hY'qc)
                (Stacks.AlgebraicGeometry.Space.isAbsolutelyQuasiSeparated_of_isPullback hZ sq hXqs hY'qs) hY'qs).map
                (ObjectProperty.homMk
                  (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackUnitIso (B := B) (S := S) (hS := hS) g).hom :
                  (Stacks.AlgebraicGeometry.Space.quasicoherentDerivedModulePullback g).obj
                      (Stacks.AlgebraicGeometry.Space.derivedStructureSheaf B S hS Y.obj Y.property) ⟶
                    Stacks.AlgebraicGeometry.Space.derivedStructureSheaf B S hS Y'.obj Y'.property)) ≫
            (Stacks.AlgebraicGeometry.Space.quasicoherentDerivedCompareWithPullback hZ f'
              (Stacks.AlgebraicGeometry.Space.isQuasiCompactSpace_of_isPullback hZ sq hXqc hYqs hY'qc)
              (Stacks.AlgebraicGeometry.Space.isAbsolutelyQuasiSeparated_of_isPullback hZ sq hXqs hY'qs) hY'qs).app
              ((Stacks.AlgebraicGeometry.Space.quasicoherentDerivedModulePullback g).obj K) :=
  have := Stacks.AlgebraicGeometry.Space.isIso_squareBaseChange hZ sq hXqc hXqs hYqs hY'qc hY'qs hTor
  have hX'qc := Stacks.AlgebraicGeometry.Space.isQuasiCompactSpace_of_isPullback hZ sq hXqc hYqs hY'qc
  have hX'qs := Stacks.AlgebraicGeometry.Space.isAbsolutelyQuasiSeparated_of_isPullback hZ sq hXqs hY'qs
  Stacks.CategoryTheory.Adjunction.comparison_baseChange_unit
    (Stacks.AlgebraicGeometry.Space.quasicoherentDualityAdjunction hZ f hXqc hXqs hYqs)
    (Stacks.AlgebraicGeometry.Space.quasicoherentDualityAdjunction hZ f' hX'qc hX'qs hY'qs)
    (Stacks.AlgebraicGeometry.Space.quasicoherentDualityData hZ f hXqc hXqs hYqs).projectionFormulaMap
    (Stacks.AlgebraicGeometry.Space.quasicoherentDualityData hZ f' hX'qc hX'qs hY'qs).projectionFormulaMap
    (fun φ K => (Stacks.AlgebraicGeometry.Space.quasicoherentDualityData hZ f' hX'qc hX'qs hY'qs)
        |>.projectionFormulaMap_naturality_right φ K)
    (Stacks.AlgebraicGeometry.Space.quasicoherentDerivedCompareWithPullbackTensor hZ f hXqc hXqs hYqs)
    ((Stacks.AlgebraicGeometry.Space.quasicoherentDualityData hZ f hXqc hXqs hYqs).map_compareWithPullbackTensor_comp_counit
      (Stacks.AlgebraicGeometry.Space.quasicoherentDualityAdjunction hZ f hXqc hXqs hYqs))
    (Stacks.AlgebraicGeometry.Space.quasicoherentDerivedCompareWithPullbackTensor hZ f' hX'qc hX'qs hY'qs)
    ((Stacks.AlgebraicGeometry.Space.quasicoherentDualityData hZ f' hX'qc hX'qs hY'qs)
        |>.map_compareWithPullbackTensor_comp_counit
      (Stacks.AlgebraicGeometry.Space.quasicoherentDualityAdjunction hZ f' hX'qc hX'qs hY'qs))
    (Stacks.AlgebraicGeometry.Space.quasicoherentDerivedModulePullback g) (Stacks.AlgebraicGeometry.Space.quasicoherentDerivedModulePullback g')
    (fun E => (Stacks.AlgebraicGeometry.Space.squareBaseChange hZ sq hXqc hXqs hYqs hY'qc hY'qs).app E)
    (fun φ => (Stacks.AlgebraicGeometry.Space.squareBaseChange hZ sq hXqc hXqs hYqs hY'qc hY'qs).naturality φ)
    (fun L => (Stacks.AlgebraicGeometry.Space.quasicoherentDerivedRightAdjointBaseChangeMap hZ sq hXqc hXqs hYqs hY'qc hY'qs
      hTor).app L)
    (Stacks.AlgebraicGeometry.Space.quasicoherentDerivedRightAdjointBaseChangeMap_trace hZ sq hXqc hXqs hYqs hY'qc hY'qs hTor)
    (fun K => (ObjectProperty.homMk
              ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackSquareIso B S hS f g f' g' sq.w).hom.app K.obj ≫
                (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso B S hS f' g).inv.app K.obj) :
              (Stacks.AlgebraicGeometry.Space.quasicoherentDerivedModulePullback g').obj
                  ((Stacks.AlgebraicGeometry.Space.quasicoherentDerivedModulePullback f).obj K) ⟶
                (Stacks.AlgebraicGeometry.Space.quasicoherentDerivedModulePullback f').obj
                  ((Stacks.AlgebraicGeometry.Space.quasicoherentDerivedModulePullback g).obj K)))
    (fun K L => (Stacks.AlgebraicGeometry.Space.quasicoherentDerivedPullbackTensorComparison g).app (L, K))
    (fun K _ _ φ => Stacks.CategoryTheory.NatTrans.swap_uncurry_naturality_fst
      (Stacks.AlgebraicGeometry.Space.quasicoherentDerivedPullbackTensorComparison g) K φ)
    (fun M N => (Stacks.AlgebraicGeometry.Space.quasicoherentDerivedPullbackTensorComparison g').app (N, M))
    (Stacks.AlgebraicGeometry.Space.quasicoherentDualityData_projectionFormulaMap_baseChange hZ sq hXqc hXqs hYqs hY'qc hY'qs)
    (Stacks.AlgebraicGeometry.Space.derivedStructureSheaf B S hS Y.obj Y.property) (Stacks.AlgebraicGeometry.Space.derivedStructureSheaf B S hS Y'.obj
        Y'.property)
    (ObjectProperty.homMk
      (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackUnitIso (B := B) (S := S) (hS := hS) g).hom :
      (Stacks.AlgebraicGeometry.Space.quasicoherentDerivedModulePullback g).obj (Stacks.AlgebraicGeometry.Space.derivedStructureSheaf B S hS Y.obj Y.property) ⟶
        Stacks.AlgebraicGeometry.Space.derivedStructureSheaf B S hS Y'.obj Y'.property)
    (Stacks.AlgebraicGeometry.Space.quasicoherentDerivedTensorRightUnitor B S hS Y).hom
    (Stacks.AlgebraicGeometry.Space.quasicoherentDerivedTensorRightUnitor B S hS Y').hom
    Stacks.AlgebraicGeometry.Space.quasicoherentDerivedPullbackTensorComparison_unit
    (fun φ => (Stacks.AlgebraicGeometry.Space.quasicoherentDerivedRightAdjointBaseChangeMap hZ sq hXqc hXqs hYqs hY'qc hY'qs
      hTor).naturality φ)
    (fun K _ _ φ => (Stacks.AlgebraicGeometry.Space.quasicoherentDualityData hZ f' hX'qc hX'qs hY'qs)
        |>.compareWithPullbackTensor_naturality_right
      (Stacks.AlgebraicGeometry.Space.quasicoherentDualityAdjunction hZ f' hX'qc hX'qs hY'qs) K φ)
    K

end CompareWithPullback

end AlgebraicGeometry.Space

end
