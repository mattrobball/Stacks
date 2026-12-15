module

public import StacksFrontier.AlgebraicGeometry.Descent.FrobeniusColimitTransfer

/-!
# Full faithfulness of `colim_F Vect(Y) ⥤ colim_F Vect(X)`

Let `p` be a prime and `f : X ⟶ Y` a morphism of schemes in characteristic `p`, with `Y`
quasi-compact and quasi-separated and `f` proper and surjective with geometrically connected
fibres. This file proves that the functor `colim_F Vect(Y) ⥤ colim_F Vect(X)` induced by pullback
along `f` (`AlgebraicGeometry.frobeniusColimitVectModelPullback`) is fully faithful: this is the
first half of Stacks Tag 0EXH, whose second half describes the essential image.

## Main results

* `AlgebraicGeometry.Scheme.Modules.pullbackComm_comp_pullbackComp`: the coherence between the
  commutation `b^* ⋙ f^* ≅ f^* ⋙ a^*` along `a ≫ f = f ≫ b` and the comparisons `pullbackComp`.
* `AlgebraicGeometry.homTransfer_endoConj`: read through single pullbacks
  (`AlgebraicGeometry.homTransfer`), the functor acts on morphisms by restriction along `f`.
* `AlgebraicGeometry.exists_endoRaise_eq_of_pullback_map_eq` and
  `AlgebraicGeometry.exists_endoConj_eq_endoRaise`: injectivity and surjectivity at a level, from
  `AlgebraicGeometry.exists_twistIter_eq_of_homRes_eq_of_compactSpace` and
  `AlgebraicGeometry.exists_homRes_eq_twistIter_of_qcqs`.
* `AlgebraicGeometry.frobeniusColimitVectModelPullback_map_bijective` and
  `AlgebraicGeometry.frobeniusColimitVectModelPullback_full_faithful`: **the functor is fully
  faithful.**

## Implementation notes

The hypothesis of finite presentation in Stacks Tag 0EXH is not needed for this half.

## References

* [Stacks Project, Tag 0EXH](https://stacks.math.columbia.edu/tag/0EXH)
-/

namespace Stacks
@[expose] public noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite Stacks.Frobenius

universe u

namespace AlgebraicGeometry
open scoped _root_.AlgebraicGeometry

namespace Scheme.Modules
open scoped _root_.AlgebraicGeometry.Scheme _root_.AlgebraicGeometry.Scheme.Modules

/-- **Pullback along a morphism commuting with two endomorphisms, against composition.** For
`f : X ⟶ Y` with `a ≫ f = f ≫ b`, the comparison `b^* ⋙ f^* ≅ f^* ⋙ a^*` followed by the
comparisons for `f ≫ K = L` is the comparison for `f ≫ b ≫ K = a ≫ L`. -/
lemma pullbackComm_comp_pullbackComp {X Y Z : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ Y) (a : X ⟶ X) (b : Y ⟶ Y)
    (hab : a ≫ f = f ≫ b) (K : Y ⟶ Z) (L : X ⟶ Z) (hL : f ≫ K = L)
    (hL' : f ≫ b ≫ K = a ≫ L) (M : Z.Modules) :
    ((AlgebraicGeometry.Scheme.Modules.pullbackComp f b).hom ≫ (AlgebraicGeometry.Scheme.Modules.pullbackCongr hab.symm).hom ≫ (AlgebraicGeometry.Scheme.Modules.pullbackComp a f).inv).app
        ((AlgebraicGeometry.Scheme.Modules.pullback K).obj M) ≫
      (AlgebraicGeometry.Scheme.Modules.pullback a).map ((AlgebraicGeometry.Scheme.Modules.pullbackComp f K).hom.app M ≫ (AlgebraicGeometry.Scheme.Modules.pullbackCongr hL).hom.app M) ≫
        (AlgebraicGeometry.Scheme.Modules.pullbackComp a L).hom.app M =
      (AlgebraicGeometry.Scheme.Modules.pullback f).map ((AlgebraicGeometry.Scheme.Modules.pullbackComp b K).hom.app M) ≫ (AlgebraicGeometry.Scheme.Modules.pullbackComp f (b ≫ K)).hom.app M ≫
        (AlgebraicGeometry.Scheme.Modules.pullbackCongr hL').hom.app M := by
  let LN : AlgebraicGeometry.Scheme.Modules.pullback K ⋙ AlgebraicGeometry.Scheme.Modules.pullback b ⋙ AlgebraicGeometry.Scheme.Modules.pullback f ⟶ AlgebraicGeometry.Scheme.Modules.pullback (a ≫ L) :=
    Functor.whiskerLeft (AlgebraicGeometry.Scheme.Modules.pullback K)
        ((AlgebraicGeometry.Scheme.Modules.pullbackComp f b).hom ≫ (AlgebraicGeometry.Scheme.Modules.pullbackCongr hab.symm).hom ≫ (AlgebraicGeometry.Scheme.Modules.pullbackComp a f).inv) ≫
      Functor.whiskerRight ((AlgebraicGeometry.Scheme.Modules.pullbackComp f K).hom ≫ (AlgebraicGeometry.Scheme.Modules.pullbackCongr hL).hom) (AlgebraicGeometry.Scheme.Modules.pullback a) ≫
        (AlgebraicGeometry.Scheme.Modules.pullbackComp a L).hom
  let RN : AlgebraicGeometry.Scheme.Modules.pullback K ⋙ AlgebraicGeometry.Scheme.Modules.pullback b ⋙ AlgebraicGeometry.Scheme.Modules.pullback f ⟶ AlgebraicGeometry.Scheme.Modules.pullback (a ≫ L) :=
    Functor.whiskerRight (AlgebraicGeometry.Scheme.Modules.pullbackComp b K).hom (AlgebraicGeometry.Scheme.Modules.pullback f) ≫ (AlgebraicGeometry.Scheme.Modules.pullbackComp f (b ≫ K)).hom ≫
      (AlgebraicGeometry.Scheme.Modules.pullbackCongr hL').hom
  let Θ : AlgebraicGeometry.Scheme.Modules.pullback (f ≫ b ≫ K) ⟶ AlgebraicGeometry.Scheme.Modules.pullback K ⋙ AlgebraicGeometry.Scheme.Modules.pullback b ⋙ AlgebraicGeometry.Scheme.Modules.pullback f :=
    (AlgebraicGeometry.Scheme.Modules.pullbackComp f (b ≫ K)).inv ≫ Functor.whiskerRight (AlgebraicGeometry.Scheme.Modules.pullbackComp b K).inv (AlgebraicGeometry.Scheme.Modules.pullback f)
  have : IsIso Θ := by
    dsimp only [Θ]
    infer_instance
  have : Epi Θ := IsIso.epi_of_iso Θ
  have hR : IsCanonical (Θ ≫ RN) := by
    have : Θ ≫ RN = (AlgebraicGeometry.Scheme.Modules.pullbackCongr hL').hom := by
      simp only [Θ, RN, Category.assoc]
      rw [← Functor.whiskerRight_comp_assoc, Iso.inv_hom_id, Functor.whiskerRight_id',
        Category.id_comp, Iso.inv_hom_id_assoc]
    exact this ▸ isCanonical_pullbackCongr hL'
  have hB : IsCanonical ((AlgebraicGeometry.Scheme.Modules.pullbackComp (a ≫ f) K).inv ≫
      Functor.whiskerLeft (AlgebraicGeometry.Scheme.Modules.pullback K) (AlgebraicGeometry.Scheme.Modules.pullbackComp a f).inv ≫ (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (AlgebraicGeometry.Scheme.Modules.pullbackComp f K).hom (AlgebraicGeometry.Scheme.Modules.pullback a) ≫
          (AlgebraicGeometry.Scheme.Modules.pullbackComp a (f ≫ K)).hom) := by
    refine isCanonical_of_comp_eq_id (Category.assoc a f K).symm (isCanonical_assoc a f K) ?_
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    simp [← Functor.whiskerLeft_comp_assoc, ← Functor.whiskerRight_comp_assoc]
  have hL₁ : IsCanonical (Θ ≫ LN) := by
    have h := isCanonical_comp (isCanonical_assoc f b K)
      (isCanonical_comp (isCanonical_whiskerLeft (isCanonical_pullbackCongr hab.symm) K)
        (isCanonical_comp hB (isCanonical_whiskerRight (isCanonical_pullbackCongr hL) a)))
    convert h using 1
    ext M'
    simp only [Θ, LN, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp, Category.assoc,
      Iso.hom_inv_id_app_assoc, Functor.map_comp]
  simpa [LN, RN] using NatTrans.congr_app ((cancel_epi Θ).mp (hL₁.ext hR)) M

end Scheme.Modules

/-! ### The two sides of the functor in terms of single pullbacks -/

section Sides

variable {X Y : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ Y) (p : ℕ) [Fact p.Prime] (hX : IsInCharacteristic X p)
  (hY : IsInCharacteristic Y p)

/-- `E ≅ 𝟙^*E` for a vector bundle on `Y`. -/
def vectIsoY (E : (AlgebraicGeometry.Scheme.Vect Y)) : E.obj ≅ (AlgebraicGeometry.Scheme.Modules.pullback (𝟙 Y)).obj E.obj :=
  ((AlgebraicGeometry.Scheme.Modules.pullbackId Y).app E.obj).symm

/-- `f^* (F_Y^j)^* ≅ (F_X^j ≫ f)^*`, the comparison for `f ≫ (𝟙_Y)_j = f_j`. -/
def frobPullbackComp (j : ℕ) :
    AlgebraicGeometry.Scheme.Modules.pullback (frobPow p hY (𝟙 Y) j) ⋙ AlgebraicGeometry.Scheme.Modules.pullback f ≅
      AlgebraicGeometry.Scheme.Modules.pullback (frobPow p hY f j) :=
  AlgebraicGeometry.Scheme.Modules.pullbackComp f _ ≪≫
    AlgebraicGeometry.Scheme.Modules.pullbackCongr (comp_frobPow f (Category.comp_id f) j)

/-- `(f^*E) ≅ f^*E` for a vector bundle on `Y`, through `E ≅ 𝟙^*E`. -/
def vectIsoX (E : (AlgebraicGeometry.Scheme.Vect Y)) :
    ((Scheme.Vect.pullback f).obj E).obj ≅ (AlgebraicGeometry.Scheme.Modules.pullback f).obj E.obj :=
  (AlgebraicGeometry.Scheme.Modules.pullback f).mapIso (vectIsoY E) ≪≫ (frobPullbackComp f p hY 0).app E.obj

/-- The underlying morphism of the Frobenius comparison of vector bundles is the comparison of
`AlgebraicGeometry.frobeniusModulesPullbackIso`. -/
private lemma frobeniusVectPullbackIso_hom_app_hom' (M : (AlgebraicGeometry.Scheme.Vect Y)) :
    ((frobeniusVectPullbackIso f p hX hY).hom.app M).hom =
      (frobeniusModulesPullbackIso f p hX hY).hom.app M.obj :=
  rfl

/-- The underlying morphism of a Frobenius pullback of a morphism of vector bundles. -/
private lemma frobeniusPullback_map_hom' {M N : (AlgebraicGeometry.Scheme.Vect X)} (φ : M ⟶ N) :
    ((frobeniusPullback X p hX).map φ).hom =
      (AlgebraicGeometry.Scheme.Modules.pullback (absoluteFrobenius X p hX)).map φ.hom :=
  rfl

/-- One step of `AlgebraicGeometry.frobIso`, on the underlying morphism. -/
private lemma frobIso_succ_hom {T : AlgebraicGeometry.Scheme.{u}} (hT : IsInCharacteristic T p) (H : T ⟶ Y)
    {P : (AlgebraicGeometry.Scheme.Vect T)} {M : Y.Modules} (e : P.obj ≅ (AlgebraicGeometry.Scheme.Modules.pullback H).obj M) (j : ℕ) :
    (frobIso p hY hT H e (j + 1)).hom =
      (AlgebraicGeometry.Scheme.Modules.pullback (frobOf p hY (frobPow p hY H j))).map (frobIso p hY hT H e j).hom ≫
        (AlgebraicGeometry.Scheme.Modules.pullbackComp (frobOf p hY (frobPow p hY H j))
          (frobPow p hY H j)).hom.app M :=
  rfl

/-- `AlgebraicGeometry.frobPullbackComp` at a successor, written with the spellings of
`AlgebraicGeometry.Scheme.Modules.pullbackComm_comp_pullbackComp`. The two sides are compared
as isomorphisms, never under `NatTrans.app`. -/
private lemma frobPullbackComp_succ_hom_app (E : (AlgebraicGeometry.Scheme.Vect Y)) (j : ℕ) :
    (frobPullbackComp f p hY (j + 1)).hom.app E.obj =
      (AlgebraicGeometry.Scheme.Modules.pullbackComp f
          (absoluteFrobenius Y p hY ≫ frobPow p hY (𝟙 Y) j)).hom.app E.obj ≫
        (AlgebraicGeometry.Scheme.Modules.pullbackCongr (f := f ≫ absoluteFrobenius Y p hY ≫ frobPow p hY (𝟙 Y) j)
          (g := absoluteFrobenius X p hX ≫ frobPow p hY f j)
          (comp_frobPow f (Category.comp_id f) (j + 1))).hom.app E.obj :=
  (congrArg (fun e : AlgebraicGeometry.Scheme.Modules.pullback (frobPow p hY (𝟙 Y) (j + 1)) ⋙
      AlgebraicGeometry.Scheme.Modules.pullback f ≅ AlgebraicGeometry.Scheme.Modules.pullback (frobPow p hY f (j + 1)) ↦
        e.hom.app E.obj)
    (rfl : frobPullbackComp f p hY (j + 1) =
      AlgebraicGeometry.Scheme.Modules.pullbackComp f (absoluteFrobenius Y p hY ≫ frobPow p hY (𝟙 Y) j) ≪≫
        AlgebraicGeometry.Scheme.Modules.pullbackCongr (comp_frobPow f (Category.comp_id f) (j + 1)))).trans
    (NatTrans.comp_app _ _ _)

/-- The inductive step of `AlgebraicGeometry.endoIterCommIso_hom_frobIso`. -/
private lemma endoIterCommIso_hom_frobIso_succ (E : (AlgebraicGeometry.Scheme.Vect Y)) (j : ℕ)
    (ih :
      (CategoryTheory.endoIterCommIso (Scheme.Vect.pullback f) (frobeniusVectPullbackIso f p hX hY) j E).hom.hom ≫
        (frobIso p hY hX f (vectIsoX f p hY E) j).hom =
      (AlgebraicGeometry.Scheme.Modules.pullback f).map (frobIso p hY hY (𝟙 Y) (vectIsoY E) j).hom ≫
        (frobPullbackComp f p hY j).hom.app E.obj) :
    (CategoryTheory.endoIterCommIso (Scheme.Vect.pullback f) (frobeniusVectPullbackIso f p hX hY) (j + 1)
        E).hom.hom ≫
      (frobIso p hY hX f (vectIsoX f p hY E) (j + 1)).hom =
    (AlgebraicGeometry.Scheme.Modules.pullback f).map (frobIso p hY hY (𝟙 Y) (vectIsoY E) (j + 1)).hom ≫
      (frobPullbackComp f p hY (j + 1)).hom.app E.obj := by
  -- The kernel must never compare two spellings of a `Scheme.Modules.pullbackCongr` under
  -- `NatTrans.app`: it would evaluate the `eqToHom`, i.e. try to decide the Frobenius
  -- naturality square by computation. So the comparisons are unfolded by rewriting with their
  -- equation lemmas, and `pullbackComm_comp_pullbackComp` is used at the spelling of
  -- `frobeniusModulesPullbackIso` (`absoluteFrobenius X p hX`, `absoluteFrobenius Y p hY`).
  have hK := Scheme.Modules.pullbackComm_comp_pullbackComp f (absoluteFrobenius X p hX)
    (absoluteFrobenius Y p hY) (absoluteFrobenius_naturality f p hX hY) (frobPow p hY (𝟙 Y) j)
    (frobPow p hY f j) (comp_frobPow f (Category.comp_id f) j)
    (comp_frobPow f (Category.comp_id f) (j + 1)) E.obj
  have hn := ((AlgebraicGeometry.Scheme.Modules.pullbackComp f (absoluteFrobenius Y p hY)).hom ≫
    (AlgebraicGeometry.Scheme.Modules.pullbackCongr (absoluteFrobenius_naturality f p hX hY).symm).hom ≫
      (AlgebraicGeometry.Scheme.Modules.pullbackComp (absoluteFrobenius X p hX) f).inv).naturality
        (frobIso p hY hY (𝟙 Y) (vectIsoY E) j).hom
  rw [Functor.comp_map, Functor.comp_map] at hn
  rw [frobPullbackComp, Iso.trans_hom, NatTrans.comp_app] at ih
  rw [frobPullbackComp_succ_hom_app f p hX hY E j, CategoryTheory.endoIterCommIso_succ, Iso.trans_hom,
    ObjectProperty.FullSubcategory.comp_hom, Iso.app_hom, Functor.mapIso_hom,
    frobeniusVectPullbackIso_hom_app_hom', frobeniusPullback_map_hom', frobeniusModulesPullbackIso,
    Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, frobIso_succ_hom, frobIso_succ_hom]
  calc _ = ((AlgebraicGeometry.Scheme.Modules.pullbackComp f (absoluteFrobenius Y p hY)).hom ≫
          (AlgebraicGeometry.Scheme.Modules.pullbackCongr (absoluteFrobenius_naturality f p hX hY).symm).hom ≫
            (AlgebraicGeometry.Scheme.Modules.pullbackComp (absoluteFrobenius X p hX) f).inv).app
              (((CategoryTheory.Functor.endoIter (frobeniusPullback Y p hY) j)).obj E).obj ≫
        (AlgebraicGeometry.Scheme.Modules.pullback (absoluteFrobenius X p hX)).map
          (CategoryTheory.endoIterCommIso (Scheme.Vect.pullback f) (frobeniusVectPullbackIso f p hX hY) j
            E).hom.hom ≫
        (AlgebraicGeometry.Scheme.Modules.pullback (absoluteFrobenius X p hX)).map
          (frobIso p hY hX f (vectIsoX f p hY E) j).hom ≫
        (AlgebraicGeometry.Scheme.Modules.pullbackComp (frobOf p hY (frobPow p hY f j))
          (frobPow p hY f j)).hom.app E.obj := (Category.assoc _ _ _).trans rfl
    _ = ((AlgebraicGeometry.Scheme.Modules.pullbackComp f (absoluteFrobenius Y p hY)).hom ≫
          (AlgebraicGeometry.Scheme.Modules.pullbackCongr (absoluteFrobenius_naturality f p hX hY).symm).hom ≫
            (AlgebraicGeometry.Scheme.Modules.pullbackComp (absoluteFrobenius X p hX) f).inv).app
              (((CategoryTheory.Functor.endoIter (frobeniusPullback Y p hY) j)).obj E).obj ≫
        (AlgebraicGeometry.Scheme.Modules.pullback (absoluteFrobenius X p hX)).map
          ((CategoryTheory.endoIterCommIso (Scheme.Vect.pullback f) (frobeniusVectPullbackIso f p hX hY) j
            E).hom.hom ≫ (frobIso p hY hX f (vectIsoX f p hY E) j).hom) ≫
        (AlgebraicGeometry.Scheme.Modules.pullbackComp (frobOf p hY (frobPow p hY f j))
          (frobPow p hY f j)).hom.app E.obj :=
        congrArg (((AlgebraicGeometry.Scheme.Modules.pullbackComp f (absoluteFrobenius Y p hY)).hom ≫
            (AlgebraicGeometry.Scheme.Modules.pullbackCongr (absoluteFrobenius_naturality f p hX hY).symm).hom ≫
              (AlgebraicGeometry.Scheme.Modules.pullbackComp (absoluteFrobenius X p hX) f).inv).app
                (((CategoryTheory.Functor.endoIter (frobeniusPullback Y p hY) j)).obj E).obj ≫ ·)
          (Functor.map_comp_assoc _ _ _ _).symm
    _ = ((AlgebraicGeometry.Scheme.Modules.pullbackComp f (absoluteFrobenius Y p hY)).hom ≫
          (AlgebraicGeometry.Scheme.Modules.pullbackCongr (absoluteFrobenius_naturality f p hX hY).symm).hom ≫
            (AlgebraicGeometry.Scheme.Modules.pullbackComp (absoluteFrobenius X p hX) f).inv).app
              (((CategoryTheory.Functor.endoIter (frobeniusPullback Y p hY) j)).obj E).obj ≫
        (AlgebraicGeometry.Scheme.Modules.pullback (absoluteFrobenius X p hX)).map
          ((AlgebraicGeometry.Scheme.Modules.pullback f).map (frobIso p hY hY (𝟙 Y) (vectIsoY E) j).hom ≫
            (AlgebraicGeometry.Scheme.Modules.pullbackComp f (frobPow p hY (𝟙 Y) j)).hom.app E.obj ≫
              (AlgebraicGeometry.Scheme.Modules.pullbackCongr (comp_frobPow f (Category.comp_id f) j)).hom.app
                E.obj) ≫
        (AlgebraicGeometry.Scheme.Modules.pullbackComp (frobOf p hY (frobPow p hY f j))
          (frobPow p hY f j)).hom.app E.obj :=
        congrArg (fun t ↦ ((AlgebraicGeometry.Scheme.Modules.pullbackComp f (absoluteFrobenius Y p hY)).hom ≫
            (AlgebraicGeometry.Scheme.Modules.pullbackCongr (absoluteFrobenius_naturality f p hX hY).symm).hom ≫
              (AlgebraicGeometry.Scheme.Modules.pullbackComp (absoluteFrobenius X p hX) f).inv).app
                (((CategoryTheory.Functor.endoIter (frobeniusPullback Y p hY) j)).obj E).obj ≫
          (AlgebraicGeometry.Scheme.Modules.pullback (absoluteFrobenius X p hX)).map t ≫
          (AlgebraicGeometry.Scheme.Modules.pullbackComp (frobOf p hY (frobPow p hY f j))
            (frobPow p hY f j)).hom.app E.obj) ih
    _ = ((AlgebraicGeometry.Scheme.Modules.pullbackComp f (absoluteFrobenius Y p hY)).hom ≫
          (AlgebraicGeometry.Scheme.Modules.pullbackCongr (absoluteFrobenius_naturality f p hX hY).symm).hom ≫
            (AlgebraicGeometry.Scheme.Modules.pullbackComp (absoluteFrobenius X p hX) f).inv).app
              (((CategoryTheory.Functor.endoIter (frobeniusPullback Y p hY) j)).obj E).obj ≫
        (AlgebraicGeometry.Scheme.Modules.pullback (absoluteFrobenius X p hX)).map
          ((AlgebraicGeometry.Scheme.Modules.pullback f).map (frobIso p hY hY (𝟙 Y) (vectIsoY E) j).hom) ≫
        (AlgebraicGeometry.Scheme.Modules.pullback (absoluteFrobenius X p hX)).map
          ((AlgebraicGeometry.Scheme.Modules.pullbackComp f (frobPow p hY (𝟙 Y) j)).hom.app E.obj ≫
            (AlgebraicGeometry.Scheme.Modules.pullbackCongr (comp_frobPow f (Category.comp_id f) j)).hom.app
              E.obj) ≫
        (AlgebraicGeometry.Scheme.Modules.pullbackComp (frobOf p hY (frobPow p hY f j))
          (frobPow p hY f j)).hom.app E.obj :=
        congrArg (((AlgebraicGeometry.Scheme.Modules.pullbackComp f (absoluteFrobenius Y p hY)).hom ≫
            (AlgebraicGeometry.Scheme.Modules.pullbackCongr (absoluteFrobenius_naturality f p hX hY).symm).hom ≫
              (AlgebraicGeometry.Scheme.Modules.pullbackComp (absoluteFrobenius X p hX) f).inv).app
                (((CategoryTheory.Functor.endoIter (frobeniusPullback Y p hY) j)).obj E).obj ≫ ·)
          (Functor.map_comp_assoc _ _ _ _)
    _ = (AlgebraicGeometry.Scheme.Modules.pullback f).map ((AlgebraicGeometry.Scheme.Modules.pullback (absoluteFrobenius Y p hY)).map
          (frobIso p hY hY (𝟙 Y) (vectIsoY E) j).hom) ≫
        ((AlgebraicGeometry.Scheme.Modules.pullbackComp f (absoluteFrobenius Y p hY)).hom ≫
          (AlgebraicGeometry.Scheme.Modules.pullbackCongr (absoluteFrobenius_naturality f p hX hY).symm).hom ≫
            (AlgebraicGeometry.Scheme.Modules.pullbackComp (absoluteFrobenius X p hX) f).inv).app
              ((AlgebraicGeometry.Scheme.Modules.pullback (frobPow p hY (𝟙 Y) j)).obj E.obj) ≫
        (AlgebraicGeometry.Scheme.Modules.pullback (absoluteFrobenius X p hX)).map
          ((AlgebraicGeometry.Scheme.Modules.pullbackComp f (frobPow p hY (𝟙 Y) j)).hom.app E.obj ≫
            (AlgebraicGeometry.Scheme.Modules.pullbackCongr (comp_frobPow f (Category.comp_id f) j)).hom.app
              E.obj) ≫
        (AlgebraicGeometry.Scheme.Modules.pullbackComp (frobOf p hY (frobPow p hY f j))
          (frobPow p hY f j)).hom.app E.obj := ((reassoc_of% hn) _).symm
    _ = (AlgebraicGeometry.Scheme.Modules.pullback f).map ((AlgebraicGeometry.Scheme.Modules.pullback (absoluteFrobenius Y p hY)).map
          (frobIso p hY hY (𝟙 Y) (vectIsoY E) j).hom) ≫
        (AlgebraicGeometry.Scheme.Modules.pullback f).map ((AlgebraicGeometry.Scheme.Modules.pullbackComp (absoluteFrobenius Y p hY)
          (frobPow p hY (𝟙 Y) j)).hom.app E.obj) ≫
        (AlgebraicGeometry.Scheme.Modules.pullbackComp f
          (absoluteFrobenius Y p hY ≫ frobPow p hY (𝟙 Y) j)).hom.app E.obj ≫
        (AlgebraicGeometry.Scheme.Modules.pullbackCongr (f := f ≫ absoluteFrobenius Y p hY ≫ frobPow p hY (𝟙 Y) j)
          (g := absoluteFrobenius X p hX ≫ frobPow p hY f j)
          (comp_frobPow f (Category.comp_id f) (j + 1))).hom.app E.obj :=
        congrArg ((AlgebraicGeometry.Scheme.Modules.pullback f).map
          ((AlgebraicGeometry.Scheme.Modules.pullback (absoluteFrobenius Y p hY)).map
            (frobIso p hY hY (𝟙 Y) (vectIsoY E) j).hom) ≫ ·) hK
    _ = _ := (Functor.map_comp_assoc _ _ _ _).symm.trans rfl

/-- **The iterated commutation of `f^*` with the Frobenius is the canonical comparison.** -/
lemma endoIterCommIso_hom_frobIso (E : (AlgebraicGeometry.Scheme.Vect Y)) : ∀ j,
    (CategoryTheory.endoIterCommIso (Scheme.Vect.pullback f) (frobeniusVectPullbackIso f p hX hY) j E).hom.hom ≫
      (frobIso p hY hX f (vectIsoX f p hY E) j).hom =
    (AlgebraicGeometry.Scheme.Modules.pullback f).map (frobIso p hY hY (𝟙 Y) (vectIsoY E) j).hom ≫
      (frobPullbackComp f p hY j).hom.app E.obj := by
  intro j
  induction j with
  | zero => exact Category.id_comp _
  | succ j ih => exact endoIterCommIso_hom_frobIso_succ f p hX hY E j ih

/-- Conjugations by two factorizations of the same isomorphisms agree. -/
lemma conj_eq_of_comp_eq {C : Type*} [Category C] {A₁ A₂ B₁ B₂ D₁ D₂ : C} (a₁ : A₁ ≅ B₁)
    (b₁ : B₁ ≅ D₁) (c₁ : A₁ ≅ D₁) (h₁ : a₁.hom ≫ b₁.hom = c₁.hom) (a₂ : A₂ ≅ B₂) (b₂ : B₂ ≅ D₂)
    (c₂ : A₂ ≅ D₂) (h₂ : a₂.hom ≫ b₂.hom = c₂.hom) (φ : A₁ ⟶ A₂) :
    b₁.inv ≫ (a₁.inv ≫ φ ≫ a₂.hom) ≫ b₂.hom = c₁.inv ≫ φ ≫ c₂.hom := by
  have e₁ : a₁ ≪≫ b₁ = c₁ := Iso.ext h₁
  have e₂ : a₂ ≪≫ b₂ = c₂ := Iso.ext h₂
  subst e₁ e₂
  simp

/-- Restriction along `f` of a transferred morphism. -/
lemma homRes_homTransfer (j : ℕ) {E G : (AlgebraicGeometry.Scheme.Vect Y)}
    (φ : ((CategoryTheory.Functor.endoIter (frobeniusPullback Y p hY) j)).obj E ⟶
      ((CategoryTheory.Functor.endoIter (frobeniusPullback Y p hY) j)).obj G) :
    homRes f (comp_frobPow f (Category.comp_id f) j)
        (homTransfer p hY hY (𝟙 Y) (vectIsoY E) (vectIsoY G) j φ) =
      ((AlgebraicGeometry.Scheme.Modules.pullback f).mapIso (frobIso p hY hY (𝟙 Y) (vectIsoY E) j) ≪≫
          (frobPullbackComp f p hY j).app E.obj).inv ≫ (AlgebraicGeometry.Scheme.Modules.pullback f).map φ.hom ≫
        ((AlgebraicGeometry.Scheme.Modules.pullback f).mapIso (frobIso p hY hY (𝟙 Y) (vectIsoY G) j) ≪≫
          (frobPullbackComp f p hY j).app G.obj).hom := by
  simp only [homRes, homTransfer, frobPullbackComp, Iso.trans_hom, Iso.trans_inv, Iso.app_hom,
    Iso.app_inv, NatTrans.comp_app, Functor.mapIso_hom, Functor.mapIso_inv, Functor.map_comp,
    Category.assoc]

/-- **The functor on morphisms, read through single pullbacks, is restriction along `f`.** -/
lemma homTransfer_endoConj (j : ℕ) {E G : (AlgebraicGeometry.Scheme.Vect Y)}
    (φ : ((CategoryTheory.Functor.endoIter (frobeniusPullback Y p hY) j)).obj E ⟶
      ((CategoryTheory.Functor.endoIter (frobeniusPullback Y p hY) j)).obj G) :
    homTransfer p hY hX f (vectIsoX f p hY E) (vectIsoX f p hY G) j
        (CategoryTheory.endoConj (Scheme.Vect.pullback f) (frobeniusVectPullbackIso f p hX hY)
          ((Scheme.Vect.pullback f).map φ)) =
      homRes f (comp_frobPow f (Category.comp_id f) j)
        (homTransfer p hY hY (𝟙 Y) (vectIsoY E) (vectIsoY G) j φ) := by
  refine (conj_eq_of_comp_eq
    ((ObjectProperty.ι _).mapIso
      (CategoryTheory.endoIterCommIso (Scheme.Vect.pullback f) (frobeniusVectPullbackIso f p hX hY) j E))
    (frobIso p hY hX f (vectIsoX f p hY E) j)
    ((AlgebraicGeometry.Scheme.Modules.pullback f).mapIso (frobIso p hY hY (𝟙 Y) (vectIsoY E) j) ≪≫
      (frobPullbackComp f p hY j).app E.obj) (endoIterCommIso_hom_frobIso f p hX hY E j)
    ((ObjectProperty.ι _).mapIso
      (CategoryTheory.endoIterCommIso (Scheme.Vect.pullback f) (frobeniusVectPullbackIso f p hX hY) j G))
    (frobIso p hY hX f (vectIsoX f p hY G) j)
    ((AlgebraicGeometry.Scheme.Modules.pullback f).mapIso (frobIso p hY hY (𝟙 Y) (vectIsoY G) j) ≪≫
      (frobPullbackComp f p hY j).app G.obj) (endoIterCommIso_hom_frobIso f p hX hY G j)
    ((AlgebraicGeometry.Scheme.Modules.pullback f).map φ.hom)).trans (homRes_homTransfer f p hY j φ).symm

end Sides

/-! ### Transport along the identity is injective -/

/-- Transport along the identity, from `HomAt K A B` to `HomAt K' A B` for `𝟙 T ≫ K = K'`, is
injective. -/
lemma homRes_one_injective {Y T : AlgebraicGeometry.Scheme.{u}} {K K' : T ⟶ Y} (h : 𝟙 T ≫ K = K') {A B : Y.Modules} :
    Function.Injective (homRes (𝟙 T) h : HomAt K A B → HomAt K' A B) := by
  intro x y hxy
  have h2 : 𝟙 T ≫ K' = K := by rw [← h, Category.id_comp, Category.id_comp]
  have := congrArg (homRes (𝟙 T) h2) hxy
  rwa [homRes_one_one, homRes_one_one, homRes_one, homRes_one] at this

/-- Restriction along `u` with `u ≫ K = K'` is restriction along `u` to `HomAt (u ≫ K) A B`
followed by transport along the identity to `HomAt K' A B`. -/
lemma homRes_eq_homRes_one_homRes {Y T T' : AlgebraicGeometry.Scheme.{u}} (u : T' ⟶ T) {K : T ⟶ Y} {K' : T' ⟶ Y}
    (hu : u ≫ K = K') {A B : Y.Modules} (φ : HomAt K A B) :
    homRes u hu φ = homRes (𝟙 T') (by rw [Category.id_comp, hu]) (homRes u rfl φ) := by
  rw [homRes_homRes]
  exact homRes_congr (Category.id_comp u).symm _ _ φ

/-! ### Injectivity and surjectivity at a level -/

section Level

variable {X Y : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ Y) (p : ℕ) [Fact p.Prime] (hX : IsInCharacteristic X p)
  (hY : IsInCharacteristic Y p)

/-- **Injectivity at a level**: morphisms of vector bundles on `Y` with equal pullbacks to `X`
become equal after a Frobenius twist, for `f` surjective and `Y` quasi-compact. -/
theorem exists_endoRaise_eq_of_pullback_map_eq [CompactSpace Y] [AlgebraicGeometry.Surjective f] (J : ℕ)
    {E G : (AlgebraicGeometry.Scheme.Vect Y)} (a b : ((CategoryTheory.Functor.endoIter (frobeniusPullback Y p hY) J)).obj E ⟶
      ((CategoryTheory.Functor.endoIter (frobeniusPullback Y p hY) J)).obj G)
    (h : (Scheme.Vect.pullback f).map a = (Scheme.Vect.pullback f).map b) :
    ∃ m, CategoryTheory.endoRaise a m = CategoryTheory.endoRaise b m := by
  have hX : IsInCharacteristic X p := isInCharacteristic_of_hom f p hY
  have hres := (homTransfer_endoConj f p hX hY J a).symm.trans
    ((congrArg (fun t ↦ homTransfer p hY hX f (vectIsoX f p hY E) (vectIsoX f p hY G) J
      (CategoryTheory.endoConj (Scheme.Vect.pullback f) (frobeniusVectPullbackIso f p hX hY) t)) h).trans
      (homTransfer_endoConj f p hX hY J b))
  have hres' : homRes f rfl (homTransfer p hY hY (𝟙 Y) (vectIsoY E) (vectIsoY G) J a) =
      homRes f rfl (homTransfer p hY hY (𝟙 Y) (vectIsoY E) (vectIsoY G) J b) :=
    homRes_one_injective _ ((homRes_eq_homRes_one_homRes f _ _).symm.trans
      (hres.trans (homRes_eq_homRes_one_homRes f _ _)))
  obtain ⟨m, hm⟩ := exists_twistIter_eq_of_homRes_eq_of_compactSpace (p := p) (hY := hY)
    (frobPow p hY (𝟙 Y) J) f
    ((hasLocalDecomp_of_isFiniteLocallyFree E.obj E.property).frobPow J)
    ((hasLocalDecomp_of_isFiniteLocallyFree G.obj G.property).frobPow J) _ _ hres'
  refine ⟨m, homTransfer_injective (hY := hY) hY (𝟙 Y) (vectIsoY E) (vectIsoY G) (J + m) ?_⟩
  exact (homTransfer_endoRaise hY (𝟙 Y) _ _ J a m).trans
    ((congrArg (homRes (𝟙 Y) _) hm).trans (homTransfer_endoRaise hY (𝟙 Y) _ _ J b m).symm)

/-- **Surjectivity at a level**: a morphism between Frobenius pullbacks of pullbacks to `X` of
vector bundles on `Y` comes from `Y` after a Frobenius twist, for `Y` quasi-compact and
quasi-separated and `f` proper and surjective with geometrically connected fibres. -/
theorem exists_endoConj_eq_endoRaise [CompactSpace Y] [QuasiSeparatedSpace Y] [AlgebraicGeometry.IsProper f]
    [AlgebraicGeometry.Surjective f] [AlgebraicGeometry.GeometricallyConnected f] (J : ℕ) {E G : (AlgebraicGeometry.Scheme.Vect Y)}
    (χ : ((CategoryTheory.Functor.endoIter (frobeniusPullback X p hX) J)).obj ((Scheme.Vect.pullback f).obj E) ⟶
      ((CategoryTheory.Functor.endoIter (frobeniusPullback X p hX) J)).obj ((Scheme.Vect.pullback f).obj G)) :
    ∃ L, ∃ a : ((CategoryTheory.Functor.endoIter (frobeniusPullback Y p hY) (J + L))).obj E ⟶
        ((CategoryTheory.Functor.endoIter (frobeniusPullback Y p hY) (J + L))).obj G,
      CategoryTheory.endoConj (Scheme.Vect.pullback f) (frobeniusVectPullbackIso f p hX hY)
        ((Scheme.Vect.pullback f).map a) = CategoryTheory.endoRaise χ L := by
  let c := homTransfer p hY hX f (vectIsoX f p hY E) (vectIsoX f p hY G) J χ
  have h0 : 𝟙 X ≫ frobPow p hY f J = f ≫ frobPow p hY (𝟙 Y) J := by
    rw [Category.id_comp, comp_frobPow f (Category.comp_id f) J]
  obtain ⟨L, t, ht⟩ := exists_homRes_eq_twistIter_of_qcqs (p := p) (hY := hY)
    (frobPow p hY (𝟙 Y) J) f
    ((hasLocalDecomp_of_isFiniteLocallyFree E.obj E.property).frobPow J)
    ((hasLocalDecomp_of_isFiniteLocallyFree G.obj G.property).frobPow J) (homRes (𝟙 X) h0 c)
  have h2 : 𝟙 Y ≫ frobPow p hY (frobPow p hY (𝟙 Y) J) L = frobPow p hY (𝟙 Y) (J + L) := by
    rw [Category.id_comp, frobPow_add]
  have h3 : 𝟙 X ≫ frobPow p hY (f ≫ frobPow p hY (𝟙 Y) J) L = frobPow p hY f (J + L) := by
    rw [Category.id_comp, ← comp_frobPow f rfl L, ← comp_frobPow f (Category.comp_id f) (J + L),
      ← frobPow_add]
  obtain ⟨a, ha⟩ := homTransfer_surjective (hY := hY) hY (𝟙 Y) (vectIsoY E) (vectIsoY G) (J + L)
    (homRes (𝟙 Y) h2 t)
  refine ⟨L, a, homTransfer_injective (hY := hY) hX f (vectIsoX f p hY E) (vectIsoX f p hY G)
    (J + L) ?_⟩
  calc homTransfer p hY hX f (vectIsoX f p hY E) (vectIsoX f p hY G) (J + L)
        (CategoryTheory.endoConj (Scheme.Vect.pullback f) (frobeniusVectPullbackIso f p hX hY)
          ((Scheme.Vect.pullback f).map a))
      = homRes f (comp_frobPow f (Category.comp_id f) (J + L)) (homRes (𝟙 Y) h2 t) :=
        (homTransfer_endoConj f p hX hY (J + L) a).trans (congrArg _ ha)
    _ = homRes (𝟙 X) h3 (homRes f (comp_frobPow f rfl L) t) :=
        homRes_homRes_eq_of_comp (𝟙 Y) f f (𝟙 X) (by rw [Category.comp_id, Category.id_comp])
          h2 _ _ h3 t
    _ = homRes (𝟙 X) h3 (homRes (𝟙 X) (comp_frobPow (𝟙 X) h0 L) (twistIter p hY L c)) :=
        congrArg (homRes (𝟙 X) h3) (ht.trans (homRes_twistIter (𝟙 X) h0 L c).symm)
    _ = _ := (homRes_one_one _ _ _).trans
        (homTransfer_endoRaise hX f (vectIsoX f p hY E) (vectIsoX f p hY G) J χ L).symm

/-- The functor sends the morphism presented at level `k` by `a` to the one presented by the
conjugate of the pullback of `a`. -/
private lemma frobeniusColimitVectModelPullback_map_of [CompactSpace Y] (n k : ℕ) {E G : (AlgebraicGeometry.Scheme.Vect Y)}
    (a : ((CategoryTheory.Functor.endoIter (frobeniusPullback Y p hY) (n + k))).obj E ⟶
      ((CategoryTheory.Functor.endoIter (frobeniusPullback Y p hY) (n + k))).obj G) :
    (frobeniusColimitVectModelPullback f p hX hY).map
        (CategoryTheory.EndoColim.Hom.of (A := (⟨E, n⟩ : frobeniusColimitVectModel Y p hY)) (B := ⟨G, n⟩) k a) =
      CategoryTheory.EndoColim.Hom.of
        (A := (⟨(Scheme.Vect.pullback f).obj E, n⟩ : frobeniusColimitVectModel X p hX))
        (B := ⟨(Scheme.Vect.pullback f).obj G, n⟩) k
        (CategoryTheory.endoConj (Scheme.Vect.pullback f) (frobeniusVectPullbackIso f p hX hY)
          ((Scheme.Vect.pullback f).map a)) :=
  rfl

/-- Injectivity on the Hom-sets between objects at one and the same stage. -/
theorem frobeniusColimitVectModelPullback_map_injective_stage [CompactSpace Y] [AlgebraicGeometry.Surjective f]
    (n : ℕ) (E G : (AlgebraicGeometry.Scheme.Vect Y)) :
    Function.Injective (fun u : (⟨E, n⟩ : frobeniusColimitVectModel Y p hY) ⟶ ⟨G, n⟩ ↦
      (frobeniusColimitVectModelPullback f p hX hY).map u) := by
  intro u v huv
  obtain ⟨k, a, rfl⟩ := CategoryTheory.EndoColim.Hom.exists_of u
  obtain ⟨l, b, rfl⟩ := CategoryTheory.EndoColim.Hom.exists_of v
  have h0 := ((frobeniusColimitVectModelPullback_map_of f p hX hY n k a).symm.trans huv).trans
    (frobeniusColimitVectModelPullback_map_of f p hX hY n l b)
  obtain ⟨j, i, hji, hab⟩ := (CategoryTheory.EndoColim.Hom.of_eq_of_iff _ _).mp h0
  have hji' : k + j = l + i := hji
  have hk : n + k + j = n + (l + i) := by omega
  have hl : n + l + i = n + (l + i) := by omega
  let a' : ((CategoryTheory.Functor.endoIter (frobeniusPullback Y p hY) (n + (l + i)))).obj E ⟶
      ((CategoryTheory.Functor.endoIter (frobeniusPullback Y p hY) (n + (l + i)))).obj G :=
    CategoryTheory.endoHomCast hk hk (CategoryTheory.endoRaise a j)
  let b' : ((CategoryTheory.Functor.endoIter (frobeniusPullback Y p hY) (n + (l + i)))).obj E ⟶
      ((CategoryTheory.Functor.endoIter (frobeniusPullback Y p hY) (n + (l + i)))).obj G :=
    CategoryTheory.endoHomCast hl hl (CategoryTheory.endoRaise b i)
  have hG : (Scheme.Vect.pullback f).map a' = (Scheme.Vect.pullback f).map b' :=
    CategoryTheory.endoConj_injective (G := Scheme.Vect.pullback f) (e := frobeniusVectPullbackIso f p hX hY)
      ((CategoryTheory.endoConj_map_endoHomCast _ _ _).trans
        ((congrArg (CategoryTheory.endoHomCast _ _) (CategoryTheory.endoConj_map_endoRaise a j)).trans (hab.trans
          ((congrArg (CategoryTheory.endoHomCast _ _) (CategoryTheory.endoConj_map_endoRaise b i)).symm.trans
            (CategoryTheory.endoConj_map_endoHomCast _ _ _).symm))))
  obtain ⟨m, hm⟩ := exists_endoRaise_eq_of_pullback_map_eq f p hY (n + (l + i)) a' b' hG
  have e1 : (CategoryTheory.EndoColim.Hom.of (A := (⟨E, n⟩ : frobeniusColimitVectModel Y p hY))
      (B := ⟨G, n⟩) k a) = CategoryTheory.EndoColim.Hom.of (l + i) a' :=
    CategoryTheory.EndoColim.Hom.of_eq_of a a' j 0 (by omega)
      (CategoryTheory.endoHomCast_endoHomCast hk hk _ _ (CategoryTheory.endoRaise a j)).symm
  have e2 : (CategoryTheory.EndoColim.Hom.of (A := (⟨E, n⟩ : frobeniusColimitVectModel Y p hY))
      (B := ⟨G, n⟩) (l + i) a') = CategoryTheory.EndoColim.Hom.of (l + i) b' :=
    CategoryTheory.EndoColim.Hom.of_eq_of (A := (⟨E, n⟩ : frobeniusColimitVectModel Y p hY)) (B := ⟨G, n⟩)
      a' b' m m rfl (congrArg (CategoryTheory.endoHomCast _ _) hm)
  exact e1.trans (e2.trans (CategoryTheory.EndoColim.Hom.of_raise l b i))

/-- Surjectivity on the Hom-sets between objects at one and the same stage. -/
theorem frobeniusColimitVectModelPullback_map_surjective_stage [CompactSpace Y]
    [QuasiSeparatedSpace Y] [AlgebraicGeometry.IsProper f] [AlgebraicGeometry.Surjective f] [AlgebraicGeometry.GeometricallyConnected f]
    (n : ℕ) (E G : (AlgebraicGeometry.Scheme.Vect Y)) :
    Function.Surjective (fun u : (⟨E, n⟩ : frobeniusColimitVectModel Y p hY) ⟶ ⟨G, n⟩ ↦
      (frobeniusColimitVectModelPullback f p hX hY).map u) := by
  intro w
  obtain ⟨k, χ, rfl⟩ := CategoryTheory.EndoColim.Hom.exists_of w
  obtain ⟨L, a, ha⟩ := exists_endoConj_eq_endoRaise f p hX hY (n + k) χ
  have hc : n + k + L = n + (k + L) := by omega
  refine ⟨CategoryTheory.EndoColim.Hom.of (k + L) (CategoryTheory.endoHomCast hc hc a),
    (frobeniusColimitVectModelPullback_map_of f p hX hY n (k + L) _).trans ?_⟩
  exact (congrArg (CategoryTheory.EndoColim.Hom.of (k + L)) ((CategoryTheory.endoConj_map_endoHomCast _ _ a).trans
    (congrArg (CategoryTheory.endoHomCast _ _) ha))).trans (CategoryTheory.EndoColim.Hom.of_raise k χ L)

/-- **The functor `colim_F Vect(Y) ⥤ colim_F Vect(X)` is bijective on all Hom-sets** for
`Y` quasi-compact and quasi-separated and `f` proper and surjective with geometrically connected
fibres. -/
theorem frobeniusColimitVectModelPullback_map_bijective [CompactSpace Y] [QuasiSeparatedSpace Y]
    [AlgebraicGeometry.IsProper f] [AlgebraicGeometry.Surjective f] [AlgebraicGeometry.GeometricallyConnected f]
    (A B : frobeniusColimitVectModel Y p hY) :
    Function.Bijective (fun u : A ⟶ B ↦ (frobeniusColimitVectModelPullback f p hX hY).map u) :=
  CategoryTheory.EndoColim.bijective_desc_map _ (fun n E G ↦
    ⟨frobeniusColimitVectModelPullback_map_injective_stage f p hX hY n E G,
      frobeniusColimitVectModelPullback_map_surjective_stage f p hX hY n E G⟩) A B

/-- **Stacks Tag 0EXH, part (1).** Let `p` be a prime and `f : X ⟶ Y` a morphism of schemes in
characteristic `p`, with `Y` quasi-compact and quasi-separated and `f` proper and surjective with
geometrically connected fibres. Then the functor `colim_F Vect(Y) ⥤ colim_F Vect(X)` induced by
pullback along `f` is fully faithful. -/
theorem frobeniusColimitVectModelPullback_full_faithful [CompactSpace Y] [QuasiSeparatedSpace Y]
    [AlgebraicGeometry.IsProper f] [AlgebraicGeometry.Surjective f] [AlgebraicGeometry.GeometricallyConnected f] :
    (frobeniusColimitVectModelPullback f p hX hY).Full ∧
      (frobeniusColimitVectModelPullback f p hX hY).Faithful :=
  ⟨⟨fun {A B} ↦ (frobeniusColimitVectModelPullback_map_bijective f p hX hY A B).2⟩,
    ⟨fun {A B} ↦ (frobeniusColimitVectModelPullback_map_bijective f p hX hY A B).1⟩⟩

end Level

end AlgebraicGeometry

end
end Stacks
