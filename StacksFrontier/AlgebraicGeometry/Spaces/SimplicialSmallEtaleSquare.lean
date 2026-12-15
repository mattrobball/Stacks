module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PushforwardCocontinuousSquare
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedToposTwoMorphism
public import StacksFrontier.AlgebraicGeometry.Spaces.SimplicialSmallEtaleExchange
public import StacksFrontier.CategoryTheory.Sites.Localization.AndMorphismsTwoSquare

/-!
# The square of an augmented morphism of simplicial algebraic spaces

Let `h : X ⟶ Y` be a morphism of simplicial algebraic spaces with augmentations `a : X → X₋₁`,
`b : Y → Y₋₁` and `h₋₁ : X₋₁ ⟶ Y₋₁` compatible with them (Stacks 0DE7). This file shows that the
square of morphisms of ringed topoi `h₋₁ ∘ a ≅ b ∘ h_étale` commutes up to a canonical
2-isomorphism.

## Main definitions

* `AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.pullbackFunctorSquareIso`: for a commutative
  square `p ≫ q = p' ≫ q'` of simplicial algebraic spaces, the two iterated base changes agree.
* `AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.pastedPushforwardIso`: for abstract sites, a
  square of continuous functors pasted with a Guitart exact square of cocontinuous ones.
* `AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.augmentationSquareTwoIso`: **the
  2-isomorphism `h₋₁ ∘ a ≅ b ∘ h_étale` of morphisms of ringed topoi.**

## Main results

* `AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.pastedPushforwardIso_commutes`: structure maps
  that agree after restriction along the two squares paste to compatible structure maps of the
  two composites.
-/

@[expose] public section

open CategoryTheory Opposite CategoryTheory.Limits Simplicial

universe u

namespace AlgebraicGeometry.Space.SimplicialSpacesEtaleSite

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Square

variable {X Y Y' W : SimplicialObject (Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)} (p : X ⟶ Y) (q : Y ⟶ W)
  (p' : X ⟶ Y') (q' : Y' ⟶ W) (w : p ≫ q = p' ≫ q')

include w in
/-- The two maps `(A ×_{W_n} Y_n) ×_{Y_n} X_n ⟶ W_n`, through `A` and through `Y'_n`, are
equal. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.squareMap_aux {n : SimplexCategoryᵒᵖ} {A : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (a : A ⟶ W.obj n) :
    (pullback.fst (pullback.snd a (q.app n)) (p.app n) ≫ pullback.fst a (q.app n)) ≫ a =
      (pullback.snd (pullback.snd a (q.app n)) (p.app n) ≫ p'.app n) ≫ q'.app n := by
  rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition, Category.assoc,
    Category.assoc, ← NatTrans.comp_app, w, NatTrans.comp_app]

/-- The comparison `(A ×_{W_n} Y_n) ×_{Y_n} X_n ⟶ (A ×_{W_n} Y'_n) ×_{Y'_n} X_n` of iterated fibre
products along a commutative square. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.squareMap {n : SimplexCategoryᵒᵖ} {A : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}
    (a : A ⟶ W.obj n) :
    pullback (pullback.snd a (q.app n)) (p.app n) ⟶
      pullback (pullback.snd a (q'.app n)) (p'.app n) :=
  pullback.lift (pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _ ≫ p'.app n)
    (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.squareMap_aux p q p' q' w a)) (pullback.snd _ _) (pullback.lift_snd _ _ _)

/-- `squareMap` commutes with the projections to `X_n`. -/
@[reassoc (attr := simp)]
theorem _root_.Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.squareMap_snd {n : SimplexCategoryᵒᵖ} {A : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (a : A ⟶ W.obj n) :
    Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.squareMap p q p' q' w a ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

/-- `squareMap` commutes with the projections to `A`. -/
@[reassoc (attr := simp)]
theorem _root_.Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.squareMap_fst_fst {n : SimplexCategoryᵒᵖ} {A : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}
    (a : A ⟶ W.obj n) :
    Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.squareMap p q p' q' w a ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ pullback.fst _ _ :=
  (Category.assoc _ _ _).symm.trans ((eq_whisker (pullback.lift_fst _ _ _) _).trans
    (pullback.lift_fst _ _ _))

/-- The projection of `squareMap` to `Y'_n` is the projection to `X_n` followed by `p'_n`. -/
@[reassoc (attr := simp)]
theorem _root_.Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.squareMap_fst_snd {n : SimplexCategoryᵒᵖ} {A : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}
    (a : A ⟶ W.obj n) :
    Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.squareMap p q p' q' w a ≫ pullback.fst _ _ ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ p'.app n :=
  (Category.assoc _ _ _).symm.trans ((eq_whisker (pullback.lift_fst _ _ _) _).trans
    (pullback.lift_snd _ _ _))

/-- The comparison maps for a square and for its transpose are mutually inverse. -/
@[reassoc (attr := simp)]
theorem _root_.Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.squareMap_comp_squareMap {n : SimplexCategoryᵒᵖ} {A : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}
    (a : A ⟶ W.obj n) :
    Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.squareMap p q p' q' w a ≫ Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.squareMap p' q' p q w.symm a = 𝟙 _ := by
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simp only [Category.assoc, Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.squareMap_fst_fst, Category.id_comp]
    · simp only [Category.assoc, Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.squareMap_fst_snd, Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.squareMap_snd_assoc, Category.id_comp]
      exact pullback.condition.symm
  · simp only [Category.assoc, Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.squareMap_snd, Category.id_comp]

/-- `squareMap` is natural in the object `a : A ⟶ W_n` and in the simplicial degree. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.squareMap_natural {n m : SimplexCategoryᵒᵖ} {A A' : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}
    (a : A ⟶ W.obj n) (a' : A' ⟶ W.obj m) (f : A ⟶ A') (φ : n ⟶ m)
    (hf : f ≫ a' = a ≫ W.map φ) (e₁ e₁' e₂ e₂') :
    pullback.map _ _ _ _ (pullback.map a (q.app n) a' (q.app m) f (Y.map φ) (W.map φ) hf.symm
        (q.naturality φ).symm) (X.map φ) (Y.map φ) e₁ e₂ ≫ Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.squareMap p q p' q' w a' =
      Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.squareMap p q p' q' w a ≫ pullback.map _ _ _ _ (pullback.map a (q'.app n) a' (q'.app m) f
        (Y'.map φ) (W.map φ) hf.symm (q'.naturality φ).symm) (X.map φ) (Y'.map φ) e₁' e₂' := by
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simp only [Category.assoc, Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.squareMap_fst_fst, pullback.map, pullback.lift_fst,
        pullback.lift_fst_assoc, Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.squareMap_fst_fst_assoc]
    · simp only [Category.assoc, Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.squareMap_fst_snd, pullback.map, pullback.lift_fst,
        Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.squareMap_fst_snd_assoc, pullback.lift_snd,
        pullback.lift_snd_assoc]
      rw [p'.naturality φ]
  · simp only [Category.assoc, Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.squareMap_snd, pullback.map, pullback.lift_snd, Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.squareMap_snd_assoc]

/-- The comparison of the two iterated base changes of an object along a commutative square. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.squareHom (V : Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite B S hS W) :
    (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.pullbackFunctor p).obj ((Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.pullbackFunctor q).obj V) ⟶
      (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.pullbackFunctor p').obj ((Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.pullbackFunctor q').obj V) :=
  ⟨𝟙 _, Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.squareMap p q p' q' w (n := op V.degree) V.obj.obj.hom,
    (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.squareMap_snd p q p' q' w _).trans ((Category.comp_id _).symm.trans
      (whisker_eq _ (X.map_id _).symm))⟩

/-- The comparisons for a square and for its transpose are mutually inverse. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.squareHom_comp_squareHom (V : Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite B S hS W) :
    Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.squareHom p q p' q' w V ≫ Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.squareHom p' q' p q w.symm V = 𝟙 _ :=
  Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.Hom.ext (Category.comp_id _) (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.squareMap_comp_squareMap p q p' q' w _)

/-- `squareHom` is natural in the object of the site. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.squareHom_naturality {V V' : Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite B S hS W} (g : V ⟶ V') :
    (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.pullbackFunctor p).map ((Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.pullbackFunctor q).map g) ≫ Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.squareHom p q p' q' w V' =
      Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.squareHom p q p' q' w V ≫ (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.pullbackFunctor p').map ((Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.pullbackFunctor q').map g) :=
  Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
    (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.squareMap_natural p q p' q' w V.obj.obj.hom V'.obj.obj.hom g.hom g.base.op g.w
      (pullback.lift_snd _ _ _).symm (pullback.lift_snd _ _ _).symm (p.naturality _).symm
      (p'.naturality _).symm)

/-- **Stacks 0DE7.** For a commutative square `p ≫ q = p' ≫ q'` of simplicial algebraic spaces,
the two iterated base changes of the spaces-étale sites are canonically isomorphic. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.pullbackFunctorSquareIso :
    Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.pullbackFunctor q ⋙ Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.pullbackFunctor p ≅ Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.pullbackFunctor q' ⋙ Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.pullbackFunctor p' :=
  NatIso.ofComponents (fun V ↦
    { hom := Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.squareHom p q p' q' w V
      inv := Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.squareHom p' q' p q w.symm V
      hom_inv_id := Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.squareHom_comp_squareHom p q p' q' w V
      inv_hom_id := Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.squareHom_comp_squareHom p' q' p q w.symm V })
    (fun g ↦ Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.squareHom_naturality p q p' q' w g)

end Square


/-! ### Pasting the exchange with a square of continuous functors -/

section Generic

universe v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆ w₁ w₂

variable {A : Type w₂} [Category.{w₁} A]
  {𝒳 : Type u₁} [Category.{v₁} 𝒳] {𝒴 : Type u₂} [Category.{v₂} 𝒴]
  {C₁ : Type u₃} [Category.{v₃} C₁] {C₂ : Type u₄} [Category.{v₄} C₂]
  {D₁ : Type u₅} [Category.{v₅} D₁] {D₂ : Type u₆} [Category.{v₆} D₂]
  {JX : GrothendieckTopology 𝒳} {JY : GrothendieckTopology 𝒴}
  {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
  {K₁ : GrothendieckTopology D₁} {K₂ : GrothendieckTopology D₂}
  {uh : 𝒴 ⥤ 𝒳} {ua : C₁ ⥤ 𝒳} {ub : C₂ ⥤ 𝒴} {uc : C₂ ⥤ C₁} {uf : D₂ ⥤ D₁}
  {q₁ : C₁ ⥤ D₁} {q₂ : C₂ ⥤ D₂}
  [uh.IsContinuous JY JX] [ua.IsContinuous J₁ JX] [ub.IsContinuous J₂ JY]
  [uc.IsContinuous J₂ J₁] [uf.IsContinuous K₂ K₁]
  [q₁.IsCocontinuous J₁ K₁] [q₂.IsCocontinuous J₂ K₂]
  [∀ F : C₁ᵒᵖ ⥤ A, q₁.op.HasPointwiseRightKanExtension F]
  [∀ F : C₂ᵒᵖ ⥤ A, q₂.op.HasPointwiseRightKanExtension F]
  (w : TwoSquare uc q₂ q₁ uf) [w.GuitartExact] (sq : ub ⋙ uh ≅ uc ⋙ ua)

/-- The two composites of a square of sites
`ua ∘ uc ≅ uh ∘ ub` pasted with a Guitart exact square `w` of cocontinuous functors `q₁`, `q₂`:
`f⁻¹ ∘ q₁,* ∘ ua⁻¹ ≅ q₂,* ∘ ub⁻¹ ∘ uh⁻¹`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.pastedPushforwardIso :
    (ua.sheafPushforwardContinuous A J₁ JX ⋙ q₁.sheafPushforwardCocontinuous A J₁ K₁) ⋙
        uf.sheafPushforwardContinuous A K₂ K₁ ≅
      uh.sheafPushforwardContinuous A JY JX ⋙
        (ub.sheafPushforwardContinuous A J₂ JY ⋙ q₂.sheafPushforwardCocontinuous A J₂ K₂) :=
  haveI := Functor.isContinuous_comp uc ua J₂ J₁ JX
  haveI := Functor.isContinuous_comp ub uh J₂ JY JX
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _
      (Stacks.Sites.CocontinuousExchange.sheafIsoOfTwoSquareAndMorphismsTwoSquare
        A J₂ J₁ K₂ K₁ w).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Functor.sheafPushforwardContinuousComp uc ua A J₂ J₁ JX ≪≫
      (Functor.sheafPushforwardContinuousIso sq A J₂ JX).symm ≪≫
      (Functor.sheafPushforwardContinuousComp ub uh A J₂ JY JX).symm) _ ≪≫
    Functor.associator _ _ _

/-- On underlying presheaves, `pastedPushforwardIso` is the base change of right Kan extensions
followed by right Kan extension of the square. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.pastedPushforwardIso_hom_app_hom (M : Sheaf JX A) :
    ((Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.pastedPushforwardIso (A := A) (JX := JX) (JY := JY) (J₁ := J₁) (J₂ := J₂) (K₁ := K₁)
        (K₂ := K₂) w sq).hom.app
        M).hom =
      w.op.ranBaseChange.app (ua.op ⋙ M.obj) ≫
        q₂.op.ran.map (Functor.whiskerRight (NatTrans.op sq.hom) M.obj) := by
  have := Functor.isContinuous_comp uc ua J₂ J₁ JX
  have := Functor.isContinuous_comp ub uh J₂ JY JX
  have h₁ : (uc.sheafPushforwardContinuousComp ua A J₂ J₁ JX).hom.app M = 𝟙 _ := rfl
  have h₂ : (ub.sheafPushforwardContinuousComp uh A J₂ JY JX).inv.app M = 𝟙 _ := rfl
  simp only [Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.pastedPushforwardIso, Iso.trans_hom, NatTrans.comp_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Iso.symm_hom,
    Functor.sheafPushforwardContinuousIso_inv, h₁, h₂,
    Category.id_comp, Category.comp_id]
  exact congrArg₂ (· ≫ ·)
    (Stacks.Sites.CocontinuousExchange.sheafIsoOfTwoSquare_inv_app_hom_andMorphismsTwoSquare
      A J₂ J₁ K₂ K₁ w _)
    (congrArg (fun k ↦ q₂.op.ran.map k) ((Category.id_comp _).trans (Category.comp_id _)))

omit [∀ F : C₁ᵒᵖ ⥤ A, q₁.op.HasPointwiseRightKanExtension F]
  [∀ F : C₂ᵒᵖ ⥤ A, q₂.op.HasPointwiseRightKanExtension F] in
/-- Naturality of the counit of a right Kan extension, componentwise. -/
@[reassoc]
theorem _root_.Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.ran_map_app_ranCounit_app {C D : Type*} [Category* C] [Category* D] (L : C ⥤ D)
    [∀ F : C ⥤ A, L.HasRightKanExtension F] {F G : C ⥤ A} (φ : F ⟶ G) (X : C) :
    (L.ran.map φ).app (L.obj X) ≫ (L.ranCounit.app G).app X =
      (L.ranCounit.app F).app X ≫ φ.app X :=
  congr_app (L.ranCounit.naturality φ) X

omit [w.GuitartExact] in
/-- On presheaves: the structure maps paste across `pastedPushforwardIso` as soon as they do
after restriction to `C₂`, where the right Kan extensions disappear. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.pasted_ran_comp_eq {P₁ : D₁ᵒᵖ ⥤ A} {P₂ : D₂ᵒᵖ ⥤ A} {PX : 𝒳ᵒᵖ ⥤ A} {PY : 𝒴ᵒᵖ ⥤ A}
    (φf : P₂ ⟶ uf.op ⋙ P₁) (φa : q₁.op ⋙ P₁ ⟶ ua.op ⋙ PX) (φb : q₂.op ⋙ P₂ ⟶ ub.op ⋙ PY)
    (φh : PY ⟶ uh.op ⋙ PX)
    (H : ∀ U : C₂ᵒᵖ, φf.app (q₂.op.obj U) ≫ P₁.map (w.app U.unop).op ≫ φa.app (uc.op.obj U) ≫
      PX.map (sq.hom.app U.unop).op = φb.app U ≫ φh.app (ub.op.obj U)) :
    φf ≫ Functor.whiskerLeft uf.op ((q₁.op.ranAdjunction A).unit.app P₁ ≫ q₁.op.ran.map φa) ≫
        w.op.ranBaseChange.app (ua.op ⋙ PX) ≫
          q₂.op.ran.map (Functor.whiskerRight (NatTrans.op sq.hom) PX) =
      (q₂.op.ranAdjunction A).unit.app P₂ ≫ q₂.op.ran.map φb ≫
        q₂.op.ran.map (Functor.whiskerLeft ub.op φh) := by
  refine Functor.hom_ext_of_isRightKanExtension _ (q₂.op.ranCounit.app _) _ _ ?_
  ext U
  have fac := Stacks.SheafOfModules.ranBaseChange_fac w.op (ua.op ⋙ PX) U
  have u₁ := ((q₁.op.ranAdjunction A).unit.app P₁).naturality (w.op.app U)
  have n₁ := (q₁.op.ran.map φa).naturality (w.op.app U)
  dsimp only [Functor.id_obj, Functor.comp_obj, Functor.whiskeringLeft_obj_obj] at u₁
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Category.assoc,
    Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.ran_map_app_ranCounit_app]
  rw [Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.ran_map_app_ranCounit_app q₂.op (G := (ub ⋙ uh).op ⋙ PX)
    (Functor.whiskerLeft ub.op φh : _ ⟶ (ub ⋙ uh).op ⋙ PX) U, Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.ran_map_app_ranCounit_app_assoc]
  simp only [Functor.whiskeringLeft_obj_obj]
  rw [Functor.ranCounit_app_app_ranAdjunction_unit_app_app_assoc, reassoc_of% fac,
    ← reassoc_of% n₁, ← reassoc_of% u₁]
  simp only [Functor.comp_obj]
  rw [Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.ran_map_app_ranCounit_app_assoc q₁.op φa (uc.op.obj U),
    Functor.ranCounit_app_app_ranAdjunction_unit_app_app_assoc]
  exact H U

/-- **The structure maps paste.** Let `q₁, q₂` be continuous and cocontinuous, and let structure
maps `fS : O₂ ⟶ f_*O₁`, `aS : q₁⁻¹O₁ ⟶ ua⁻¹O_X`, `bS : q₂⁻¹O₂ ⟶ ub⁻¹O_Y`, `hS : O_Y ⟶ uh⁻¹O_X`
agree after restriction to `C₂` along the two squares. Then the composite structure maps of
`f ∘ q₁,* ∘ ua⁻¹` and of `q₂,* ∘ ub⁻¹ ∘ uh⁻¹` correspond under `pastedPushforwardIso`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.pastedPushforwardIso_commutes [q₁.IsContinuous J₁ K₁] [q₂.IsContinuous J₂ K₂]
    {O₁ : Sheaf K₁ A} {O₂ : Sheaf K₂ A} {OX : Sheaf JX A} {OY : Sheaf JY A}
    (fS : O₂ ⟶ (uf.sheafPushforwardContinuous A K₂ K₁).obj O₁)
    (aS : (q₁.sheafPushforwardContinuous A J₁ K₁).obj O₁ ⟶
      (ua.sheafPushforwardContinuous A J₁ JX).obj OX)
    (bS : (q₂.sheafPushforwardContinuous A J₂ K₂).obj O₂ ⟶
      (ub.sheafPushforwardContinuous A J₂ JY).obj OY)
    (hS : OY ⟶ (uh.sheafPushforwardContinuous A JY JX).obj OX)
    (H : ∀ U : C₂ᵒᵖ, fS.hom.app (q₂.op.obj U) ≫ O₁.obj.map (w.app U.unop).op ≫
      aS.hom.app (uc.op.obj U) ≫ OX.obj.map (sq.hom.app U.unop).op =
        bS.hom.app U ≫ hS.hom.app (ub.op.obj U)) :
    fS ≫ (uf.sheafPushforwardContinuous A K₂ K₁).map
        ((q₁.sheafAdjunctionCocontinuous A J₁ K₁).unit.app O₁ ≫
          (q₁.sheafPushforwardCocontinuous A J₁ K₁).map aS) ≫
        (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.pastedPushforwardIso (A := A) (JX := JX) (JY := JY) (J₁ := J₁) (J₂ := J₂) (K₁ := K₁)
          (K₂ := K₂) w sq).hom.app OX =
      ((q₂.sheafAdjunctionCocontinuous A J₂ K₂).unit.app O₂ ≫
          (q₂.sheafPushforwardCocontinuous A J₂ K₂).map bS) ≫
        (q₂.sheafPushforwardCocontinuous A J₂ K₂).map
          ((ub.sheafPushforwardContinuous A J₂ JY).map hS) := by
  refine ObjectProperty.hom_ext _ ?_
  change fS.hom ≫ Functor.whiskerLeft uf.op
      (((q₁.sheafAdjunctionCocontinuous A J₁ K₁).unit.app O₁).hom ≫ q₁.op.ran.map aS.hom) ≫
        ((Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.pastedPushforwardIso (A := A) (JX := JX) (JY := JY) (J₁ := J₁) (J₂ := J₂) (K₁ := K₁)
          (K₂ := K₂) w sq).hom.app OX).hom =
    (((q₂.sheafAdjunctionCocontinuous A J₂ K₂).unit.app O₂).hom ≫ q₂.op.ran.map bS.hom) ≫
      q₂.op.ran.map (Functor.whiskerLeft ub.op hS.hom)
  rw [Functor.sheafAdjunctionCocontinuous_unit_app_hom,
    Functor.sheafAdjunctionCocontinuous_unit_app_hom, Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.pastedPushforwardIso_hom_app_hom]
  exact (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.pasted_ran_comp_eq w sq fS.hom aS.hom bS.hom hS.hom H).trans (Category.assoc _ _ _).symm

end Generic

/-! ### The commutative square of ringed topoi -/

section TwoIso

open _root_.Stacks.AlgebraicGeometry.RingedToposHom Stacks.Sheaves.ToposPushforward

variable {X Y : SimplicialObject (Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)} {Z₁ Z₂ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}
  (h : X ⟶ Y) (a : X ⟶ (Functor.const _).obj Z₁) (b : Y ⟶ (Functor.const _).obj Z₂)
  (f : Z₁ ⟶ Z₂) (w : h ≫ b = a ≫ (Functor.const _).map f)

/-- Right Kan extensions along forgetting the degree exist (cached: instance search for it is
slow). -/
instance _root_.Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.hasPointwiseRightKanExtension_constForget_simplicialSmallEtaleSquare
    (Z : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (G : (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite B S hS ((Functor.const _).obj Z))ᵒᵖ ⥤ Type (u + 1)) :
    (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.constForget Z).op.HasPointwiseRightKanExtension G := inferInstance

/-- The structure map of forgetting the degree is the unit of the adjunction `ε⁻¹ ⊣ ε_*`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.forgetFSharp_constRingedToposHom (Z : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) :
    forgetFSharp (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.constRingedToposHom Z) =
      (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.constToposHom Z).adj.unit.app
        ((Stacks.AlgebraicGeometry.Space.spacesEtaleRingedTopos B S hS Z).forgetRing.obj
          (Stacks.AlgebraicGeometry.Space.SpacesEtale.structureSheaf B S hS Z)) := by
  refine (forget_map_commRingImageAdjunction_homEquiv (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.constToposHom Z) _ _ _).trans ?_
  exact (congrArg ((Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.constToposHom Z).adj.homEquiv _ _)
      (Stacks.Sheaves.ToposPullback.restrictionCommRingIso_hom_forget
        (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.topology ((Functor.const _).obj Z)) (Stacks.AlgebraicGeometry.Space.SpacesEtale.topology B S hS Z) (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.constForget Z)
        (Stacks.AlgebraicGeometry.Space.SpacesEtale.structureSheaf B S hS Z))).trans
    (((Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.constToposHom Z).adj.homEquiv_unit _ _ _).trans
      ((whisker_eq _ ((Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.constToposHom Z).pushforward.map_id _)).trans (Category.comp_id _)))

/-- The underlying structure map of `spacesEtaleRingedToposHom f` at `V` is restriction of
global functions along the projection of the base change of `V` along `f`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.forgetFSharp_spacesEtaleRingedToposHom_app (V : (Stacks.AlgebraicGeometry.Space.SpacesEtale B S hS Z₂)ᵒᵖ) :
    (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.spacesEtaleRingedToposHom f).forgetFSharp.hom.app V =
      (forget CommRingCat.{u + 1}).map ((Stacks.AlgebraicGeometry.Space.globalFunctionsPresheaf B S hS).map
        ((Stacks.AlgebraicGeometry.Space.spacesBaseChange B S hS f).projection.app V.unop).op) := rfl

/-- The underlying structure map of `ringedToposHom h` at `V` is restriction of global functions
along the projection of the base change of `V` along `h`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.forgetFSharp_ringedToposHom_app (V : (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite B S hS Y)ᵒᵖ) :
    (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.ringedToposHom h).forgetFSharp.hom.app V =
      (forget CommRingCat.{u + 1}).map ((Stacks.AlgebraicGeometry.Space.globalFunctionsPresheaf B S hS).map
        ((Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.pullbackFunctorProjection h).app V.unop).op) := rfl

/-- The restriction maps of the underlying sheaf of the structure sheaf on `Z_spaces,étale` are
restriction of global functions. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.spacesEtale_forgetRing_map (Z : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) {V W : (Stacks.AlgebraicGeometry.Space.SpacesEtale B S hS Z)ᵒᵖ}
    (k : V ⟶ W) :
    ((Stacks.AlgebraicGeometry.Space.spacesEtaleRingedTopos B S hS Z).forgetRing.obj
        (Stacks.AlgebraicGeometry.Space.spacesEtaleRingedTopos B S hS Z).O).obj.map k =
      (forget CommRingCat.{u + 1}).map ((Stacks.AlgebraicGeometry.Space.globalFunctionsPresheaf B S hS).map
        ((Stacks.AlgebraicGeometry.Space.SpacesEtale.toSpaces B S hS Z).map k.unop).op) := rfl

/-- The restriction maps of the underlying sheaf of the structure sheaf on `X_spaces,étale` are
restriction of global functions. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.ringedTopos_forgetRing_map {V W : (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite B S hS X)ᵒᵖ} (k : V ⟶ W) :
    ((Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.ringedTopos X).forgetRing.obj (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.ringedTopos X).O).obj.map k =
      (forget CommRingCat.{u + 1}).map ((Stacks.AlgebraicGeometry.Space.globalFunctionsPresheaf B S hS).map
        ((Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.toSpaces X).map k.unop).op) := rfl

/-- Four morphisms composed contravariantly through a functor out of an opposite category. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.map_op_comp_eq {C E : Type*} [Category* C] [Category* E] (G : Cᵒᵖ ⥤ E)
    {X₀ X₁ X₂ X₃ X₄ Y₁ : C} {x₁ : X₁ ⟶ X₀} {x₂ : X₂ ⟶ X₁} {x₃ : X₃ ⟶ X₂} {x₄ : X₄ ⟶ X₃}
    {y₁ : Y₁ ⟶ X₀} {y₂ : X₄ ⟶ Y₁} (h : x₄ ≫ x₃ ≫ x₂ ≫ x₁ = y₂ ≫ y₁) :
    G.map x₁.op ≫ G.map x₂.op ≫ G.map x₃.op ≫ G.map x₄.op = G.map y₁.op ≫ G.map y₂.op := by
  conv_rhs => rw [← G.map_comp, ← op_comp, ← h]
  simp only [op_comp, Functor.map_comp, Category.assoc]

/-- The projections of the two iterated base changes of an object `V/Y₋₁` of the square agree. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.augmentationSquare_projection_comp
    (V : Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite B S hS ((Functor.const _).obj Z₂)) :
    (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.toSpaces X).map ((Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.pullbackFunctorSquareIso h b a ((Functor.const _).map f) w).hom.app V) ≫
        (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.pullbackFunctorProjection a).app ((Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.pullbackFunctor ((Functor.const _).map f)).obj V) ≫
          (Stacks.AlgebraicGeometry.Space.SpacesEtale.toSpaces B S hS Z₁).map ((Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.constForgetTwoSquare f).app V) ≫
            (Stacks.AlgebraicGeometry.Space.spacesBaseChange B S hS f).projection.app ((Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.constForget Z₂).obj V) =
      (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.pullbackFunctorProjection h).app ((Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.pullbackFunctor b).obj V) ≫
        (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.pullbackFunctorProjection b).app V := by
  have hw : (Stacks.AlgebraicGeometry.Space.SpacesEtale.toSpaces B S hS Z₁).map ((Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.constForgetTwoSquare f).app V) = 𝟙 _ :=
    (Stacks.AlgebraicGeometry.Space.SpacesEtale.toSpaces B S hS Z₁).map_id _
  refine (whisker_eq _ (whisker_eq _ ((eq_whisker hw _).trans (Category.id_comp _)))).trans ?_
  exact Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.squareMap_fst_fst h b a ((Functor.const _).map f) w V.obj.obj.hom

/-- An augmentation, restricted along a map `n ⟶ [0]`, is its component at `n`. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.map_comp_app_zero {T : SimplicialObject (Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)}
    {Z : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (c : T ⟶ (Functor.const _).obj Z) {n : SimplexCategoryᵒᵖ}
    (φ : n ⟶ op ⦋0⦌) : T.map φ ≫ c.app (op ⦋0⦌) = c.app n :=
  (c.naturality φ).trans (Category.comp_id _)

/-- The square of augmentations commutes in every degree as soon as it commutes in degree `0`:
`h₋₁ ∘ a₀ = b₀ ∘ h₀` implies `b ∘ h = const(h₋₁) ∘ a`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.comp_eq_of_app_zero
    (w₀ : h.app (op ⦋0⦌) ≫ b.app (op ⦋0⦌) = a.app (op ⦋0⦌) ≫ f) :
    h ≫ b = a ≫ (Functor.const _).map f := by
  refine NatTrans.ext (funext fun n ↦ ?_)
  let φ : n ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ n.unop 0).op
  calc (h ≫ b).app n = h.app n ≫ Y.map φ ≫ b.app (op ⦋0⦌) := by rw [Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.map_comp_app_zero b]; rfl
    _ = X.map φ ≫ h.app (op ⦋0⦌) ≫ b.app (op ⦋0⦌) := by
        rw [← Category.assoc, ← h.naturality φ, Category.assoc]
    _ = X.map φ ≫ a.app (op ⦋0⦌) ≫ f := by rw [w₀]
    _ = (a ≫ (Functor.const _).map f).app n := by rw [← Category.assoc, Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.map_comp_app_zero a]; rfl

/-- **Stacks 0DE7.** For a morphism `h : X ⟶ Y` of simplicial algebraic spaces with
augmentations `a : X → X₋₁`, `b : Y → Y₋₁` and a morphism `h₋₁ : X₋₁ ⟶ Y₋₁` with
`h₋₁ ∘ a₀ = b₀ ∘ h₀`, the square of morphisms of ringed topoi commutes:
`h₋₁ ∘ a ≅ b ∘ h_étale` as morphisms `(Sh(X_étale), 𝒪_X) ⟶ (Sh(Y₋₁,étale), 𝒪_{Y₋₁})`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.augmentationSquareTwoIso
    (w₀ : h.app (op ⦋0⦌) ≫ b.app (op ⦋0⦌) = a.app (op ⦋0⦌) ≫ f) :
    TwoIso (A := Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.ringedTopos X) (B := Stacks.AlgebraicGeometry.Space.spacesEtaleRingedTopos B S hS Z₂)
      (comp (X := Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.ringedTopos X) (Y := Stacks.AlgebraicGeometry.Space.spacesEtaleRingedTopos B S hS Z₁)
        (Z := Stacks.AlgebraicGeometry.Space.spacesEtaleRingedTopos B S hS Z₂) (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.spacesEtaleRingedToposHom f)
        (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.augmentationRingedToposHom a))
      (comp (X := Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.ringedTopos X) (Y := Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.ringedTopos Y)
        (Z := Stacks.AlgebraicGeometry.Space.spacesEtaleRingedTopos B S hS Z₂) (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.augmentationRingedToposHom b)
        (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.ringedToposHom h)) where
  e := Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.pastedPushforwardIso (A := Type (u + 1)) (JX := Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.topology X) (JY := Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.topology Y)
    (J₁ := Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.topology ((Functor.const _).obj Z₁)) (J₂ := Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.topology ((Functor.const _).obj Z₂))
    (K₁ := Stacks.AlgebraicGeometry.Space.SpacesEtale.topology B S hS Z₁) (K₂ := Stacks.AlgebraicGeometry.Space.SpacesEtale.topology B S hS Z₂)
    (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.constForgetTwoSquare f)
    (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.pullbackFunctorSquareIso h b a ((Functor.const _).map f) (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.comp_eq_of_app_zero h a b f w₀))
  commutes := by
    have ha : forgetFSharp (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.augmentationRingedToposHom a) =
        forgetFSharp (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.constRingedToposHom Z₁) ≫ (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.constRingedToposHom Z₁).toToposHom.pushforward.map
          (forgetFSharp (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.ringedToposHom a)) :=
        forgetFSharp_comp.{u + 1, u + 1, u + 1, u + 1, u + 1, u + 1, u + 1, u + 1, u + 1} _ _
    have hb : forgetFSharp (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.augmentationRingedToposHom b) =
        forgetFSharp (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.constRingedToposHom Z₂) ≫ (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.constRingedToposHom Z₂).toToposHom.pushforward.map
          (forgetFSharp (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.ringedToposHom b)) :=
        forgetFSharp_comp.{u + 1, u + 1, u + 1, u + 1, u + 1, u + 1, u + 1, u + 1, u + 1} _ _
    refine (eq_whisker
      (forgetFSharp_comp.{u + 1, u + 1, u + 1, u + 1, u + 1, u + 1, u + 1, u + 1, u + 1}
        (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.spacesEtaleRingedToposHom f) (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.augmentationRingedToposHom a)) _).trans
      (Eq.trans ?_
        (forgetFSharp_comp.{u + 1, u + 1, u + 1, u + 1, u + 1, u + 1, u + 1, u + 1, u + 1}
          (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.augmentationRingedToposHom b) (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.ringedToposHom h)).symm)
    rw [ha, hb, Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.forgetFSharp_constRingedToposHom, Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.forgetFSharp_constRingedToposHom]
    refine (Category.assoc _ _ _).trans (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.pastedPushforwardIso_commutes _ _ _ _ _ _ (fun U ↦ ?_))
    rw [Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.forgetFSharp_spacesEtaleRingedToposHom_app, Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.forgetFSharp_ringedToposHom_app,
      Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.forgetFSharp_ringedToposHom_app, Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.forgetFSharp_ringedToposHom_app, Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.spacesEtale_forgetRing_map,
      Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.ringedTopos_forgetRing_map]
    exact Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.map_op_comp_eq (Stacks.AlgebraicGeometry.Space.globalFunctionsPresheaf B S hS ⋙ forget CommRingCat.{u + 1})
      (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.augmentationSquare_projection_comp h a b f (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.comp_eq_of_app_zero h a b f w₀) U.unop)

end TwoIso

end AlgebraicGeometry.Space.SimplicialSpacesEtaleSite
