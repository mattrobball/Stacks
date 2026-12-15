module

public import StacksFrontier.AlgebraicGeometry.Descent.BigHVectFlatDescent
public import StacksFrontier.AlgebraicGeometry.Descent.FrobeniusColimitDescentTransfer
public import StacksFrontier.AlgebraicGeometry.Descent.FrobeniusColimitStageComparison
public import StacksFrontier.AlgebraicGeometry.Descent.FrobeniusColimitStagePseudococone
public import StacksFrontier.AlgebraicGeometry.Descent.FrobeniusVectPullbackComp
public import StacksFrontier.AlgebraicGeometry.Descent.FrobeniusColimitVectorBundleFibration
public import StacksFrontier.AlgebraicGeometry.Descent.FrobeniusColimitVectEssSurj
public import StacksFrontier.CategoryTheory.Sites.Descent.RestrictedBaseDescentData

/-!
# Condition (2) of Stacks 0EX9 for the stack of Stacks Tag 0EXE
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Stacks.Frobenius

universe u

namespace AlgebraicGeometry

variable (B : Stacks.AlgebraicGeometry.BigHSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (p : ℕ) [Fact p.Prime]
  (hpS : IsInCharacteristic S p)

example (U : Stacks.AlgebraicGeometry.BigHOver B S hS) :
    ((Stacks.AlgebraicGeometry.bigHVectPseudofunctor B S hS).obj (.mk (op U)) : Type _) =
      (Stacks.AlgebraicGeometry.Scheme.Vect ((Stacks.AlgebraicGeometry.BigHOver.toScheme B S hS).obj U)) := rfl

example {U V : Stacks.AlgebraicGeometry.BigHOver B S hS} (g : V ⟶ U) :
    ((Stacks.AlgebraicGeometry.bigHVectPseudofunctor B S hS).map g.op.toLoc).toFunctor =
      Stacks.AlgebraicGeometry.Scheme.Vect.pullback ((Stacks.AlgebraicGeometry.BigHOver.toScheme B S hS).map g) := rfl

include hpS in
example {U V : Stacks.AlgebraicGeometry.BigHOver B S hS} (g : V ⟶ U) :
    ((Stacks.AlgebraicGeometry.frobeniusVectorBundlePseudofunctor B S hS p hpS).map g.op.toLoc).toFunctor =
      Stacks.AlgebraicGeometry.frobeniusColimitVectorBundlesPullback p ((Stacks.AlgebraicGeometry.BigHOver.toScheme B S hS).map g)
        (Stacks.AlgebraicGeometry.isInCharacteristic_bigHOver B S hS p hpS V)
        (Stacks.AlgebraicGeometry.isInCharacteristic_bigHOver B S hS p hpS U) := rfl

/-- The composition comparison of `U ↦ Vect(U)` at `g` and `h`, evaluated at a vector bundle,
is the inverse of the comparison `Scheme.Vect.pullbackComp` for the underlying morphisms. -/
lemma _root_.Stacks.AlgebraicGeometry.bigHVectPseudofunctor_mapComp_hom_app {U V W : Stacks.AlgebraicGeometry.BigHOver B S hS} (g : V ⟶ U) (h : W ⟶ V)
    (M : (Stacks.AlgebraicGeometry.bigHVectPseudofunctor B S hS).obj (.mk (op U))) :
    ((Stacks.AlgebraicGeometry.bigHVectPseudofunctor B S hS).mapComp g.op.toLoc h.op.toLoc).hom.toNatTrans.app M =
      ((Stacks.AlgebraicGeometry.Scheme.Vect.pullbackComp ((Stacks.AlgebraicGeometry.BigHOver.toScheme B S hS).map h)
        ((Stacks.AlgebraicGeometry.BigHOver.toScheme B S hS).map g)).inv.app M) :=
  ObjectProperty.hom_ext _ (Category.id_comp _)

/-- The identity comparison of `U ↦ Vect(U)` at `U`, evaluated at a vector bundle, is the
comparison `Scheme.Vect.pullbackId`. -/
lemma _root_.Stacks.AlgebraicGeometry.bigHVectPseudofunctor_mapId_hom_app (U : Stacks.AlgebraicGeometry.BigHOver B S hS)
    (M : (Stacks.AlgebraicGeometry.bigHVectPseudofunctor B S hS).obj (.mk (op U))) :
    ((Stacks.AlgebraicGeometry.bigHVectPseudofunctor B S hS).mapId (.mk (op U))).hom.toNatTrans.app M =
      (Stacks.AlgebraicGeometry.Scheme.Vect.pullbackId ((Stacks.AlgebraicGeometry.BigHOver.toScheme B S hS).obj U)).hom.app M :=
  ObjectProperty.hom_ext _ (Category.id_comp _)

/-- **The Frobenius comparison at the identity.** -/
lemma _root_.Stacks.AlgebraicGeometry.frobeniusModulesPullbackIso_id_hom_app (X : Scheme.{u}) (hX : IsInCharacteristic X p)
    (M : X.Modules) :
    (Stacks.AlgebraicGeometry.frobeniusModulesPullbackIso (𝟙 X) p hX hX).hom.app M =
      (Scheme.Modules.pullbackId X).hom.app _ ≫
        (Scheme.Modules.pullback (absoluteFrobenius X p hX)).map
          ((Scheme.Modules.pullbackId X).inv.app M) := by
  have h₁ := NatTrans.congr_app (Scheme.Modules.pseudofunctor_right_unitality
    (absoluteFrobenius X p hX)) M
  have h₂ := NatTrans.congr_app (Scheme.Modules.pseudofunctor_left_unitality
    (absoluteFrobenius X p hX)) M
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.rightUnitor_hom_app, Functor.leftUnitor_hom_app, eqToHom_app] at h₁ h₂
  simp only [Stacks.AlgebraicGeometry.frobeniusModulesPullbackIso, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app]
  have k₁ := congrArg (fun t ↦ (Scheme.Modules.pullbackComp (𝟙 X)
    (absoluteFrobenius X p hX)).hom.app M ≫ t) h₁
  have k₂ := congrArg (fun t ↦ (Scheme.Modules.pullbackComp (absoluteFrobenius X p hX)
    (𝟙 X)).hom.app M ≫ t) h₂
  simp only [Iso.hom_inv_id_app_assoc] at k₁ k₂
  have k₁' := (Category.comp_id _).symm.trans k₁
  have h₂' := (congrArg (fun t ↦ (Scheme.Modules.pullbackComp (absoluteFrobenius X p hX)
    (𝟙 X)).inv.app M ≫ t) (Category.comp_id _)).symm.trans h₂
  rw [← cancel_mono ((Scheme.Modules.pullback (absoluteFrobenius X p hX)).map
      ((Scheme.Modules.pullbackId X).hom.app M))]
  simp only [Category.assoc]
  rw [h₂', ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, eqToHom_trans]
  exact (k₁'.symm.trans (Category.comp_id _).symm)

/-- **The Frobenius comparison at the identity**, in inverse form: the inverse of the comparison
for `𝟙 X` at `N`, followed by `pullbackId` at `F^* N`, is the Frobenius pullback of
`pullbackId` at `N`. -/
lemma _root_.Stacks.AlgebraicGeometry.frobeniusModulesPullbackIso_id_inv_comp (X : Scheme.{u}) (hX : IsInCharacteristic X p)
    (N : X.Modules) :
    (Stacks.AlgebraicGeometry.frobeniusModulesPullbackIso (𝟙 X) p hX hX).inv.app N ≫
        (Scheme.Modules.pullbackId X).hom.app
          ((Scheme.Modules.pullback (absoluteFrobenius X p hX)).obj N) =
      (Scheme.Modules.pullback (absoluteFrobenius X p hX)).map
        ((Scheme.Modules.pullbackId X).hom.app N) := by
  refine (Iso.inv_comp_eq ((Stacks.AlgebraicGeometry.frobeniusModulesPullbackIso (𝟙 X) p hX hX).app N)).2 ?_
  rw [Iso.app_hom, Stacks.AlgebraicGeometry.frobeniusModulesPullbackIso_id_hom_app]
  simp only [Category.assoc]
  rw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  exact (Category.comp_id _).symm

/-- **The Frobenius comparison of vector bundles at the identity.** -/
lemma _root_.Stacks.AlgebraicGeometry.frobeniusVectPullbackIso_id_inv_comp (X : Scheme.{u}) (hX : IsInCharacteristic X p)
    (M : (Stacks.AlgebraicGeometry.Scheme.Vect X)) :
    (Stacks.AlgebraicGeometry.frobeniusVectPullbackIso (𝟙 X) p hX hX).inv.app M ≫
        (Stacks.AlgebraicGeometry.Scheme.Vect.pullbackId X).hom.app ((Stacks.AlgebraicGeometry.frobeniusPullback X p hX).obj M) =
      (Stacks.AlgebraicGeometry.frobeniusPullback X p hX).map ((Stacks.AlgebraicGeometry.Scheme.Vect.pullbackId X).hom.app M) :=
  ObjectProperty.hom_ext _ (Stacks.AlgebraicGeometry.frobeniusModulesPullbackIso_id_inv_comp p X hX M.obj)

/-- **The Frobenius comparison of vector bundles is compatible with composition**, in the form of
inverses evaluated at an object. -/
lemma _root_.Stacks.AlgebraicGeometry.frobeniusVectPullbackIso_comp_inv_app {X Y Z : Scheme.{u}} (g : X ⟶ Y) (h : Y ⟶ Z)
    (hX : IsInCharacteristic X p) (hY : IsInCharacteristic Y p) (hZ : IsInCharacteristic Z p)
    (M : (Stacks.AlgebraicGeometry.Scheme.Vect Z)) :
    (Stacks.AlgebraicGeometry.frobeniusVectPullbackIso (g ≫ h) p hX hZ).inv.app M ≫
        (Stacks.AlgebraicGeometry.Scheme.Vect.pullbackComp g h).inv.app ((Stacks.AlgebraicGeometry.frobeniusPullback Z p hZ).obj M) =
      (Stacks.AlgebraicGeometry.frobeniusPullback X p hX).map ((Stacks.AlgebraicGeometry.Scheme.Vect.pullbackComp g h).inv.app M) ≫
        (Stacks.AlgebraicGeometry.frobeniusVectPullbackIso g p hX hY).inv.app ((Stacks.AlgebraicGeometry.Scheme.Vect.pullback h).obj M) ≫
        (Stacks.AlgebraicGeometry.Scheme.Vect.pullback g).map ((Stacks.AlgebraicGeometry.frobeniusVectPullbackIso h p hY hZ).inv.app M) := by
  simpa using NatTrans.congr_app (congrArg Iso.inv (Stacks.AlgebraicGeometry.frobeniusVectPullbackIso_comp p hX hY hZ g h)) M

include hpS in
/-- **The Frobenius pullback, as an endo-transformation of `U ↦ Vect(U)`.** -/
def _root_.Stacks.AlgebraicGeometry.bigHFrobeniusVectTrans : (Stacks.AlgebraicGeometry.bigHVectPseudofunctor B S hS).StrongTrans
    (Stacks.AlgebraicGeometry.bigHVectPseudofunctor B S hS) :=
  Stacks.CategoryTheory.Pseudofunctor.catStrongTransOfIsLocallyDiscrete _ _
    (fun a ↦ Stacks.AlgebraicGeometry.frobeniusPullback ((Stacks.AlgebraicGeometry.BigHOver.toScheme B S hS).obj a.as.unop) p
      (Stacks.AlgebraicGeometry.isInCharacteristic_bigHOver B S hS p hpS a.as.unop))
    (fun {a b} f ↦ (Stacks.AlgebraicGeometry.frobeniusVectPullbackIso ((Stacks.AlgebraicGeometry.BigHOver.toScheme B S hS).map f.as.unop) p
      (Stacks.AlgebraicGeometry.isInCharacteristic_bigHOver B S hS p hpS b.as.unop)
      (Stacks.AlgebraicGeometry.isInCharacteristic_bigHOver B S hS p hpS a.as.unop)).symm)
    (fun a M ↦ by
      obtain ⟨⟨U⟩⟩ := a
      rw [Stacks.AlgebraicGeometry.bigHVectPseudofunctor_mapId_hom_app, Stacks.AlgebraicGeometry.bigHVectPseudofunctor_mapId_hom_app]
      exact Stacks.AlgebraicGeometry.frobeniusVectPullbackIso_id_inv_comp p _ _ M)
    (fun {a b c} f g M ↦ by
      obtain ⟨⟨U⟩⟩ := a
      obtain ⟨⟨V⟩⟩ := b
      obtain ⟨⟨W⟩⟩ := c
      obtain ⟨⟨f⟩⟩ := f
      obtain ⟨⟨g⟩⟩ := g
      have e₁ := Stacks.AlgebraicGeometry.bigHVectPseudofunctor_mapComp_hom_app B S hS (U := U) (V := V) (W := W) f g
        ((Stacks.AlgebraicGeometry.frobeniusPullback ((Stacks.AlgebraicGeometry.BigHOver.toScheme B S hS).obj U) p
          (Stacks.AlgebraicGeometry.isInCharacteristic_bigHOver B S hS p hpS U)).obj M)
      have e₂ := Stacks.AlgebraicGeometry.bigHVectPseudofunctor_mapComp_hom_app B S hS (U := U) (V := V) (W := W) f g M
      have key := Stacks.AlgebraicGeometry.frobeniusVectPullbackIso_comp_inv_app p ((Stacks.AlgebraicGeometry.BigHOver.toScheme B S hS).map g)
        ((Stacks.AlgebraicGeometry.BigHOver.toScheme B S hS).map f) (Stacks.AlgebraicGeometry.isInCharacteristic_bigHOver B S hS p hpS W)
        (Stacks.AlgebraicGeometry.isInCharacteristic_bigHOver B S hS p hpS V) (Stacks.AlgebraicGeometry.isInCharacteristic_bigHOver B S hS p hpS U) M
      exact (congrArg (fun t ↦ _ ≫ t) e₁).trans (key.trans
        (congrArg (fun t ↦ (Stacks.AlgebraicGeometry.frobeniusPullback _ p _).map t ≫ _) e₂).symm))


/-- **The two contractions through an identity of sheaves of rings, read at a site functor equal
to the identity**, compared with Mathlib's `CategoryTheory.SheafOfModules.pullbackId`.  All the
data is a parameter, so that the equations identifying the site functor and the two morphisms with
identities may be substituted. -/
lemma _root_.Stacks.SheafOfModules.pullbackComp_id_trans_eqToHom_trans_id_comp
    {C : Type*} [Category C] {J : GrothendieckTopology C} {S R : Sheaf J RingCat.{u}}
    [∀ X, HasWeakSheafify (J.over X) AddCommGrpCat.{u}]
    [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (F : C ⥤ C) [Functor.IsContinuous F J J] [Functor.IsContinuous (F ⋙ F) J J]
    (hF : F = 𝟭 C)
    (ι : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J J).obj R)
    (c : R ⟶ (F.sheafPushforwardContinuous RingCat.{u} J J).obj R)
    (ρ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J J).obj S)
    {_ : (_root_.SheafOfModules.pushforward.{u} ι).IsRightAdjoint}
    {_ : (_root_.SheafOfModules.pushforward.{u} c).IsRightAdjoint}
    {_ : (_root_.SheafOfModules.pushforward.{u} ρ).IsRightAdjoint}
    (hc : HEq c (𝟙 R)) (hρ : HEq ρ (𝟙 S))
    (h : _root_.SheafOfModules.pullback.{u} (F := F ⋙ F)
        (ι ≫ (F.sheafPushforwardContinuous RingCat.{u} J J).map c) =
      _root_.SheafOfModules.pullback.{u} (F := F ⋙ F)
        (ρ ≫ (F.sheafPushforwardContinuous RingCat.{u} J J).map ι))
    (hcid : _root_.SheafOfModules.pullback.{u} c = _root_.SheafOfModules.pullback.{u} (F := 𝟭 C)
      (𝟙 R))
    (hρid : _root_.SheafOfModules.pullback.{u} ρ = _root_.SheafOfModules.pullback.{u} (F := 𝟭 C)
      (𝟙 S))
    (θc : _root_.SheafOfModules.pullback.{u} c ⟶ 𝟭 _)
    (hθc : θc = (eqToIso hcid ≪≫ _root_.SheafOfModules.pullbackId.{u} R).hom)
    (θρ : 𝟭 _ ⟶ _root_.SheafOfModules.pullback.{u} ρ)
    (hθρ : θρ = (eqToIso hρid ≪≫ _root_.SheafOfModules.pullbackId.{u} S).inv)
    (N : _root_.SheafOfModules.{u} S) :
    (_root_.SheafOfModules.pullbackComp.{u} ι c).hom.app N ≫ (eqToHom h).app N ≫
        (_root_.SheafOfModules.pullbackComp.{u} ρ ι).inv.app N =
      θc.app ((_root_.SheafOfModules.pullback.{u} ι).obj N) ≫
        (_root_.SheafOfModules.pullback.{u} ι).map (θρ.app N) := by
  subst hθc hθρ
  subst hF
  obtain rfl := eq_of_heq hc
  obtain rfl := eq_of_heq hρ
  have h₁ := NatTrans.congr_app (congrArg Iso.hom (_root_.SheafOfModules.pullback_comp_id.{u} ι)) N
  have h₂ := NatTrans.congr_app (congrArg Iso.inv (_root_.SheafOfModules.pullback_id_comp.{u} ι)) N
  simp only [Iso.trans_hom, Iso.trans_inv, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_inv, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.rightUnitor_hom_app, Functor.leftUnitor_inv_app, Category.id_comp] at h₁ h₂
  have he : (eqToHom h).app N = 𝟙 _ := rfl
  have he₁ : (eqToIso hcid).hom = 𝟙 _ := rfl
  have he₂ : (eqToIso hρid).inv = 𝟙 _ := rfl
  rw [h₁, h₂, he, Iso.trans_hom, Iso.trans_inv, he₁, he₂]
  simp only [Category.comp_id, Category.id_comp]
  exact congrArg (_ ≫ ·) (Category.id_comp _)

/-- **The stage bridge at the identity.** -/
lemma _root_.Stacks.AlgebraicGeometry.frobeniusStageExtendScalarsPullbackIso_id_hom_app (X : Scheme.{u})
    (hX : IsInCharacteristic X p) (n : ℕ)
    (N : _root_.SheafOfModules.{u} (Stacks.AlgebraicGeometry.Scheme.ringSheafOnOpens X)) :
    (Stacks.AlgebraicGeometry.frobeniusStageExtendScalarsPullbackIso p (𝟙 X) hX hX n).hom.app N =
      (Stacks.AlgebraicGeometry.frobeniusColimitPullbackId X p hX).hom.app ((Stacks.AlgebraicGeometry.frobeniusStageExtendScalars X p hX n).obj N) ≫
        (Stacks.AlgebraicGeometry.frobeniusStageExtendScalars X p hX n).map
          ((Scheme.Modules.pullbackId X).inv.app N) := by
  rw [Stacks.AlgebraicGeometry.frobeniusStageExtendScalarsPullbackIso_hom_app]
  exact Stacks.SheafOfModules.pullbackComp_id_trans_eqToHom_trans_id_comp
    (TopologicalSpace.Opens.map (𝟙 (X : TopCat))) rfl _ _ _
    (heq_of_eq (Stacks.AlgebraicGeometry.frobeniusColimitStructureSheafHom_id X p hX)) HEq.rfl
    (congrArg (fun φ => _root_.SheafOfModules.pullback.{u} φ)
      (Stacks.AlgebraicGeometry.frobeniusColimitι_comp_frobeniusColimitStructureSheafHom p (𝟙 X) hX hX n))
    (by rw [Stacks.AlgebraicGeometry.frobeniusColimitStructureSheafHom_id]; exact rfl) rfl
    _ rfl _ (by rw [Iso.trans_inv]; exact (Category.comp_id _).symm) N

/-- **The stage bridge of vector bundles at the identity**, in the form of the unit coherence of a
strong transformation. -/
lemma _root_.Stacks.AlgebraicGeometry.frobeniusStageFunctorPullbackIso_id_inv_comp (X : Scheme.{u}) (hX : IsInCharacteristic X p)
    (n : ℕ) (E : (Stacks.AlgebraicGeometry.Scheme.Vect X)) :
    (Stacks.AlgebraicGeometry.frobeniusStageFunctorPullbackIso p (𝟙 X) hX hX n).inv.app E ≫
        (Stacks.AlgebraicGeometry.frobeniusColimitVectorBundlesPullbackId X p hX).hom.app
          ((Stacks.AlgebraicGeometry.frobeniusStageFunctor X p hX n).obj E) =
      (Stacks.AlgebraicGeometry.frobeniusStageFunctor X p hX n).map ((Stacks.AlgebraicGeometry.Scheme.Vect.pullbackId X).hom.app E) := by
  rw [← cancel_epi ((Stacks.AlgebraicGeometry.frobeniusStageFunctorPullbackIso p (𝟙 X) hX hX n).hom.app E),
    Iso.hom_inv_id_app_assoc]
  apply ObjectProperty.hom_ext
  have key := Stacks.AlgebraicGeometry.frobeniusStageExtendScalarsPullbackIso_id_hom_app p X hX n E.obj
  rw [ObjectProperty.FullSubcategory.comp_hom]
  change _ = (Stacks.AlgebraicGeometry.frobeniusStageExtendScalarsPullbackIso p (𝟙 X) hX hX n).hom.app E.obj ≫
    (Stacks.AlgebraicGeometry.frobeniusStageExtendScalars X p hX n).map ((Scheme.Modules.pullbackId X).hom.app E.obj)
  rw [key, Category.assoc]
  exact (Category.comp_id _).symm.trans (congrArg (_ ≫ ·)
    (Iso.inv_hom_id_map ((Scheme.Modules.pullbackId X).app E.obj)
      (Stacks.AlgebraicGeometry.frobeniusStageExtendScalars X p hX n)).symm)

/-- **The stage bridge of vector bundles is compatible with composition**, in the form of inverses
evaluated at an object. -/
lemma _root_.Stacks.AlgebraicGeometry.frobeniusStageFunctorPullbackIso_comp_inv_app {X Y Z : Scheme.{u}} (g : X ⟶ Y) (h : Y ⟶ Z)
    (hX : IsInCharacteristic X p) (hY : IsInCharacteristic Y p) (hZ : IsInCharacteristic Z p)
    (n : ℕ) (E : (Stacks.AlgebraicGeometry.Scheme.Vect Z)) :
    (Stacks.AlgebraicGeometry.frobeniusStageFunctorPullbackIso p (g ≫ h) hX hZ n).inv.app E ≫
        (Stacks.AlgebraicGeometry.frobeniusColimitVectorBundlesPullbackComp p g h hX hY hZ).inv.app
          ((Stacks.AlgebraicGeometry.frobeniusStageFunctor Z p hZ n).obj E) =
      (Stacks.AlgebraicGeometry.frobeniusStageFunctor X p hX n).map ((Stacks.AlgebraicGeometry.Scheme.Vect.pullbackComp g h).inv.app E) ≫
        (Stacks.AlgebraicGeometry.frobeniusStageFunctorPullbackIso p g hX hY n).inv.app ((Stacks.AlgebraicGeometry.Scheme.Vect.pullback h).obj E) ≫
        (Stacks.AlgebraicGeometry.frobeniusColimitVectorBundlesPullback p g hX hY).map
          ((Stacks.AlgebraicGeometry.frobeniusStageFunctorPullbackIso p h hY hZ n).inv.app E) := by
  have key := Stacks.AlgebraicGeometry.frobeniusStageFunctorPullbackIso_comp p g h hX hY hZ n E
  rw [← cancel_epi ((Stacks.AlgebraicGeometry.frobeniusColimitVectorBundlesPullbackComp p g h hX hY hZ).hom.app
      ((Stacks.AlgebraicGeometry.frobeniusStageFunctor Z p hZ n).obj E) ≫
    (Stacks.AlgebraicGeometry.frobeniusStageFunctorPullbackIso p (g ≫ h) hX hZ n).hom.app E)]
  conv_rhs => rw [key]
  simp

include hpS in
/-- The identity comparison of the pseudofunctor of Stacks Tag 0EXE at `U`, evaluated at an
object, is `frobeniusColimitVectorBundlesPullbackId`. -/
lemma _root_.Stacks.AlgebraicGeometry.frobeniusVectorBundlePseudofunctor_mapId_hom_app (U : Stacks.AlgebraicGeometry.BigHOver B S hS)
    (M : (Stacks.AlgebraicGeometry.frobeniusVectorBundlePseudofunctor B S hS p hpS).obj (.mk (op U))) :
    ((Stacks.AlgebraicGeometry.frobeniusVectorBundlePseudofunctor B S hS p hpS).mapId (.mk (op U))).hom.toNatTrans.app M =
      (Stacks.AlgebraicGeometry.frobeniusColimitVectorBundlesPullbackId ((Stacks.AlgebraicGeometry.BigHOver.toScheme B S hS).obj U) p
        (Stacks.AlgebraicGeometry.isInCharacteristic_bigHOver B S hS p hpS U)).hom.app M := by
  apply ObjectProperty.hom_ext
  rfl

include hpS in
/-- The composition comparison of the pseudofunctor of Stacks Tag 0EXE at `g` and `h`, evaluated
at an object, is the inverse of `frobeniusColimitVectorBundlesPullbackComp`. -/
lemma _root_.Stacks.AlgebraicGeometry.frobeniusVectorBundlePseudofunctor_mapComp_hom_app {U V W : Stacks.AlgebraicGeometry.BigHOver B S hS} (g : V ⟶ U)
    (h : W ⟶ V) (M : (Stacks.AlgebraicGeometry.frobeniusVectorBundlePseudofunctor B S hS p hpS).obj (.mk (op U))) :
    ((Stacks.AlgebraicGeometry.frobeniusVectorBundlePseudofunctor B S hS p hpS).mapComp g.op.toLoc
        h.op.toLoc).hom.toNatTrans.app M =
      (Stacks.AlgebraicGeometry.frobeniusColimitVectorBundlesPullbackComp p ((Stacks.AlgebraicGeometry.BigHOver.toScheme B S hS).map h)
        ((Stacks.AlgebraicGeometry.BigHOver.toScheme B S hS).map g) (Stacks.AlgebraicGeometry.isInCharacteristic_bigHOver B S hS p hpS W)
        (Stacks.AlgebraicGeometry.isInCharacteristic_bigHOver B S hS p hpS V)
        (Stacks.AlgebraicGeometry.isInCharacteristic_bigHOver B S hS p hpS U)).inv.app M := by
  apply ObjectProperty.hom_ext
  rfl


include hpS in
/-- `frobeniusVectorBundlePseudofunctor_mapComp_hom_app` for arbitrary composable morphisms
`f`, `g` of `LocallyDiscrete (BigHOver B S hS)ᵒᵖ`. -/
lemma _root_.Stacks.AlgebraicGeometry.frobeniusVectorBundlePseudofunctor_mapComp_hom_app'
    {a b c : LocallyDiscrete (Stacks.AlgebraicGeometry.BigHOver B S hS)ᵒᵖ} (f : a ⟶ b) (g : b ⟶ c)
    (M : (Stacks.AlgebraicGeometry.frobeniusVectorBundlePseudofunctor B S hS p hpS).obj a) :
    ((Stacks.AlgebraicGeometry.frobeniusVectorBundlePseudofunctor B S hS p hpS).mapComp f g).hom.toNatTrans.app M =
      (Stacks.AlgebraicGeometry.frobeniusColimitVectorBundlesPullbackComp p ((Stacks.AlgebraicGeometry.BigHOver.toScheme B S hS).map g.as.unop)
        ((Stacks.AlgebraicGeometry.BigHOver.toScheme B S hS).map f.as.unop)
        (Stacks.AlgebraicGeometry.isInCharacteristic_bigHOver B S hS p hpS c.as.unop)
        (Stacks.AlgebraicGeometry.isInCharacteristic_bigHOver B S hS p hpS b.as.unop)
        (Stacks.AlgebraicGeometry.isInCharacteristic_bigHOver B S hS p hpS a.as.unop)).inv.app M := by
  apply ObjectProperty.hom_ext
  rfl

/-- `bigHVectPseudofunctor_mapComp_hom_app` for arbitrary composable morphisms `f`, `g` of
`LocallyDiscrete (BigHOver B S hS)ᵒᵖ`. -/
lemma _root_.Stacks.AlgebraicGeometry.bigHVectPseudofunctor_mapComp_hom_app'
    {a b c : LocallyDiscrete (Stacks.AlgebraicGeometry.BigHOver B S hS)ᵒᵖ} (f : a ⟶ b) (g : b ⟶ c)
    (M : (Stacks.AlgebraicGeometry.bigHVectPseudofunctor B S hS).obj a) :
    ((Stacks.AlgebraicGeometry.bigHVectPseudofunctor B S hS).mapComp f g).hom.toNatTrans.app M =
      ((Stacks.AlgebraicGeometry.Scheme.Vect.pullbackComp ((Stacks.AlgebraicGeometry.BigHOver.toScheme B S hS).map g.as.unop)
        ((Stacks.AlgebraicGeometry.BigHOver.toScheme B S hS).map f.as.unop)).inv.app M) :=
  ObjectProperty.hom_ext _ (Category.id_comp _)

include hpS in
/-- **The stage-`n` extension of scalars, as a strong transformation** from `U ↦ Vect(U)` to the
pseudofunctor of Stacks Tag 0EXE. -/
def _root_.Stacks.AlgebraicGeometry.bigHStageTrans (n : ℕ) : (Stacks.AlgebraicGeometry.bigHVectPseudofunctor B S hS).StrongTrans
    (Stacks.AlgebraicGeometry.frobeniusVectorBundlePseudofunctor B S hS p hpS) :=
  Stacks.CategoryTheory.Pseudofunctor.catStrongTransOfIsLocallyDiscrete _ _
    (fun a ↦ Stacks.AlgebraicGeometry.frobeniusStageFunctor ((Stacks.AlgebraicGeometry.BigHOver.toScheme B S hS).obj a.as.unop) p
      (Stacks.AlgebraicGeometry.isInCharacteristic_bigHOver B S hS p hpS a.as.unop) n)
    (fun {a b} f ↦ (Stacks.AlgebraicGeometry.frobeniusStageFunctorPullbackIso p ((Stacks.AlgebraicGeometry.BigHOver.toScheme B S hS).map f.as.unop)
      (Stacks.AlgebraicGeometry.isInCharacteristic_bigHOver B S hS p hpS b.as.unop)
      (Stacks.AlgebraicGeometry.isInCharacteristic_bigHOver B S hS p hpS a.as.unop) n).symm)
    (fun a M ↦ by
      obtain ⟨⟨U⟩⟩ := a
      rw [Stacks.AlgebraicGeometry.bigHVectPseudofunctor_mapId_hom_app, Stacks.AlgebraicGeometry.frobeniusVectorBundlePseudofunctor_mapId_hom_app]
      exact Stacks.AlgebraicGeometry.frobeniusStageFunctorPullbackIso_id_inv_comp p _ _ n M)
    (fun {a b c} f g M ↦ by
      rw [Stacks.AlgebraicGeometry.frobeniusVectorBundlePseudofunctor_mapComp_hom_app',
        Stacks.AlgebraicGeometry.bigHVectPseudofunctor_mapComp_hom_app']
      exact Stacks.AlgebraicGeometry.frobeniusStageFunctorPullbackIso_comp_inv_app p _ _ _ _ _ n M)

end AlgebraicGeometry

end
