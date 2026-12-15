module

public import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.NatIsoSquare
public import StacksFrontier.AlgebraicGeometry.Spaces.SpacesBaseChangeAssoc
public import StacksFrontier.AlgebraicGeometry.Spaces.SpacesEtaleModelHomComp
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedPushforward.BaseChangeCompositionOnRingedTopoi

/-!
# The cocycle identity for composition on spaces-étale models

For composable morphisms `f : X ⟶ Y`, `g : Y ⟶ Z`, `h : Z ⟶ W` of algebraic spaces, the
composition isomorphisms `Lf^* ∘ Lg^* ≅ L(f ≫ g)^*` of
`AlgebraicGeometry.Space.spacesEtaleModelDerivedPullbackCompIso` on the `Type u`-presented models
of the ringed spaces-étale sites satisfy the cocycle identity: the two identifications of
`Lf^* ∘ Lg^* ∘ Lh^*` with `L(f ≫ g ≫ h)^*` agree.  Together with
`AlgebraicGeometry.Space.spacesEtaleModelDerivedPullbackIdIso` this makes `X ↦ D(𝒪_X)`,
`f ↦ Lf^*` a pseudofunctor on the models.

The proof goes through the layers in which the composition isomorphism is built.

* The base changes `V ↦ V ×_Y X` on the small models: the cocycle identity of
  `AlgebraicGeometry.Space.smallModelBaseChangeComp` is that of the spaces-étale base change
  (`AlgebraicGeometry.Space.spacesBaseChange_comp_assoc`, Stacks 03G2, part (2)), transported
  through the equivalences with the small models.
* Direct images: they are restrictions of sections along the base changes, so their cocycle
  identity is the previous one evaluated in a sheaf of modules.
* Inverse images: they are left adjoint to the direct images, and the composition isomorphisms
  are the adjoint mates (`CategoryTheory.Adjunction.leftAdjointCompIso_assoc`).
* Derived pullbacks: the composition isomorphism is pinned down by its compatibility with the
  comparison maps `Lf^* ∘ Q ⟶ Q ∘ f^*`, and the cocycle identity passes through the universal
  property of the left derived functor
  (`Stacks.Cohomology.DerivedBaseChangeComposition.leftDerived_comparison_assoc`).

## Main results

* `AlgebraicGeometry.Space.smallModelBaseChangeComp_assoc`,
  `AlgebraicGeometry.Space.spacesEtaleModelPushforwardComp_assoc`,
  `AlgebraicGeometry.Space.spacesEtaleModelPullbackComp_assoc`: the cocycle identities on the
  sites, on direct images and on inverse images.
* `AlgebraicGeometry.Space.spacesEtaleModelDerivedPullbackCompIso_assoc`: **the cocycle identity
  for derived pullback on the models.**

## References

* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 0D6D](https://stacks.math.columbia.edu/tag/0D6D)
-/

attribute [local instance high]
  Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

attribute [local instance]
  Stacks.AlgebraicGeometry.Space.hasLeftDerivedFunctor_pullbackOnHomotopy_spacesEtaleModelHom

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory.Adjunction

variable {C₀ C₁ C₂ : Type*} [Category* C₀] [Category* C₁] [Category* C₂]

/-- Replacing the right adjoint of the target of a mate by an isomorphic one: the composition
isomorphism of left adjoints induced by `e : G₂₁ ⋙ G₁₀ ≅ G₂₀'`, followed by the comparison of the
left adjoint `F₀₂'` of `G₂₀'` with a left adjoint `F₀₂` of `G₂₀ ≅ G₂₀'`, is the composition
isomorphism induced by `e ≪≫ φ`. -/
theorem _root_.Stacks.CategoryTheory.Adjunction.leftAdjointCompIso_trans_leftAdjointUniq_ofNatIsoRight_symm
    {F₀₁ : C₀ ⥤ C₁} {F₁₂ : C₁ ⥤ C₂} {F₀₂ F₀₂' : C₀ ⥤ C₂}
    {G₁₀ : C₁ ⥤ C₀} {G₂₁ : C₂ ⥤ C₁} {G₂₀ G₂₀' : C₂ ⥤ C₀}
    (adj₀₁ : F₀₁ ⊣ G₁₀) (adj₁₂ : F₁₂ ⊣ G₂₁) (adj₀₂ : F₀₂ ⊣ G₂₀) (adj₀₂' : F₀₂' ⊣ G₂₀')
    (e : G₂₁ ⋙ G₁₀ ≅ G₂₀') (φ : G₂₀' ≅ G₂₀) :
    leftAdjointCompIso adj₀₁ adj₁₂ adj₀₂' e ≪≫
        (adj₀₂.leftAdjointUniq (adj₀₂'.ofNatIsoRight φ)).symm =
      leftAdjointCompIso adj₀₁ adj₁₂ adj₀₂ (e ≪≫ φ) := by
  refine Iso.ext ((Iso.inv_eq_inv _ _).mp ?_)
  apply (conjugateEquiv (adj₀₁.comp adj₁₂) adj₀₂).injective
  rw [Iso.trans_inv, Iso.symm_inv, ← conjugateEquiv_comp (adj₀₁.comp adj₁₂) adj₀₂' adj₀₂,
    conjugateEquiv_leftAdjointCompIso_inv, conjugateEquiv_leftAdjointCompIso_inv,
    Stacks.Mates.conjugateEquiv_leftAdjointUniq_ofNatIsoRight_hom, Iso.trans_hom]

end CategoryTheory.Adjunction

namespace AlgebraicGeometry.Space

universe u

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y Z W : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W)

/-- **The cocycle identity for base change on the models** (Stacks 03G2, part (2)): the two
identifications of the threefold iterated base change on the small models with the base change
along `f ≫ g ≫ h` agree.  This is `AlgebraicGeometry.Space.spacesBaseChange_comp_assoc`
transported through the equivalences with the small models. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.smallModelBaseChangeComp_assoc :
    Functor.isoWhiskerRight (Stacks.AlgebraicGeometry.Space.smallModelBaseChangeComp B S hS g h)
          (Stacks.AlgebraicGeometry.Space.smallModelBaseChange B S hS f) ≪≫ Stacks.AlgebraicGeometry.Space.smallModelBaseChangeComp B S hS f (g ≫ h) =
      Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (Stacks.AlgebraicGeometry.Space.smallModelBaseChange B S hS h)
          (Stacks.AlgebraicGeometry.Space.smallModelBaseChangeComp B S hS f g) ≪≫
        Stacks.AlgebraicGeometry.Space.smallModelBaseChangeComp B S hS (f ≫ g) h := by
  refine Iso.ext (NatTrans.ext (funext fun V => ?_))
  have hb := congrArg
    (fun e => e.hom.app ((equivSmallModel.{u} (Stacks.AlgebraicGeometry.Space.SpacesEtale B S hS W)).inverse.obj V))
    (Stacks.AlgebraicGeometry.Space.spacesBaseChange_comp_assoc B S hS f g h)
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    Functor.associator_hom_app, eqToIso.hom, eqToHom_refl, Category.id_comp,
    Category.comp_id] at hb ⊢
  simp only [Stacks.AlgebraicGeometry.Space.smallModelBaseChangeComp, NatIso.ofComponents_hom_app, Iso.trans_hom,
    Functor.mapIso_hom, Iso.symm_hom, Iso.app_inv, Iso.app_hom, Functor.comp_map,
    Functor.comp_obj, Equivalence.inv_fun_map]
  simp only [← Functor.map_comp, Category.assoc]
  congr 1
  have hnat := (Stacks.AlgebraicGeometry.Space.spacesBaseChange_comp B S hS f g).hom.naturality
    ((equivSmallModel.{u} (Stacks.AlgebraicGeometry.Space.SpacesEtale B S hS Z)).unitIso.inv.app
      ((Stacks.AlgebraicGeometry.Space.spacesBaseChange B S hS h).functor.obj
        ((equivSmallModel.{u} (Stacks.AlgebraicGeometry.Space.SpacesEtale B S hS W)).inverse.obj V)))
  simp only [Functor.comp_map] at hnat
  rw [← reassoc_of% hnat, ← hb]
  simp only [Functor.map_comp, Category.assoc, Equivalence.unit]
  rw [← Functor.map_comp_assoc (Stacks.AlgebraicGeometry.Space.spacesBaseChange B S hS f).functor
      ((equivSmallModel.{u} (Stacks.AlgebraicGeometry.Space.SpacesEtale B S hS Y)).unitIso.hom.app _),
    Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp]

/-- The composition isomorphism of the direct images along the morphisms of models, in the
order in which they compose as right adjoints: `g_* ∘ f_* ≅ (f ≫ g)_*`. -/
def _root_.Stacks.AlgebraicGeometry.Space.spacesEtaleModelPushforwardComp :
    (Stacks.AlgebraicGeometry.Space.spacesEtaleModelHom B S hS f).pushforwardTopos ⋙
        (Stacks.AlgebraicGeometry.Space.spacesEtaleModelHom B S hS g).pushforwardTopos ≅
      (Stacks.AlgebraicGeometry.Space.spacesEtaleModelHom B S hS (f ≫ g)).pushforwardTopos :=
  (Stacks.AlgebraicGeometry.RingedToposSiteHom.pushforwardToposCompIso (Stacks.AlgebraicGeometry.Space.spacesEtaleModelHom B S hS f)
      (Stacks.AlgebraicGeometry.Space.spacesEtaleModelHom B S hS g)).symm ≪≫
    (Stacks.AlgebraicGeometry.Space.spacesEtaleModelPushforwardCompIso B S hS f g).symm

/-- **The cocycle identity for direct images on the models**: the two identifications of
`h_* ∘ g_* ∘ f_*` with `(f ≫ g ≫ h)_*` agree.  On sections both are restriction along the
two composites of the composition isomorphisms of the base changes, which agree by
`AlgebraicGeometry.Space.smallModelBaseChangeComp_assoc`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.spacesEtaleModelPushforwardComp_assoc :
    Functor.isoWhiskerLeft (Stacks.AlgebraicGeometry.Space.spacesEtaleModelHom B S hS f).pushforwardTopos
          (Stacks.AlgebraicGeometry.Space.spacesEtaleModelPushforwardComp B S hS g h) ≪≫
        Stacks.AlgebraicGeometry.Space.spacesEtaleModelPushforwardComp B S hS f (g ≫ h) =
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (Stacks.AlgebraicGeometry.Space.spacesEtaleModelPushforwardComp B S hS f g)
          (Stacks.AlgebraicGeometry.Space.spacesEtaleModelHom B S hS h).pushforwardTopos ≪≫
        Stacks.AlgebraicGeometry.Space.spacesEtaleModelPushforwardComp B S hS (f ≫ g) h := by
  have hc : ∀ V : SmallModel.{u} (Stacks.AlgebraicGeometry.Space.SpacesEtale B S hS W),
      (Stacks.AlgebraicGeometry.Space.smallModelBaseChangeComp B S hS f (g ≫ h)).inv.app V ≫
          (Stacks.AlgebraicGeometry.Space.smallModelBaseChange B S hS f).map ((Stacks.AlgebraicGeometry.Space.smallModelBaseChangeComp B S hS g h).inv.app V) =
        (Stacks.AlgebraicGeometry.Space.smallModelBaseChangeComp B S hS (f ≫ g) h).inv.app V ≫
          (Stacks.AlgebraicGeometry.Space.smallModelBaseChangeComp B S hS f g).inv.app
            ((Stacks.AlgebraicGeometry.Space.smallModelBaseChange B S hS h).obj V) := by
    intro V
    have := congrArg (fun e => e.inv.app V) (Stacks.AlgebraicGeometry.Space.smallModelBaseChangeComp_assoc B S hS f g h)
    simpa using this
  apply Iso.ext
  apply NatTrans.ext
  funext M
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  ext x
  let P : (SmallModel.{u} (Stacks.AlgebraicGeometry.Space.SpacesEtale B S hS X))ᵒᵖ ⥤ AddCommGrpCat.{u} := M.val.presheaf
  change (P.map ((Stacks.AlgebraicGeometry.Space.smallModelBaseChange B S hS f).map
      ((Stacks.AlgebraicGeometry.Space.smallModelBaseChangeComp B S hS g h).inv.app U.unop)).op ≫
      P.map ((Stacks.AlgebraicGeometry.Space.smallModelBaseChangeComp B S hS f (g ≫ h)).inv.app U.unop).op) x =
    (P.map ((Stacks.AlgebraicGeometry.Space.smallModelBaseChangeComp B S hS f g).inv.app
      ((Stacks.AlgebraicGeometry.Space.smallModelBaseChange B S hS h).obj U.unop)).op ≫
      P.map ((Stacks.AlgebraicGeometry.Space.smallModelBaseChangeComp B S hS (f ≫ g) h).inv.app U.unop).op) x
  rw [← P.map_comp, ← P.map_comp, ← op_comp, ← op_comp, hc U.unop]


attribute [local instance] Stacks.AlgebraicGeometry.RingedSite.hasSheafCompose_forget₂_ringCat

/-- The composition isomorphism of the inverse images along the morphisms of models,
`f^* ∘ g^* ≅ (f ≫ g)^*`: the composition isomorphism of inverse images of morphisms of ringed
topoi, followed by `AlgebraicGeometry.Space.spacesEtaleModelPullbackCompIso`. -/
def _root_.Stacks.AlgebraicGeometry.Space.spacesEtaleModelPullbackComp :
    (Stacks.AlgebraicGeometry.Space.spacesEtaleModelHom B S hS g).pullbackTopos ⋙ (Stacks.AlgebraicGeometry.Space.spacesEtaleModelHom B S hS f).pullbackTopos ≅
      (Stacks.AlgebraicGeometry.Space.spacesEtaleModelHom B S hS (f ≫ g)).pullbackTopos :=
  Stacks.AlgebraicGeometry.RingedToposSiteHom.pullbackToposCompIso (Stacks.AlgebraicGeometry.Space.spacesEtaleModelHom B S hS f)
      (Stacks.AlgebraicGeometry.Space.spacesEtaleModelHom B S hS g) ≪≫
    (Stacks.AlgebraicGeometry.Space.spacesEtaleModelPullbackCompIso B S hS f g).symm

/-- The composition isomorphism of inverse images on the models is the adjoint mate of the
composition isomorphism `AlgebraicGeometry.Space.spacesEtaleModelPushforwardComp` of direct
images. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.spacesEtaleModelPullbackComp_eq_leftAdjointCompIso :
    Stacks.AlgebraicGeometry.Space.spacesEtaleModelPullbackComp B S hS f g =
      Adjunction.leftAdjointCompIso
        (Stacks.AlgebraicGeometry.Space.spacesEtaleModelHom B S hS g).pullbackPushforwardAdjunctionTopos
        (Stacks.AlgebraicGeometry.Space.spacesEtaleModelHom B S hS f).pullbackPushforwardAdjunctionTopos
        (Stacks.AlgebraicGeometry.Space.spacesEtaleModelHom B S hS (f ≫ g)).pullbackPushforwardAdjunctionTopos
        (Stacks.AlgebraicGeometry.Space.spacesEtaleModelPushforwardComp B S hS f g) :=
  Stacks.CategoryTheory.Adjunction.leftAdjointCompIso_trans_leftAdjointUniq_ofNatIsoRight_symm _ _ _ _ _ _

/-- **The cocycle identity for inverse images on the models**: the two identifications of
`f^* ∘ g^* ∘ h^*` with `(f ≫ g ≫ h)^*` agree.  Both sides are adjoint mates, so this is the
cocycle identity `AlgebraicGeometry.Space.spacesEtaleModelPushforwardComp_assoc` for direct
images. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.spacesEtaleModelPullbackComp_assoc :
    Functor.isoWhiskerLeft (Stacks.AlgebraicGeometry.Space.spacesEtaleModelHom B S hS h).pullbackTopos
          (Stacks.AlgebraicGeometry.Space.spacesEtaleModelPullbackComp B S hS f g) ≪≫
        Stacks.AlgebraicGeometry.Space.spacesEtaleModelPullbackComp B S hS (f ≫ g) h =
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (Stacks.AlgebraicGeometry.Space.spacesEtaleModelPullbackComp B S hS g h)
          (Stacks.AlgebraicGeometry.Space.spacesEtaleModelHom B S hS f).pullbackTopos ≪≫
        Stacks.AlgebraicGeometry.Space.spacesEtaleModelPullbackComp B S hS f (g ≫ h) := by
  simp only [Stacks.AlgebraicGeometry.Space.spacesEtaleModelPullbackComp_eq_leftAdjointCompIso]
  exact Adjunction.leftAdjointCompIso_assoc _ _ _ _ _ _ _ _ _ _
    (Stacks.AlgebraicGeometry.Space.spacesEtaleModelPushforwardComp_assoc B S hS f g h)

open Stacks.Cohomology.DerivedPullbackPushforwardAdjunction
  Stacks.Cohomology.DerivedPullbackOnRingedTopoi Stacks.Cohomology.DerivedPullbackCompositionOnTopoi
  Stacks.Cohomology.DerivedBaseChangeComposition

attribute [local instance] HasDerivedCategory.standard

/-- **The composition isomorphism of derived pullbacks on the models is the canonical one**:
followed by the comparison `L(f ≫ g)^* ∘ Q ⟶ Q ∘ (f ≫ g)^*`, it is the comparison for `g`, then
the one for `f`, then the composition isomorphism
`AlgebraicGeometry.Space.spacesEtaleModelPullbackComp` of the inverse images. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.spacesEtaleModelDerivedPullbackCompIso_hom_app_comp_derivedPullbackComparison_app
    (K : HomotopyCategory (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf
      (Stacks.AlgebraicGeometry.Space.spacesEtaleModelRingedTopos B S hS Z).O)) (ComplexShape.up ℤ)) :
    (Stacks.AlgebraicGeometry.Space.spacesEtaleModelDerivedPullbackCompIso B S hS f g).hom.app (DerivedCategory.Qh.obj K) ≫
        (derivedPullbackComparison (Stacks.AlgebraicGeometry.Space.spacesEtaleModelHom B S hS (f ≫ g))).app K =
      (derivedPullback (Stacks.AlgebraicGeometry.Space.spacesEtaleModelHom B S hS f)).map
          ((derivedPullbackComparison (Stacks.AlgebraicGeometry.Space.spacesEtaleModelHom B S hS g)).app K) ≫
        (derivedPullbackComparison (Stacks.AlgebraicGeometry.Space.spacesEtaleModelHom B S hS f)).app
          (((Stacks.AlgebraicGeometry.Space.spacesEtaleModelHom B S hS g).pullbackTopos.mapHomotopyCategory
            (ComplexShape.up ℤ)).obj K) ≫
        DerivedCategory.Qh.map ((Functor.mapHomotopyCategoryCompIso
          (Stacks.AlgebraicGeometry.Space.spacesEtaleModelPullbackComp B S hS f g) (ComplexShape.up ℤ)).hom.app K) := by
  have := hasLeftDerivedFunctor_pullbackOnHomotopy
    ((Stacks.AlgebraicGeometry.Space.spacesEtaleModelHom B S hS g).comp (Stacks.AlgebraicGeometry.Space.spacesEtaleModelHom B S hS f))
    ((Stacks.AlgebraicGeometry.Space.isMorphismOfSites_spacesEtaleModelHom B S hS g).comp
      (Stacks.AlgebraicGeometry.Space.isMorphismOfSites_spacesEtaleModelHom B S hS f))
  have h1 := derivedPullbackCompComparison_app_comp_derivedPullbackComparison_app
    (Stacks.AlgebraicGeometry.Space.spacesEtaleModelHom B S hS f) (Stacks.AlgebraicGeometry.Space.spacesEtaleModelHom B S hS g) K
  have h2 : (derivedPullbackIsoOfPullbackIso _ _
        (Stacks.AlgebraicGeometry.Space.spacesEtaleModelPullbackCompIso B S hS f g)).inv.app (DerivedCategory.Qh.obj K) ≫
        (derivedPullbackComparison (Stacks.AlgebraicGeometry.Space.spacesEtaleModelHom B S hS (f ≫ g))).app K =
      (derivedPullbackComparison
          ((Stacks.AlgebraicGeometry.Space.spacesEtaleModelHom B S hS g).comp (Stacks.AlgebraicGeometry.Space.spacesEtaleModelHom B S hS f))).app K ≫
        DerivedCategory.Qh.map ((Stacks.Homology.mapHomotopyCategoryIso
          (Stacks.AlgebraicGeometry.Space.spacesEtaleModelPullbackCompIso B S hS f g) (ComplexShape.up ℤ)).inv.app K) :=
    Functor.leftDerivedNatTrans_app _ _ _ _ (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) _ K
  have h3 : (Functor.mapHomotopyCategoryCompIso (Stacks.AlgebraicGeometry.Space.spacesEtaleModelPullbackComp B S hS f g)
        (ComplexShape.up ℤ)).hom.app K =
      (pullbackOnHomotopyCompIso (Stacks.AlgebraicGeometry.Space.spacesEtaleModelHom B S hS f)
          (Stacks.AlgebraicGeometry.Space.spacesEtaleModelHom B S hS g)).hom.app K ≫
        (Stacks.Homology.mapHomotopyCategoryIso (Stacks.AlgebraicGeometry.Space.spacesEtaleModelPullbackCompIso B S hS f g)
          (ComplexShape.up ℤ)).inv.app K := by
    rcases K with ⟨K⟩
    change (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map
        ((Functor.mapHomologicalComplexCompIso (Stacks.AlgebraicGeometry.Space.spacesEtaleModelPullbackComp B S hS f g)
          (ComplexShape.up ℤ)).hom.app K) =
      (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map
          ((Functor.mapHomologicalComplexCompIso (Stacks.AlgebraicGeometry.RingedToposSiteHom.pullbackToposCompIso
            (Stacks.AlgebraicGeometry.Space.spacesEtaleModelHom B S hS f) (Stacks.AlgebraicGeometry.Space.spacesEtaleModelHom B S hS g))
              (ComplexShape.up ℤ)).hom.app K) ≫
        (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map
          ((NatTrans.mapHomologicalComplex (Stacks.AlgebraicGeometry.Space.spacesEtaleModelPullbackCompIso B S hS f g).inv
            (ComplexShape.up ℤ)).app K)
    rw [← Functor.map_comp]
    congr 1
  simp only [Stacks.AlgebraicGeometry.Space.spacesEtaleModelDerivedPullbackCompIso, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Category.assoc, h2, derivedPullbackCompIso_hom]
  rw [reassoc_of% h1, h3, Functor.map_comp]

/-- **The cocycle identity for derived pullback on the models**: for composable morphisms
`f`, `g`, `h` of algebraic spaces, the two identifications of `Lf^* ∘ Lg^* ∘ Lh^*` with
`L(f ≫ g ≫ h)^*` built from `AlgebraicGeometry.Space.spacesEtaleModelDerivedPullbackCompIso`
agree. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.spacesEtaleModelDerivedPullbackCompIso_assoc :
    Functor.whiskerLeft (derivedPullback (Stacks.AlgebraicGeometry.Space.spacesEtaleModelHom B S hS h))
          (Stacks.AlgebraicGeometry.Space.spacesEtaleModelDerivedPullbackCompIso B S hS f g).hom ≫
        (Stacks.AlgebraicGeometry.Space.spacesEtaleModelDerivedPullbackCompIso B S hS (f ≫ g) h).hom =
      (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (Stacks.AlgebraicGeometry.Space.spacesEtaleModelDerivedPullbackCompIso B S hS g h).hom
          (derivedPullback (Stacks.AlgebraicGeometry.Space.spacesEtaleModelHom B S hS f)) ≫
        (Stacks.AlgebraicGeometry.Space.spacesEtaleModelDerivedPullbackCompIso B S hS f (g ≫ h)).hom :=
  leftDerived_comparison_assoc (derivedPullbackComparison (Stacks.AlgebraicGeometry.Space.spacesEtaleModelHom B S hS h))
    (derivedPullbackComparison (Stacks.AlgebraicGeometry.Space.spacesEtaleModelHom B S hS g))
    (derivedPullbackComparison (Stacks.AlgebraicGeometry.Space.spacesEtaleModelHom B S hS f))
    (derivedPullbackComparison (Stacks.AlgebraicGeometry.Space.spacesEtaleModelHom B S hS (g ≫ h)))
    (derivedPullbackComparison (Stacks.AlgebraicGeometry.Space.spacesEtaleModelHom B S hS (f ≫ g)))
    (derivedPullbackComparison (Stacks.AlgebraicGeometry.Space.spacesEtaleModelHom B S hS ((f ≫ g) ≫ h)))
    (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))
    (Functor.mapHomotopyCategoryCompIso (Stacks.AlgebraicGeometry.Space.spacesEtaleModelPullbackComp B S hS g h) _).hom
    (Functor.mapHomotopyCategoryCompIso (Stacks.AlgebraicGeometry.Space.spacesEtaleModelPullbackComp B S hS f g) _).hom
    (Functor.mapHomotopyCategoryCompIso (Stacks.AlgebraicGeometry.Space.spacesEtaleModelPullbackComp B S hS (f ≫ g) h) _).hom
    (Functor.mapHomotopyCategoryCompIso (Stacks.AlgebraicGeometry.Space.spacesEtaleModelPullbackComp B S hS f (g ≫ h)) _).hom
    _ _ _ _
    (Stacks.AlgebraicGeometry.Space.spacesEtaleModelDerivedPullbackCompIso_hom_app_comp_derivedPullbackComparison_app B S hS g h)
    (Stacks.AlgebraicGeometry.Space.spacesEtaleModelDerivedPullbackCompIso_hom_app_comp_derivedPullbackComparison_app B S hS f g)
    (Stacks.AlgebraicGeometry.Space.spacesEtaleModelDerivedPullbackCompIso_hom_app_comp_derivedPullbackComparison_app B S hS
      (f ≫ g) h)
    (Stacks.AlgebraicGeometry.Space.spacesEtaleModelDerivedPullbackCompIso_hom_app_comp_derivedPullbackComparison_app B S hS
      f (g ≫ h))
    (mapHomotopyCategoryCompIso_assoc _ _ _ _
      (congrArg Iso.hom (Stacks.AlgebraicGeometry.Space.spacesEtaleModelPullbackComp_assoc B S hS f g h)) _)

end AlgebraicGeometry.Space

end
