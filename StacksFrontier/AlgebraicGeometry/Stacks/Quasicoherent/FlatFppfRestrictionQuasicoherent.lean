module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocalOnCover.Quasicoherence
public import StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentDenseSubsite
public import StacksFrontier.CategoryTheory.Sites.Localization.SlicePostContinuous
public import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.BaseOpenCoverQuasicoherence
public import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.BaseFullyFaithful
public import StacksFrontier.AlgebraicGeometry.Descent.SectionsPullbackComparison.Comparison
public import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.AssociatedModuleBaseChangeFinalSections
public import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.SheafFlatBaseChangeFlatObjects
public import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.FppfSheafFromSheafFlatBaseChange
public import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.LiftedFppfFamilyFromDescent
public import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.LiftedSectionsOfSheafifiedComparison
public import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.SheafFlatBaseChangePropertySheafified
public import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.DerivedFlatFppfRestriction
public import StacksFrontier.CategoryTheory.Sites.Cohomology.FibredCategory.RingedToposOfAFibredCategory
public import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.ModulePullback
public import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherentTopologiesTwo.TopologyIndependence

/-!
# The restriction of `LQCoh^fbc` to the flat-fppf site is quasi-coherent (Stacks 07B1 (2)(b))

Let `𝒳` be an algebraic stack and `F` a module on its fppf site lying in `LQCoh^fbc(𝒪_𝒳)`, with
the flat base change property of **Stacks 0762** read with the pullback of sheaves (the class
`AlgebraicGeometry.Stack.lqcohSheafFbcFppfModules`).  This file proves
**Stacks 07B1** (2)(b): the restriction `g^{-1}F` of `F` to the flat-fppf site of **Stacks 0787**
is a quasi-coherent module on that ringed site (**Stacks 03DL**).

## The argument

Fix a flat object `y` over the scheme `V`, and a quasi-coherent `𝒪_V`-module `𝓕` with
`𝓕^a ≅ F|_{V_ét}` (local quasi-coherence).  For a flat `z ⟶ y` over `g : W ⟶ V`, the comparison
map of **Stacks 06WC** induces an isomorphism of sheaves along `z ⟶ y`, both ends being flat
objects (`AlgebraicGeometry.Stack.isIso_sheafifiedRestrictComparison_of_flatObject`), so the
identification of **Stacks 076T**, `AlgebraicGeometry.Stack.liftedSectionsIsoOfSheafified`,
gives `F(z) ≅ Γ(W, g^*𝓕)`, naturally in `z` by its cocycle condition.  This file proves that the
identification is *linear* (`AlgebraicGeometry.Stack.liftedSectionsIsoOfSheafified_hom_smul`), so
the localization of `g^{-1}F` at `y` is, as a sheaf of modules, the restriction of the associated
module `𝓕^a` of the big fppf site of `V` along the functor `(z ⟶ y) ↦ (W ⟶ V)`, which is
continuous and cocontinuous.  `𝓕^a` is quasi-coherent (**Stacks 03DV**), restriction along such a
functor preserves quasi-coherence, and quasi-coherence is local (**Stacks 03DN**).

## Main results

* `AlgebraicGeometry.Stack.liftedSectionsIsoOfSheafified_hom_smul`: the identification of
  sections of Stacks 076T is linear.
* `AlgebraicGeometry.Stack.subcategorySliceModuleIso`: the localization at a flat object `y` of
  the restriction of `F` is the restriction of the associated module of the quasi-coherent module
  below `y`.
* `AlgebraicGeometry.Stack.FlatFppf.isQuasicoherentOnSite_moduleRestriction`: **Stacks 07B1**
  (2)(b).

## References

* [Stacks Project, Tag 07B1](https://stacks.math.columbia.edu/tag/07B1)
* [Stacks Project, Tag 076T](https://stacks.math.columbia.edu/tag/076T)
* [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u v w

/-- Restricting a sheaf of modules along two continuous functors in turn is restricting its
underlying presheaf of modules along their composite. -/
def _root_.Stacks.CategoryTheory.SheafOfModules.pushforwardPushforwardValIso {C₁ C₂ C₃ : Type*}
    [Category C₁] [Category C₂] [Category C₃] {J₁ : GrothendieckTopology C₁}
    {J₂ : GrothendieckTopology C₂} {J₃ : GrothendieckTopology C₃} (G₂ : C₁ ⥤ C₂) (G₁ : C₂ ⥤ C₃)
    [G₂.IsContinuous J₁ J₂]
    [G₁.IsContinuous J₂ J₃] {R : Sheaf J₃ RingCat.{u}} (M : SheafOfModules.{u} R) :
    ((SheafOfModules.pushforward.{u} (F := G₂) (𝟙 ((G₂.sheafPushforwardContinuous RingCat.{u}
      J₁ J₂).obj ((G₁.sheafPushforwardContinuous RingCat.{u} J₂ J₃).obj R)))).obj
        ((SheafOfModules.pushforward.{u} (F := G₁)
          (𝟙 ((G₁.sheafPushforwardContinuous RingCat.{u} J₂ J₃).obj R))).obj M)).val ≅
      (PresheafOfModules.pushforward₀ (G₂ ⋙ G₁) R.obj).obj M.val :=
  PresheafOfModules.isoMk (fun _ => Iso.refl _)

namespace AlgebraicGeometry.Stack

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (E : Stacks.AlgebraicGeometry.BigEtaleSite.{u}) (h : E.cutoff = B.cutoff)
  (S : Scheme.{u}) (hS : B.Contains S)
  {𝒳 : Type v} [Category.{w} 𝒳] (p : 𝒳 ⥤ Stacks.AlgebraicGeometry.BigFppfOver B S hS) (hp : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids p))

section Steps

/-- The morphism of abelian presheaves underlying a morphism of presheaves of modules is linear
on sections. -/
theorem _root_.Stacks.CategoryTheory.PresheafOfModules.toPresheaf_map_app_smul {C : Type*} [Category C]
    {R : Cᵒᵖ ⥤ RingCat.{u}}
    {P Q : PresheafOfModules.{u} R} (g : P ⟶ Q) (X : Cᵒᵖ) (r : R.obj X) (t : P.obj X) :
    (show Q.obj X from ((PresheafOfModules.toPresheaf R).map g).app X (r • t : P.obj X)) =
      r • (show Q.obj X from ((PresheafOfModules.toPresheaf R).map g).app X t) :=
  (g.app X).hom.map_smul r t

/-- **The identification of the global sections of a small étale restriction is semilinear.** -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.restrictModuleToSmallEtaleFinalIso_inv_smul (z : 𝒳) (τ : GrothendieckTopology B.Schemes)
    (hτ : τ ≤ B.topology)
    (F : PresheafOfModules.{u} (Stacks.AlgebraicGeometry.Stack.ringStructureSheafCore B S hS p hp τ hτ).obj)
    (r : (Stacks.AlgebraicGeometry.Stack.ringStructureSheafCore B S hS p hp τ hτ).obj.obj (op z)) (s : F.obj (op z)) :
    (show (Stacks.AlgebraicGeometry.Stack.restrictModuleToSmallEtale B E h S hS p hp z τ hτ F).obj
        (op (Stacks.AlgebraicGeometry.Stack.smallEtaleFinal B E h S hS p z)) from
      (Stacks.AlgebraicGeometry.Stack.restrictModuleToSmallEtaleFinalIso B E h S hS p hp z τ hτ F).inv (r • s : F.obj (op z))) =
      (show (Stacks.AlgebraicGeometry.SmallEtale.structureSheaf E (p.obj z).left.obj
          (Stacks.AlgebraicGeometry.Stack.contains_base B E h S hS p z)).obj.obj (op (Stacks.AlgebraicGeometry.Stack.smallEtaleFinal B E h S hS p z)) from
        (Stacks.AlgebraicGeometry.Stack.localStructurePresheafIso B E h S hS p hp z τ hτ).inv.app
          (op (Stacks.AlgebraicGeometry.Stack.smallEtaleFinal B E h S hS p z))
          ((Stacks.AlgebraicGeometry.Stack.ringStructureSheafCore B S hS p hp τ hτ).obj.map
            (Stacks.AlgebraicGeometry.Stack.smallEtaleFinalObjectIso B E h S hS p hp z).hom.op r)) •
        (show (Stacks.AlgebraicGeometry.Stack.restrictModuleToSmallEtale B E h S hS p hp z τ hτ F).obj
          (op (Stacks.AlgebraicGeometry.Stack.smallEtaleFinal B E h S hS p z)) from
          (Stacks.AlgebraicGeometry.Stack.restrictModuleToSmallEtaleFinalIso B E h S hS p hp z τ hτ F).inv s) := by
  change F.map (Stacks.AlgebraicGeometry.Stack.smallEtaleFinalObjectIso B E h S hS p hp z).hom.op (r • s) =
    (Stacks.AlgebraicGeometry.Stack.localStructurePresheafIso B E h S hS p hp z τ hτ).hom.app
      (op (Stacks.AlgebraicGeometry.Stack.smallEtaleFinal B E h S hS p z))
      ((Stacks.AlgebraicGeometry.Stack.localStructurePresheafIso B E h S hS p hp z τ hτ).inv.app
        (op (Stacks.AlgebraicGeometry.Stack.smallEtaleFinal B E h S hS p z))
        ((Stacks.AlgebraicGeometry.Stack.ringStructureSheafCore B S hS p hp τ hτ).obj.map
          (Stacks.AlgebraicGeometry.Stack.smallEtaleFinalObjectIso B E h S hS p hp z).hom.op r)) •
      F.map (Stacks.AlgebraicGeometry.Stack.smallEtaleFinalObjectIso B E h S hS p hp z).hom.op s
  rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id_app]
  exact PresheafOfModules.map_smul F _ r s

/-- **The base change identification of the presheaf of Stacks 03DS is linear**, for the
module structures transported from the global sections of the pullbacks. -/
theorem _root_.Stacks.Sites.quasiCoherentPresheafBaseChangeIso_inv_app_smul {T : Scheme.{u}}
    (G : T.Modules)
    [G.IsQuasicoherent] (X : Over T) (A : Over X.left) (r : Γ(A.left, ⊤))
    (m : (Stacks.AlgebraicGeometry.quasiCoherentSectionsPresheaf X.left ((Scheme.Modules.pullback X.hom).obj G) (𝟭 _)).obj
      (op A)) :
    letI := Stacks.AlgebraicGeometry.quasiCoherentSectionsModule X.left ((Scheme.Modules.pullback X.hom).obj G) (𝟭 _)
      (op A)
    letI := Stacks.AlgebraicGeometry.quasiCoherentSectionsModule T G (𝟭 _) (op ((Over.map X.hom).obj A))
    (show (Stacks.AlgebraicGeometry.quasiCoherentSectionsPresheaf T G (𝟭 _)).obj (op ((Over.map X.hom).obj A)) from
      (Stacks.Sites.quasiCoherentPresheafBaseChangeIso G X).inv.app (op A)
        ((show (Stacks.Sites.structurePresheaf X.left (𝟭 _)).obj (op A) from r) • m)) =
      (show (Stacks.Sites.structurePresheaf T (𝟭 _)).obj (op ((Over.map X.hom).obj A)) from r) •
        (show (Stacks.AlgebraicGeometry.quasiCoherentSectionsPresheaf T G (𝟭 _)).obj (op ((Over.map X.hom).obj A)) from
          (Stacks.Sites.quasiCoherentPresheafBaseChangeIso G X).inv.app (op A) m) := by
  let := Stacks.AlgebraicGeometry.quasiCoherentSectionsModule X.left ((Scheme.Modules.pullback X.hom).obj G) (𝟭 _)
      (op A)
  let := Stacks.AlgebraicGeometry.quasiCoherentSectionsModule T G (𝟭 _) (op ((Over.map X.hom).obj A))
  let P := Stacks.AlgebraicGeometry.quasiCoherentPresheaf T G
  let Q := Stacks.AlgebraicGeometry.quasiCoherentPresheaf X.left ((Scheme.Modules.pullback X.hom).obj G)
  have hinv : ∀ n, (Stacks.Sites.quasiCoherentPresheafBaseChangeIso G X).inv.app (op A) n =
      (P.objIso (op ((Over.map X.hom).obj A))).inv
        (((Scheme.Modules.pullbackComp A.hom X.hom).hom.app G).app ⊤
          ((Q.objIso (op A)).hom n)) := fun n => rfl
  change (Stacks.Sites.quasiCoherentPresheafBaseChangeIso G X).inv.app (op A)
      ((Q.objIso (op A)).inv (r • (Q.objIso (op A)).hom m)) =
    (P.objIso (op ((Over.map X.hom).obj A))).inv
      (r • (P.objIso (op ((Over.map X.hom).obj A))).hom
        ((Stacks.Sites.quasiCoherentPresheafBaseChangeIso G X).inv.app (op A) m))
  rw [hinv, hinv, ← ConcreteCategory.comp_apply (Q.objIso (op A)).inv, Iso.inv_hom_id,
    ← ConcreteCategory.comp_apply _ (P.objIso _).hom, Iso.inv_hom_id]
  simp only [ConcreteCategory.id_apply]
  rw [Scheme.Modules.Hom.app_smul]

/-- Restricting a function along the identification of `z` with the object carrying the global
sections of the small étale restriction, and reading it in the small étale structure sheaf,
returns the function itself. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.localStructurePresheafIso_inv_app_final (z : 𝒳) (τ : GrothendieckTopology B.Schemes)
    (hτ : τ ≤ B.topology) (r : (Stacks.AlgebraicGeometry.Stack.ringStructureSheafCore B S hS p hp τ hτ).obj.obj (op z)) :
    (Stacks.AlgebraicGeometry.Stack.localStructurePresheafIso B E h S hS p hp z τ hτ).inv.app
        (op (Stacks.AlgebraicGeometry.Stack.smallEtaleFinal B E h S hS p z))
        ((Stacks.AlgebraicGeometry.Stack.ringStructureSheafCore B S hS p hp τ hτ).obj.map
          (Stacks.AlgebraicGeometry.Stack.smallEtaleFinalObjectIso B E h S hS p hp z).hom.op r) =
      (show (Stacks.AlgebraicGeometry.SmallEtale.structureSheaf E (p.obj z).left.obj
          (Stacks.AlgebraicGeometry.Stack.contains_base B E h S hS p z)).obj.obj (op (Stacks.AlgebraicGeometry.Stack.smallEtaleFinal B E h S hS p z)) from
        r) := by
  have := Stacks.AlgebraicGeometry.Stack.isEquivalence_overPost B S hS p hp z
  let b := Over.post (X := z) (p ⋙ Over.forget (B.obj hS))
  let V0 := (Stacks.AlgebraicGeometry.Stack.smallEtaleInclusion B E h (p.obj z).left.obj (Stacks.AlgebraicGeometry.Stack.contains_base B E h S hS p z)).obj
    (Stacks.AlgebraicGeometry.Stack.smallEtaleFinal B E h S hS p z)
  let e := (IsTerminal.isTerminalObj b.inv V0
    (Stacks.AlgebraicGeometry.Stack.isTerminal_smallEtaleInclusion_obj_final B E h S hS p z)).uniqueUpToIso Over.mkIdTerminal
  let R := (Stacks.AlgebraicGeometry.Stack.baseRingStructureSheaf B (p.obj z).left.obj (p.obj z).left.property τ hτ).obj
  have key : (Stacks.AlgebraicGeometry.Stack.localStructurePresheafIso B E h S hS p hp z τ hτ).inv.app
        (op (Stacks.AlgebraicGeometry.Stack.smallEtaleFinal B E h S hS p z))
        ((Stacks.AlgebraicGeometry.Stack.ringStructureSheafCore B S hS p hp τ hτ).obj.map
          (Stacks.AlgebraicGeometry.Stack.smallEtaleFinalObjectIso B E h S hS p hp z).hom.op r) =
      R.map (b.asEquivalence.counitInv.app V0).op (R.map (b.map e.hom).op r) := rfl
  let m : V0 ⟶ b.obj (Over.mk (𝟙 z)) := b.asEquivalence.counitInv.app V0 ≫ b.map e.hom
  have hc : R.map (b.asEquivalence.counitInv.app V0).op (R.map (b.map e.hom).op r) =
      R.map m.op r :=
    (congrArg (fun φ : R.obj (op (b.obj (Over.mk (𝟙 z)))) ⟶ R.obj (op V0) =>
        ConcreteCategory.hom φ r)
      (R.map_comp (b.map e.hom).op (b.asEquivalence.counitInv.app V0).op)).symm
  have hm : m.left = 𝟙 _ :=
    (Category.comp_id m.left).symm.trans
      ((congrArg (fun t => m.left ≫ t) ((p ⋙ Over.forget (B.obj hS)).map_id z).symm).trans
        (Over.w m))
  have hR : R.map m.op r = (forget₂ CommRingCat RingCat).map
      (Scheme.Γ.map (B.inclusion.map m.left).op) r := rfl
  refine key.trans (hc.trans (hR.trans ?_))
  rw [hm]
  rfl

/-- **The restriction maps of the presheaf of Stacks 03DS are semilinear**, read at an object
of the big fppf site of a scheme `V` and an arrow of schemes over `V` out of it. -/
theorem _root_.Stacks.AlgebraicGeometry.BigFppfOver.sectionsPresheafOfModules_map_smul
    (V : Scheme.{u}) (hV : B.Contains V) (𝓕 : V.Modules) [𝓕.IsQuasicoherent]
    (Y : Stacks.AlgebraicGeometry.BigFppfOver B V hV) (A : Over V) (f : (Over.post B.inclusion).obj Y ⟶ A)
    (c : (Stacks.Sites.structurePresheaf V (𝟭 _)).obj (op A))
    (t : (Stacks.AlgebraicGeometry.quasiCoherentSectionsPresheaf V 𝓕 (𝟭 _)).obj (op A)) :
    letI := Stacks.AlgebraicGeometry.quasiCoherentSectionsModule V 𝓕 (𝟭 _) (op A)
    (show (Stacks.AlgebraicGeometry.BigFppfOver.sectionsPresheafOfModules B V hV 𝓕).obj (op Y) from
      (Stacks.AlgebraicGeometry.quasiCoherentPresheafFunctor V 𝓕).map f.op (c • t)) =
      (show (Stacks.AlgebraicGeometry.BigFppfOver.structureSheaf B V hV).obj.obj (op Y) from
        (Stacks.Sites.structurePresheaf V (𝟭 _)).map f.op c) •
        (show (Stacks.AlgebraicGeometry.BigFppfOver.sectionsPresheafOfModules B V hV 𝓕).obj (op Y) from
          (Stacks.AlgebraicGeometry.quasiCoherentPresheafFunctor V 𝓕).map f.op t) :=
  Stacks.AlgebraicGeometry.quasiCoherentSectionsPresheaf_map_smul V 𝓕 (𝟭 _) f.op c t

/-- **The base change identification of Stacks 03DS followed by a restriction map is
semilinear**, read at an object of the big fppf site of a scheme `V`. -/
theorem _root_.Stacks.AlgebraicGeometry.BigFppfOver.sectionsPresheafOfModules_map_baseChange_smul
    (V : Scheme.{u}) (hV : B.Contains V) (𝓕 : V.Modules) [𝓕.IsQuasicoherent]
    (X : Over V) (A : Over X.left) (Y : Stacks.AlgebraicGeometry.BigFppfOver B V hV)
    (f : (Over.post B.inclusion).obj Y ⟶ (Over.map X.hom).obj A) (c : Γ(A.left, ⊤))
    (t : (Stacks.AlgebraicGeometry.quasiCoherentSectionsPresheaf X.left ((Scheme.Modules.pullback X.hom).obj 𝓕)
      (𝟭 _)).obj (op A)) :
    letI := Stacks.AlgebraicGeometry.quasiCoherentSectionsModule X.left ((Scheme.Modules.pullback X.hom).obj 𝓕) (𝟭 _)
      (op A)
    (show (Stacks.AlgebraicGeometry.BigFppfOver.sectionsPresheafOfModules B V hV 𝓕).obj (op Y) from
      (Stacks.AlgebraicGeometry.quasiCoherentPresheafFunctor V 𝓕).map f.op
        ((Stacks.Sites.quasiCoherentPresheafBaseChangeIso 𝓕 X).inv.app (op A)
          ((show (Stacks.Sites.structurePresheaf X.left (𝟭 _)).obj (op A) from c) • t))) =
      (show (Stacks.AlgebraicGeometry.BigFppfOver.structureSheaf B V hV).obj.obj (op Y) from
        (Stacks.Sites.structurePresheaf V (𝟭 _)).map f.op c) •
        (show (Stacks.AlgebraicGeometry.BigFppfOver.sectionsPresheafOfModules B V hV 𝓕).obj (op Y) from
          (Stacks.AlgebraicGeometry.quasiCoherentPresheafFunctor V 𝓕).map f.op
            ((Stacks.Sites.quasiCoherentPresheafBaseChangeIso 𝓕 X).inv.app (op A) t)) := by
  let := Stacks.AlgebraicGeometry.quasiCoherentSectionsModule X.left ((Scheme.Modules.pullback X.hom).obj 𝓕) (𝟭 _)
    (op A)
  let := Stacks.AlgebraicGeometry.quasiCoherentSectionsModule V 𝓕 (𝟭 _) (op ((Over.map X.hom).obj A))
  exact (congrArg (fun m => (show (Stacks.AlgebraicGeometry.BigFppfOver.sectionsPresheafOfModules B V hV 𝓕).obj (op Y)
      from (Stacks.AlgebraicGeometry.quasiCoherentPresheafFunctor V 𝓕).map f.op m))
      (Stacks.Sites.quasiCoherentPresheafBaseChangeIso_inv_app_smul 𝓕 X A c t)).trans
    (Stacks.AlgebraicGeometry.BigFppfOver.sectionsPresheafOfModules_map_smul B V hV 𝓕 Y _ f c _)

end Steps

section Linear

variable (F : PresheafOfModules.{u} (Stacks.AlgebraicGeometry.Stack.ringStructureSheafCore B S hS p hp (Stacks.AlgebraicGeometry.etaleTopology B)
    (Stacks.AlgebraicGeometry.Stack.etaleTopology_le_topology B)).obj)
  (hlqc : Stacks.AlgebraicGeometry.Stack.IsLocallyQuasicoherent B E h S hS p hp F)

/-- **The identification of sections of Stacks 076T is linear.**  For an arrow `φ : z ⟶ x`
along which the comparison map of Stacks 06WC induces an isomorphism of sheaves, the
identification `F(z) ≅ Γ(W, g^*𝓕)` of `AlgebraicGeometry.Stack.liftedSectionsIsoOfSheafified`
commutes with multiplication by the functions on `W`. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.liftedSectionsIsoOfSheafified_hom_smul {x z : 𝒳} (φ : z ⟶ x)
    (𝓕 : (p.obj x).left.obj.Modules) (h𝓕 : 𝓕.IsQuasicoherent)
    (hMx : Presheaf.IsSheaf (Stacks.AlgebraicGeometry.SmallEtale.topology E (p.obj x).left.obj
        (Stacks.AlgebraicGeometry.Stack.contains_base B E h S hS p x))
      (Stacks.AlgebraicGeometry.Stack.restrictModuleToSmallEtale B E h S hS p hp x (Stacks.AlgebraicGeometry.etaleTopology B)
        (Stacks.AlgebraicGeometry.Stack.etaleTopology_le_topology B) F).presheaf)
    (eU : (Stacks.AlgebraicGeometry.SmallEtale.associatedModule E (p.obj x).left.obj
        (Stacks.AlgebraicGeometry.Stack.contains_base B E h S hS p x)).obj 𝓕 ≅
      ⟨Stacks.AlgebraicGeometry.Stack.restrictModuleToSmallEtale B E h S hS p hp x (Stacks.AlgebraicGeometry.etaleTopology B)
        (Stacks.AlgebraicGeometry.Stack.etaleTopology_le_topology B) F, hMx⟩)
    (hiso : IsIso (Stacks.AlgebraicGeometry.Stack.sheafifiedRestrictComparison B E h S hS p hp F φ (hlqc.2 _).choose))
    (r : (Stacks.AlgebraicGeometry.Stack.ringStructureSheafCore B S hS p hp (Stacks.AlgebraicGeometry.etaleTopology B)
      (Stacks.AlgebraicGeometry.Stack.etaleTopology_le_topology B)).obj.obj (op z)) (s : F.obj (op z)) :
    letI := h𝓕
    (show (Stacks.AlgebraicGeometry.BigFppfOver.sectionsPresheafOfModules B (p.obj x).left.obj (p.obj x).left.property 𝓕).obj
          (op (Over.mk ((p ⋙ Over.forget (B.obj hS)).map φ))) from
      (Stacks.AlgebraicGeometry.Stack.liftedSectionsIsoOfSheafified B E h S hS p hp F hlqc φ 𝓕 h𝓕 hMx eU hiso).hom
        (r • s : F.obj (op z))) =
      (show (Stacks.AlgebraicGeometry.BigFppfOver.structureSheaf B (p.obj x).left.obj (p.obj x).left.property).obj.obj
          (op (Over.mk ((p ⋙ Over.forget (B.obj hS)).map φ))) from r) •
        (show (Stacks.AlgebraicGeometry.BigFppfOver.sectionsPresheafOfModules B (p.obj x).left.obj
            (p.obj x).left.property 𝓕).obj
          (op (Over.mk ((p ⋙ Over.forget (B.obj hS)).map φ))) from
          (Stacks.AlgebraicGeometry.Stack.liftedSectionsIsoOfSheafified B E h S hS p hp F hlqc φ 𝓕 h𝓕 hMx eU hiso).hom s) := by
  let := h𝓕
  -- the names of the five factors of the identification
  let fin := Stacks.AlgebraicGeometry.Stack.smallEtaleFinal B E h S hS p z
  let Wz := (p.obj z).left.obj
  let hWz := Stacks.AlgebraicGeometry.Stack.contains_base B E h S hS p z
  let G := (Scheme.Modules.pullback (B.inclusion.map (p.map φ).left)).obj 𝓕
  let T := (Stacks.AlgebraicGeometry.SmallEtale.toOver E Wz hWz).obj fin
  let X : Over (p.obj x).left.obj := Over.mk (B.inclusion.map (p.map φ).left)
  let e1 := Stacks.AlgebraicGeometry.Stack.restrictModuleToSmallEtaleFinalIso B E h S hS p hp z (Stacks.AlgebraicGeometry.etaleTopology B)
    (Stacks.AlgebraicGeometry.Stack.etaleTopology_le_topology B) F
  let e2 := (Stacks.AlgebraicGeometry.Stack.liftedSmallEtaleIsoOfSheafified B E h S hS p hp F hlqc φ 𝓕 hMx eU hiso).app
    (op fin)
  let e3 := (Stacks.AlgebraicGeometry.SmallEtale.associatedModulePresheafIso E Wz hWz G).app (op fin)
  let e4 := (Stacks.Sites.quasiCoherentPresheafBaseChangeIso 𝓕 X).inv.app (op T)
  let i5 : (Over.post B.inclusion).obj (Over.mk ((p ⋙ Over.forget (B.obj hS)).map φ)) ≅
      (Over.map X.hom).obj T := Over.isoMk (Iso.refl _) (by
        simp [T, fin, X, Stacks.AlgebraicGeometry.Stack.smallEtaleFinal, Stacks.AlgebraicGeometry.SmallEtale.final, Over.post])
  let e5 := (Stacks.AlgebraicGeometry.quasiCoherentPresheafFunctor (p.obj x).left.obj 𝓕).map i5.hom.op
  have hdef : ∀ t : F.obj (op z),
      (Stacks.AlgebraicGeometry.Stack.liftedSectionsIsoOfSheafified B E h S hS p hp F hlqc φ 𝓕 h𝓕 hMx eU hiso).hom t =
        e5 (e4 (e3.hom (e2.hom (e1.inv t)))) := fun t => rfl
  -- the ring element at the final object of the small étale site
  let ρ : (Stacks.AlgebraicGeometry.SmallEtale.structureSheaf E Wz hWz).obj.obj (op fin) :=
    (Stacks.AlgebraicGeometry.Stack.localStructurePresheafIso B E h S hS p hp z (Stacks.AlgebraicGeometry.etaleTopology B)
      (Stacks.AlgebraicGeometry.Stack.etaleTopology_le_topology B)).inv.app (op fin)
      ((Stacks.AlgebraicGeometry.Stack.ringStructureSheafCore B S hS p hp (Stacks.AlgebraicGeometry.etaleTopology B)
        (Stacks.AlgebraicGeometry.Stack.etaleTopology_le_topology B)).obj.map
        (Stacks.AlgebraicGeometry.Stack.smallEtaleFinalObjectIso B E h S hS p hp z).hom.op r)
  have hρ : ρ = (show (Stacks.AlgebraicGeometry.SmallEtale.structureSheaf E Wz hWz).obj.obj (op fin) from r) :=
    Stacks.AlgebraicGeometry.Stack.localStructurePresheafIso_inv_app_final B E h S hS p hp z _ _ r
  have s1 : (show (Stacks.AlgebraicGeometry.Stack.restrictModuleToSmallEtale B E h S hS p hp z (Stacks.AlgebraicGeometry.etaleTopology B)
        (Stacks.AlgebraicGeometry.Stack.etaleTopology_le_topology B) F).obj (op fin) from e1.inv (r • s : F.obj (op z))) =
      ρ • (show (Stacks.AlgebraicGeometry.Stack.restrictModuleToSmallEtale B E h S hS p hp z (Stacks.AlgebraicGeometry.etaleTopology B)
        (Stacks.AlgebraicGeometry.Stack.etaleTopology_le_topology B) F).obj (op fin) from e1.inv s) :=
    Stacks.AlgebraicGeometry.Stack.restrictModuleToSmallEtaleFinalIso_inv_smul B E h S hS p hp z _ _ F r s
  have s2 : ∀ (c : (Stacks.AlgebraicGeometry.SmallEtale.structureSheaf E Wz hWz).obj.obj (op fin))
      (t : (Stacks.AlgebraicGeometry.Stack.restrictModuleToSmallEtale B E h S hS p hp z (Stacks.AlgebraicGeometry.etaleTopology B)
        (Stacks.AlgebraicGeometry.Stack.etaleTopology_le_topology B) F).obj (op fin)),
      (show ((Stacks.AlgebraicGeometry.SmallEtale.associatedModule E Wz hWz).obj G).val.obj (op fin) from
        e2.hom (c • t)) =
        c • (show ((Stacks.AlgebraicGeometry.SmallEtale.associatedModule E Wz hWz).obj G).val.obj (op fin) from
          e2.hom t) := by
    intro c t
    exact Stacks.CategoryTheory.PresheafOfModules.toPresheaf_map_app_smul _ _ c t
  have s3 : ∀ (c : (Stacks.AlgebraicGeometry.SmallEtale.structureSheaf E Wz hWz).obj.obj (op fin))
      (t : ((Stacks.AlgebraicGeometry.SmallEtale.associatedModule E Wz hWz).obj G).val.obj (op fin)),
      (show (Stacks.AlgebraicGeometry.SmallEtale.sectionsPresheafOfModules E Wz hWz G).obj (op fin) from
        e3.hom (c • t)) =
        c • (show (Stacks.AlgebraicGeometry.SmallEtale.sectionsPresheafOfModules E Wz hWz G).obj (op fin) from
          e3.hom t) := by
    intro c t
    exact Stacks.CategoryTheory.PresheafOfModules.toPresheaf_map_app_smul _ _ c t
  let := Stacks.AlgebraicGeometry.quasiCoherentSectionsModule X.left ((Scheme.Modules.pullback X.hom).obj 𝓕) (𝟭 _)
    (op T)
  let := Stacks.AlgebraicGeometry.quasiCoherentSectionsModule (p.obj x).left.obj 𝓕 (𝟭 _) (op ((Over.map X.hom).obj T))
  let := Stacks.AlgebraicGeometry.quasiCoherentSectionsModule (p.obj x).left.obj 𝓕 (𝟭 _)
    (op ((Over.post B.inclusion).obj (Over.mk ((p ⋙ Over.forget (B.obj hS)).map φ))))
  have s4 : ∀ (c : Γ(T.left, ⊤)) (t : (Stacks.AlgebraicGeometry.quasiCoherentSectionsPresheaf X.left
      ((Scheme.Modules.pullback X.hom).obj 𝓕) (𝟭 _)).obj (op T)),
      (show (Stacks.AlgebraicGeometry.quasiCoherentSectionsPresheaf (p.obj x).left.obj 𝓕 (𝟭 _)).obj
          (op ((Over.map X.hom).obj T)) from
        e4 ((show (Stacks.Sites.structurePresheaf X.left (𝟭 _)).obj (op T) from c) • t)) =
        (show (Stacks.Sites.structurePresheaf (p.obj x).left.obj (𝟭 _)).obj
          (op ((Over.map X.hom).obj T)) from c) •
          (show (Stacks.AlgebraicGeometry.quasiCoherentSectionsPresheaf (p.obj x).left.obj 𝓕 (𝟭 _)).obj
            (op ((Over.map X.hom).obj T)) from e4 t) :=
    fun c t => Stacks.Sites.quasiCoherentPresheafBaseChangeIso_inv_app_smul 𝓕 X T c t
  have hring : (show (Stacks.AlgebraicGeometry.BigFppfOver.structureSheaf B (p.obj x).left.obj
            (p.obj x).left.property).obj.obj
          (op (Over.mk ((p ⋙ Over.forget (B.obj hS)).map φ))) from
        (Stacks.Sites.structurePresheaf (p.obj x).left.obj (𝟭 _)).map i5.hom.op
          (show (Stacks.Sites.structurePresheaf (p.obj x).left.obj (𝟭 _)).obj
            (op ((Over.map X.hom).obj T)) from ρ)) =
      (show (Stacks.AlgebraicGeometry.BigFppfOver.structureSheaf B (p.obj x).left.obj (p.obj x).left.property).obj.obj
          (op (Over.mk ((p ⋙ Over.forget (B.obj hS)).map φ))) from r) := by
    change (forget₂ CommRingCat RingCat).map (Scheme.Γ.map (𝟙 _).op) ρ = r
    rw [hρ]
    simp only [op_id, CategoryTheory.Functor.map_id]
    rfl
  have c1 := congrArg (fun t => (show (Stacks.AlgebraicGeometry.BigFppfOver.sectionsPresheafOfModules B (p.obj x).left.obj
      (p.obj x).left.property 𝓕).obj (op (Over.mk ((p ⋙ Over.forget (B.obj hS)).map φ))) from
        e5 (e4 (e3.hom (e2.hom t))))) s1
  let t1 : (Stacks.AlgebraicGeometry.Stack.restrictModuleToSmallEtale B E h S hS p hp z (Stacks.AlgebraicGeometry.etaleTopology B)
    (Stacks.AlgebraicGeometry.Stack.etaleTopology_le_topology B) F).obj (op fin) := e1.inv s
  let t2 : ((Stacks.AlgebraicGeometry.SmallEtale.associatedModule E Wz hWz).obj G).val.obj (op fin) := e2.hom t1
  let t3 : (Stacks.AlgebraicGeometry.SmallEtale.sectionsPresheafOfModules E Wz hWz G).obj (op fin) := e3.hom t2
  have c2 := congrArg (fun t => (show (Stacks.AlgebraicGeometry.BigFppfOver.sectionsPresheafOfModules B (p.obj x).left.obj
      (p.obj x).left.property 𝓕).obj (op (Over.mk ((p ⋙ Over.forget (B.obj hS)).map φ))) from
        e5 (e4 (e3.hom t)))) (s2 ρ t1)
  have c3 := congrArg (fun t => (show (Stacks.AlgebraicGeometry.BigFppfOver.sectionsPresheafOfModules B (p.obj x).left.obj
      (p.obj x).left.property 𝓕).obj (op (Over.mk ((p ⋙ Over.forget (B.obj hS)).map φ))) from
        e5 (e4 t))) (s3 ρ t2)
  have c45 := Stacks.AlgebraicGeometry.BigFppfOver.sectionsPresheafOfModules_map_baseChange_smul B (p.obj x).left.obj
    (p.obj x).left.property 𝓕 X T (Over.mk ((p ⋙ Over.forget (B.obj hS)).map φ)) i5.hom ρ t3
  refine c1.trans ?_
  refine c2.trans ?_
  refine c3.trans ?_
  refine c45.trans ?_
  rw [hdef s]
  congr 1

end Linear

end AlgebraicGeometry.Stack

namespace AlgebraicGeometry.Stack

section SubcategorySlice

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {E : Stacks.AlgebraicGeometry.BigEtaleSite.{u}} {h : E.cutoff = B.cutoff}
  {S : Scheme.{u}} {hS : B.Contains S} {𝒳 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS}
  (P : ObjectProperty 𝒳.val.val.obj) (hP : ∀ x, P x → Stacks.AlgebraicGeometry.Stack.flatObject B S hS 𝒳.val x)
  (F : PresheafOfModules.{u} (Stacks.AlgebraicGeometry.Stack.ringStructureSheafCore B S hS 𝒳.val.val.p
    𝒳.val.isFiberedInGroupoids (Stacks.AlgebraicGeometry.etaleTopology B) (Stacks.AlgebraicGeometry.Stack.etaleTopology_le_topology B)).obj)
  (hF : Stacks.AlgebraicGeometry.Stack.IsLocallyQuasicoherentWithSheafFlatBaseChange B E h S hS 𝒳.val.val.p
    𝒳.val.isFiberedInGroupoids F)
  (y : P.FullSubcategory)
  (d : Stacks.AlgebraicGeometry.Stack.QuasicoherentBelow B E h S hS 𝒳.val.val.p 𝒳.val.isFiberedInGroupoids F y.obj)

/-- For a full subcategory of flat objects of an algebraic stack, the functor localized at an
object `y`: an arrow `z ⟶ y` goes to the morphism of schemes below it, an object of the big site
of the scheme below `y`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Stack.subcategorySliceFunctor : Over y ⥤ Stacks.AlgebraicGeometry.BigFppfOver B (𝒳.val.val.p.obj y.obj).left.obj
    (𝒳.val.val.p.obj y.obj).left.property :=
  Over.post (X := y) (P.ι ⋙ 𝒳.val.val.p ⋙ Over.forget (B.obj hS))

include hP hF in
/-- Along the structure arrow of an object of a full subcategory of flat objects localized at
`y`, the comparison map of Stacks 06WC induces an isomorphism of sheaves: both ends are flat. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.isIso_sheafifiedRestrictComparison_subcategoryOverHom (X : Over y) :
    IsIso (Stacks.AlgebraicGeometry.Stack.sheafifiedRestrictComparison B E h S hS 𝒳.val.val.p 𝒳.val.isFiberedInGroupoids F
      X.hom.hom (hF.1.2 X.left.obj).choose) :=
  Stacks.AlgebraicGeometry.Stack.isIso_sheafifiedRestrictComparison_of_flatObject B E h S hS 𝒳 F hF (hP _ X.left.property)
    (hP _ y.property) X.hom.hom _

/-- The restriction of `F` along the composite of the localization at `y` and the inclusion of
the subcategory, as a presheaf of modules. -/
abbrev _root_.Stacks.AlgebraicGeometry.Stack.subcategorySliceSource :
    PresheafOfModules.{u} ((Over.forget y ⋙ P.ι).op ⋙ (Stacks.AlgebraicGeometry.Stack.ringStructureSheafCore B S hS 𝒳.val.val.p
      𝒳.val.isFiberedInGroupoids (Stacks.AlgebraicGeometry.etaleTopology B) (Stacks.AlgebraicGeometry.Stack.etaleTopology_le_topology B)).obj) :=
  (PresheafOfModules.pushforward₀ (Over.forget y ⋙ P.ι) (Stacks.AlgebraicGeometry.Stack.ringStructureSheafCore B S hS
    𝒳.val.val.p 𝒳.val.isFiberedInGroupoids (Stacks.AlgebraicGeometry.etaleTopology B)
      (Stacks.AlgebraicGeometry.Stack.etaleTopology_le_topology B)).obj).obj F

/-- The ring of `AlgebraicGeometry.Stack.subcategorySliceSource` is the restriction of the
structure sheaf of the big site of the scheme below `y` along the slice functor. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.subcategorySliceRing_eq :
    (Over.forget y ⋙ P.ι).op ⋙ (Stacks.AlgebraicGeometry.Stack.ringStructureSheafCore B S hS 𝒳.val.val.p
      𝒳.val.isFiberedInGroupoids (Stacks.AlgebraicGeometry.etaleTopology B) (Stacks.AlgebraicGeometry.Stack.etaleTopology_le_topology B)).obj =
      (Stacks.AlgebraicGeometry.Stack.subcategorySliceFunctor P y).op ⋙ (Stacks.AlgebraicGeometry.BigFppfOver.structureSheaf B
        (𝒳.val.val.p.obj y.obj).left.obj (𝒳.val.val.p.obj y.obj).left.property).obj :=
  rfl

/-- The restriction along the slice functor of the pullback-sections presheaf of the
quasi-coherent module below `y`, as a presheaf of modules over the same ring as
`AlgebraicGeometry.Stack.subcategorySliceSource`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Stack.subcategorySliceTarget :
    PresheafOfModules.{u} ((Over.forget y ⋙ P.ι).op ⋙ (Stacks.AlgebraicGeometry.Stack.ringStructureSheafCore B S hS 𝒳.val.val.p
      𝒳.val.isFiberedInGroupoids (Stacks.AlgebraicGeometry.etaleTopology B) (Stacks.AlgebraicGeometry.Stack.etaleTopology_le_topology B)).obj) :=
  (PresheafOfModules.pushforward₀ (Stacks.AlgebraicGeometry.Stack.subcategorySliceFunctor P y)
      (Stacks.AlgebraicGeometry.BigFppfOver.structureSheaf B (𝒳.val.val.p.obj y.obj).left.obj
        (𝒳.val.val.p.obj y.obj).left.property).obj ⋙
    PresheafOfModules.restrictScalars (eqToHom (Stacks.AlgebraicGeometry.Stack.subcategorySliceRing_eq P y))).obj
    (@Stacks.AlgebraicGeometry.BigFppfOver.sectionsPresheafOfModules B (𝒳.val.val.p.obj y.obj).left.obj
      (𝒳.val.val.p.obj y.obj).left.property d.val d.isQuasicoherent)

/-- **The sections of `F` over the objects of the subcategory over `y` are the sections of the
associated module of the quasi-coherent module below `y`**, as presheaves of abelian groups:
the identification of Stacks 076T (`AlgebraicGeometry.Stack.liftedSectionsIsoOfSheafified`),
natural by its cocycle condition. -/
def _root_.Stacks.AlgebraicGeometry.Stack.subcategorySliceSectionsIso :
    (Stacks.AlgebraicGeometry.Stack.subcategorySliceSource P F y).presheaf ≅ (Stacks.AlgebraicGeometry.Stack.subcategorySliceTarget P F y d).presheaf :=
  NatIso.ofComponents (fun X => Stacks.AlgebraicGeometry.Stack.liftedSectionsIsoOfSheafified B E h S hS 𝒳.val.val.p
      𝒳.val.isFiberedInGroupoids F hF.1 X.unop.hom.hom d.val d.isQuasicoherent d.isSheaf
      d.iso (Stacks.AlgebraicGeometry.Stack.isIso_sheafifiedRestrictComparison_subcategoryOverHom P hP F hF y X.unop))
    (fun {X Y} f => by
      have hφ' : Y.unop.hom.hom = f.unop.left.hom ≫ X.unop.hom.hom :=
        (congrArg (fun g => g.hom) (Over.w f.unop)).symm
      exact Stacks.AlgebraicGeometry.Stack.liftedSectionsCocycleOfSheafified_of_factorFourSquare B E h S hS 𝒳.val.val.p
        𝒳.val.isFiberedInGroupoids (Stacks.AlgebraicGeometry.Stack.liftedSectionsFactorFourSquareOfSheafified_of_compat B E h S
          hS 𝒳.val.val.p 𝒳.val.isFiberedInGroupoids
          (Stacks.AlgebraicGeometry.Stack.associatedModuleBaseChangeFinalSectionsCompat B E h S hS 𝒳.val.val.p
            𝒳.val.isFiberedInGroupoids)) F hF.1 d.val d.isQuasicoherent d.isSheaf d.iso
        f.unop.left.hom X.unop.hom.hom Y.unop.hom.hom hφ'
        (Stacks.AlgebraicGeometry.Stack.isIso_sheafifiedRestrictComparison_subcategoryOverHom P hP F hF y X.unop)
        (Stacks.AlgebraicGeometry.Stack.isIso_sheafifiedRestrictComparison_subcategoryOverHom P hP F hF y Y.unop))

/-- The isomorphism `AlgebraicGeometry.Stack.subcategorySliceSectionsIso` is linear
(`AlgebraicGeometry.Stack.liftedSectionsIsoOfSheafified_hom_smul`): it is an isomorphism of
presheaves of modules. -/
def _root_.Stacks.AlgebraicGeometry.Stack.subcategorySliceModuleIso : Stacks.AlgebraicGeometry.Stack.subcategorySliceSource P F y ≅ Stacks.AlgebraicGeometry.Stack.subcategorySliceTarget P F y d :=
  haveI : IsIso (PresheafOfModules.homMk (M₁ := Stacks.AlgebraicGeometry.Stack.subcategorySliceSource P F y)
      (M₂ := Stacks.AlgebraicGeometry.Stack.subcategorySliceTarget P F y d)
      (Stacks.AlgebraicGeometry.Stack.subcategorySliceSectionsIso P hP F hF y d).hom (fun X r m =>
      Stacks.AlgebraicGeometry.Stack.liftedSectionsIsoOfSheafified_hom_smul B E h S hS 𝒳.val.val.p
        𝒳.val.isFiberedInGroupoids F hF.1 X.unop.hom.hom d.val d.isQuasicoherent d.isSheaf
        d.iso (Stacks.AlgebraicGeometry.Stack.isIso_sheafifiedRestrictComparison_subcategoryOverHom P hP F hF y X.unop) r m)) := by
    rw [← isIso_iff_of_reflects_iso _ (PresheafOfModules.toPresheaf _)]
    exact (inferInstance : IsIso (Stacks.AlgebraicGeometry.Stack.subcategorySliceSectionsIso P hP F hF y d).hom)
  asIso (PresheafOfModules.homMk (M₁ := Stacks.AlgebraicGeometry.Stack.subcategorySliceSource P F y)
      (M₂ := Stacks.AlgebraicGeometry.Stack.subcategorySliceTarget P F y d)
      (Stacks.AlgebraicGeometry.Stack.subcategorySliceSectionsIso P hP F hF y d).hom (fun X r m =>
      Stacks.AlgebraicGeometry.Stack.liftedSectionsIsoOfSheafified_hom_smul B E h S hS 𝒳.val.val.p
        𝒳.val.isFiberedInGroupoids F hF.1 X.unop.hom.hom d.val d.isQuasicoherent d.isSheaf
        d.iso (Stacks.AlgebraicGeometry.Stack.isIso_sheafifiedRestrictComparison_subcategoryOverHom P hP F hF y X.unop) r m))

end SubcategorySlice

end AlgebraicGeometry.Stack

namespace AlgebraicGeometry.Stack.FlatFppf

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (E : Stacks.AlgebraicGeometry.BigEtaleSite.{u}) (h : E.cutoff = B.cutoff)
  (S : Scheme.{u}) (hS : B.Contains S) (𝒳 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS)

/-- The functor from the flat-fppf site of an algebraic stack to the big fppf site of schemes
sending a flat object to the scheme below it. -/
abbrev _root_.Stacks.AlgebraicGeometry.Stack.FlatFppf.baseFunctor : Stacks.AlgebraicGeometry.Stack.FlatFppf B S hS 𝒳 ⥤ B.Schemes :=
  Stacks.AlgebraicGeometry.Stack.FlatFppf.inclusion B S hS 𝒳 ⋙ 𝒳.val.val.p ⋙ Over.forget (B.obj hS)

/-- The functor to schemes is continuous for the flat-fppf topology and the fppf topology. -/
instance _root_.Stacks.AlgebraicGeometry.Stack.FlatFppf.isContinuous_baseFunctor :
    (Stacks.AlgebraicGeometry.Stack.FlatFppf.baseFunctor B S hS 𝒳).IsContinuous (Stacks.AlgebraicGeometry.Stack.FlatFppf.topology B S hS 𝒳) B.topology := by
  have := Stacks.AlgebraicGeometry.Stack.FlatFppf.isContinuous_inclusion_topology B S hS 𝒳
  have : 𝒳.val.val.p.IsFibered := 𝒳.val.isFiberedInGroupoids.isFibered
  have := Stacks.Sites.FibredCategory.isContinuous_inheritedTopology_of_isFibered
    𝒳.val.val.p (B.topology.over (B.obj hS))
  have : (𝒳.val.val.p ⋙ Over.forget (B.obj hS)).IsContinuous
      (Stacks.AlgebraicGeometry.Stack.associatedTopology B S hS 𝒳.val.val.p B.topology) B.topology :=
    Functor.isContinuous_comp _ _ _ (B.topology.over (B.obj hS)) _
  exact Functor.isContinuous_comp _ _ _ (Stacks.AlgebraicGeometry.Stack.associatedTopology B S hS 𝒳.val.val.p B.topology) _

/-- The functor to schemes is cocontinuous for the flat-fppf topology and the fppf topology. -/
instance _root_.Stacks.AlgebraicGeometry.Stack.FlatFppf.isCocontinuous_baseFunctor :
    (Stacks.AlgebraicGeometry.Stack.FlatFppf.baseFunctor B S hS 𝒳).IsCocontinuous (Stacks.AlgebraicGeometry.Stack.FlatFppf.topology B S hS 𝒳) B.topology := by
  have := Stacks.AlgebraicGeometry.Stack.FlatFppf.isCocontinuous_inclusion_topology B S hS 𝒳
  have : 𝒳.val.val.p.IsFibered := 𝒳.val.isFiberedInGroupoids.isFibered
  have := Stacks.Sites.FibredCategory.isCocontinuous_inheritedTopology_of_isFibered
    𝒳.val.val.p (B.topology.over (B.obj hS))
  have : (𝒳.val.val.p ⋙ Over.forget (B.obj hS)).IsCocontinuous
      (Stacks.AlgebraicGeometry.Stack.associatedTopology B S hS 𝒳.val.val.p B.topology) B.topology :=
    isCocontinuous_comp _ _ _ (B.topology.over (B.obj hS))
  exact isCocontinuous_comp _ _ _ (Stacks.AlgebraicGeometry.Stack.associatedTopology B S hS 𝒳.val.val.p B.topology)

section Slice

variable (y : Stacks.AlgebraicGeometry.Stack.FlatFppf B S hS 𝒳)

/-- The slice functor is continuous. -/
instance _root_.Stacks.AlgebraicGeometry.Stack.FlatFppf.isContinuous_sliceFunctor :
    (Stacks.AlgebraicGeometry.Stack.subcategorySliceFunctor (Stacks.AlgebraicGeometry.Stack.FlatFppf.objectProperty B S hS 𝒳) y).IsContinuous ((Stacks.AlgebraicGeometry.Stack.FlatFppf.topology B S hS 𝒳).over y)
      (Stacks.AlgebraicGeometry.BigFppfOver.baseOverTopology B (𝒳.val.val.p.obj y.obj).left.obj
        (𝒳.val.val.p.obj y.obj).left.property .fppf) :=
  Stacks.CategoryTheory.Functor.isContinuous_overPost (Stacks.AlgebraicGeometry.Stack.FlatFppf.topology B S hS 𝒳) B.topology (Stacks.AlgebraicGeometry.Stack.FlatFppf.baseFunctor B S hS 𝒳) y

/-- The slice functor is cocontinuous. -/
instance _root_.Stacks.AlgebraicGeometry.Stack.FlatFppf.isCocontinuous_sliceFunctor :
    (Stacks.AlgebraicGeometry.Stack.subcategorySliceFunctor (Stacks.AlgebraicGeometry.Stack.FlatFppf.objectProperty B S hS 𝒳) y).IsCocontinuous
      ((Stacks.AlgebraicGeometry.Stack.FlatFppf.topology B S hS 𝒳).over y)
      (Stacks.AlgebraicGeometry.BigFppfOver.baseOverTopology B (𝒳.val.val.p.obj y.obj).left.obj
        (𝒳.val.val.p.obj y.obj).left.property .fppf) :=
  inferInstanceAs ((Over.post (X := y) (Stacks.AlgebraicGeometry.Stack.FlatFppf.baseFunctor B S hS 𝒳)).IsCocontinuous
    ((Stacks.AlgebraicGeometry.Stack.FlatFppf.topology B S hS 𝒳).over y) (B.topology.over ((Stacks.AlgebraicGeometry.Stack.FlatFppf.baseFunctor B S hS 𝒳).obj y)))

/-- The localizations of the slice functor are continuous. -/
instance _root_.Stacks.AlgebraicGeometry.Stack.FlatFppf.isContinuous_overPost_sliceFunctor (X : Over y) :
    (Over.post (X := X) (Stacks.AlgebraicGeometry.Stack.subcategorySliceFunctor (Stacks.AlgebraicGeometry.Stack.FlatFppf.objectProperty B S hS 𝒳) y)).IsContinuous
      (((Stacks.AlgebraicGeometry.Stack.FlatFppf.topology B S hS 𝒳).over y).over X)
      ((Stacks.AlgebraicGeometry.BigFppfOver.baseOverTopology B (𝒳.val.val.p.obj y.obj).left.obj
        (𝒳.val.val.p.obj y.obj).left.property .fppf).over
          ((Stacks.AlgebraicGeometry.Stack.subcategorySliceFunctor (Stacks.AlgebraicGeometry.Stack.FlatFppf.objectProperty B S hS 𝒳) y).obj X)) :=
  Stacks.CategoryTheory.Functor.isContinuous_overPost _ _ (Stacks.AlgebraicGeometry.Stack.subcategorySliceFunctor (Stacks.AlgebraicGeometry.Stack.FlatFppf.objectProperty B S hS 𝒳) y) X

/-- The structure sheaf of the flat-fppf site, localized at `y`, is the restriction of the
structure sheaf of the big fppf site of the scheme below `y` along the slice functor. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.FlatFppf.ringSheaf_over_obj_eq :
    ((Stacks.SheafOfModules.Tensor.ringSheaf.{u + 1, u, u} (Stacks.AlgebraicGeometry.Stack.FlatFppf.structureSheaf B S hS 𝒳)).over y).obj =
      (Stacks.AlgebraicGeometry.Stack.subcategorySliceFunctor (Stacks.AlgebraicGeometry.Stack.FlatFppf.objectProperty B S hS 𝒳) y).op ⋙
        (Stacks.AlgebraicGeometry.FibredSite.baseRingStructureSheaf B (𝒳.val.val.p.obj y.obj).left.obj
          (𝒳.val.val.p.obj y.obj).left.property .fppf).obj :=
  rfl

/-- **The restriction along the slice functor of the associated module of a quasi-coherent
module on the scheme below `y` is quasi-coherent.** -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.FlatFppf.isQuasicoherentOnSite_sliceRestriction (𝓕 : (𝒳.val.val.p.obj y.obj).left.obj.Modules)
    [𝓕.IsQuasicoherent] :
    (Stacks.SheafOfModules.IsQuasicoherentOnSite ((Stacks.SheafOfModules.restrictAlongContinuous (J := (Stacks.AlgebraicGeometry.Stack.FlatFppf.topology B S hS 𝒳).over y)
      (Stacks.AlgebraicGeometry.Stack.subcategorySliceFunctor (Stacks.AlgebraicGeometry.Stack.FlatFppf.objectProperty B S hS 𝒳) y) (Stacks.AlgebraicGeometry.FibredSite.baseRingStructureSheaf B
        (𝒳.val.val.p.obj y.obj).left.obj (𝒳.val.val.p.obj y.obj).left.property .fppf)).obj
      (Stacks.AlgebraicGeometry.BigFppfOver.sectionsSheafOfModules B (𝒳.val.val.p.obj y.obj).left.obj
        (𝒳.val.val.p.obj y.obj).left.property .fppf 𝓕))) :=
  Stacks.SheafOfModules.isQuasicoherentOnSite_restriction
    (Stacks.AlgebraicGeometry.Stack.subcategorySliceFunctor (Stacks.AlgebraicGeometry.Stack.FlatFppf.objectProperty B S hS 𝒳) y) _ _
    (Stacks.SheafOfModules.IsQuasicoherentOnSite.of_iso
      (Stacks.AlgebraicGeometry.BigFppfOver.baseAssociatedModuleIsoSectionsSheaf B _ _ .fppf 𝓕)
      (Stacks.AlgebraicGeometry.BigFppfOver.isQuasicoherentOnSite_baseAssociatedModule_of_isQuasicoherent B _ _ .fppf 𝓕
        inferInstance))

end Slice

section SliceIso

variable {B E h S hS 𝒳} (F : Stacks.AlgebraicGeometry.Stack.fppfModules B S hS 𝒳)
  (hF : Stacks.AlgebraicGeometry.Stack.lqcohSheafFbcFppfModules.{u, _, u} B E h S hS 𝒳 F)
  (y : Stacks.AlgebraicGeometry.Stack.FlatFppf B S hS 𝒳)
  (d : Stacks.AlgebraicGeometry.Stack.QuasicoherentBelow B E h S hS 𝒳.val.val.p 𝒳.val.isFiberedInGroupoids F.val y.obj)

include hF in
/-- **Stacks 07B1 (2)(b), localized at a flat object.**  The restriction to the flat-fppf site,
localized at a flat object `y`, of a module in `LQCoh^fbc(𝒪_𝒳)` (with the flat base change
property of Stacks 0762 read with the pullback of sheaves) is quasi-coherent. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.FlatFppf.isQuasicoherentOnSite_over_moduleRestriction :
    (Stacks.SheafOfModules.IsQuasicoherentOnSite (((Stacks.AlgebraicGeometry.Stack.FlatFppf.moduleRestriction B S hS 𝒳).obj F).over y)) := by
  obtain ⟨d⟩ := Stacks.AlgebraicGeometry.Stack.nonempty_quasicoherentBelow B E h S hS 𝒳.val.val.p 𝒳.val.isFiberedInGroupoids
    F.val hF.1 y.obj
  have := d.isQuasicoherent
  have := Stacks.AlgebraicGeometry.Stack.FlatFppf.isQuasicoherentOnSite_sliceRestriction B S hS 𝒳 y d.val
  exact Stacks.SheafOfModules.isQuasicoherentOnSite_of_restrictionIso
    (Stacks.AlgebraicGeometry.Stack.subcategorySliceFunctor (Stacks.AlgebraicGeometry.Stack.FlatFppf.objectProperty B S hS 𝒳) y)
    (Stacks.AlgebraicGeometry.FibredSite.baseRingStructureSheaf B (𝒳.val.val.p.obj y.obj).left.obj
      (𝒳.val.val.p.obj y.obj).left.property .fppf) _ (Stacks.AlgebraicGeometry.Stack.FlatFppf.ringSheaf_over_obj_eq B S hS 𝒳 y)
    (Stacks.AlgebraicGeometry.BigFppfOver.sectionsSheafOfModules B (𝒳.val.val.p.obj y.obj).left.obj
      (𝒳.val.val.p.obj y.obj).left.property .fppf d.val) _
    ((@Stacks.CategoryTheory.SheafOfModules.pushforwardPushforwardValIso _ _ _ _ _ _ _ _ _ (Over.forget y)
      (Stacks.AlgebraicGeometry.Stack.FlatFppf.inclusion B S hS 𝒳) _ (Stacks.AlgebraicGeometry.Stack.FlatFppf.isContinuous_inclusion_topology B S hS 𝒳) _ F) ≪≫
      Stacks.AlgebraicGeometry.Stack.subcategorySliceModuleIso (Stacks.AlgebraicGeometry.Stack.FlatFppf.objectProperty B S hS 𝒳) (fun _ hx => hx) F.val hF y d)

end SliceIso

section Restriction

variable {B E h S hS 𝒳} (F : Stacks.AlgebraicGeometry.Stack.fppfModules B S hS 𝒳)
  (hF : Stacks.AlgebraicGeometry.Stack.lqcohSheafFbcFppfModules.{u, _, u} B E h S hS 𝒳 F)

include hF in
/-- **Stacks 07B1 (2)(b).**  Let `𝒳` be an algebraic stack and `F` a module in
`LQCoh^fbc(𝒪_𝒳)` — locally quasi-coherent with the flat base change property of Stacks 0762,
read with the pullback of sheaves of `f_{small}^*`.  Then the restriction `g^{-1}F` of `F` to the
flat-fppf site of Stacks 0787 is a quasi-coherent module on that ringed site.

By Stacks 03DN it is enough to check it on the localizations at the flat objects `y`.  There the
sections of `F` over a flat `z ⟶ y`, lying over `W ⟶ V`, are `Γ(W, (W → V)^*𝓕)`, where
`𝓕^a ≅ F|_{V_ét}`: the comparison map of Stacks 06WC is invertible along every arrow between flat
objects (`AlgebraicGeometry.Stack.isIso_sheafifiedRestrictComparison_of_flatObject`), and the
identification of Stacks 076T (`AlgebraicGeometry.Stack.liftedSectionsIsoOfSheafified`) is
natural and linear.  So the localization is the restriction of `𝓕^a` on the big fppf site of
`V`, which is quasi-coherent (Stacks 03DV), along a continuous and cocontinuous functor. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.FlatFppf.isQuasicoherentOnSite_moduleRestriction :
    (Stacks.SheafOfModules.IsQuasicoherentOnSite ((Stacks.AlgebraicGeometry.Stack.FlatFppf.moduleRestriction B S hS 𝒳).obj F)) :=
  (Stacks.SheafOfModules.isQuasicoherentOnSite_iff_exists_cover_isQuasicoherentOnSite _).2
    ⟨Stacks.AlgebraicGeometry.Stack.FlatFppf B S hS 𝒳, fun y => y, fun Y => (Stacks.AlgebraicGeometry.Stack.FlatFppf.topology B S hS 𝒳).superset_covering
      (fun Z _ _ => ⟨Z, ⟨𝟙 Z⟩⟩) ((Stacks.AlgebraicGeometry.Stack.FlatFppf.topology B S hS 𝒳).top_mem Y),
      fun y => Stacks.AlgebraicGeometry.Stack.FlatFppf.isQuasicoherentOnSite_over_moduleRestriction F hF y⟩

end Restriction

end AlgebraicGeometry.Stack.FlatFppf
