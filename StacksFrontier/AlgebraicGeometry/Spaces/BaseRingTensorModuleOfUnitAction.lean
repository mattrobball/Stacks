module

public import StacksFrontier.Algebra.Category.ModuleCat.LeftAdjointOfUnitAction
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PushforwardExactness
public import StacksFrontier.AlgebraicGeometry.Spaces.BaseRingTensorModulePullback

/-!
# A left adjoint `A`-modules ⥤ `𝒪_X`-modules carrying `A` to `𝒪_X` is `𝒪_X ⊗_A -`

Let `X` be an algebraic space, `A` a commutative ring and `Φ : ModuleCat A ⥤ Mod(𝒪_X)` an additive
functor with a right adjoint, together with an isomorphism `θ : Φ(A) ≅ 𝒪_X`. Multiplication by
`a ∈ A` on `A` induces through `Φ` and `θ` an endomorphism of `𝒪_X`, which is multiplication by a
global function; this is a ring map `φ : A →+* Γ(X, 𝒪_X)`
(`Stacks.Cohomology.SiteModules.unitActionGlobalFunctionsHom`, read on the model of the small
étale site). Then `Φ` is the module `𝒪_X ⊗_A -` of Stacks 0D3F for this base-ring datum
(`AlgebraicGeometry.Space.baseRingTensorModuleIsoOfUnitIso`): both right adjoints are global
sections, identified with morphisms out of `𝒪_X`, with the same action of `A`.

## Main definitions

* `Stacks.Cohomology.SiteModules.unitActionGlobalFunctionsHom`: the ring map
  `A →+* Γ(C, O)` given by the action of `A` on `Φ(A) ≅ 𝒪`.
* `AlgebraicGeometry.Space.baseRingTensorModuleIsoOfUnitIso`: `𝒪_X ⊗_A - ≅ Φ`.

## References

* [Stacks Project, Tag 0D3F](https://stacks.math.columbia.edu/tag/0D3F)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace Stacks.Cohomology.SiteModules

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [J.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})] {O : Sheaf J CommRingCat.{u}}
  {A : Type u} [CommRing A] (Φ : ModuleCat.{u} A ⥤ SheafOfModules.{u} (ringSheafOfSite O))
  [Φ.Additive] (θ : Φ.obj (ModuleCat.of A A) ≅ SheafOfModules.unit (ringSheafOfSite O))

omit [J.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})] in
/-- A morphism out of the free module of rank one is multiplication of its value on `1`. -/
theorem unit_hom_val_app_eq_mul {M : SheafOfModules.{u} (ringSheafOfSite O)}
    (v : SheafOfModules.unit (ringSheafOfSite O) ⟶ M) (W : Cᵒᵖ) (c : O.obj.obj W) :
    v.val.app W c = c • v.val.app W (1 : O.obj.obj W) := by
  have h : v.val.app W (c • (1 : O.obj.obj W)) = c • v.val.app W (1 : O.obj.obj W) :=
    map_smul _ _ _
  rwa [smul_eq_mul, mul_one] at h

omit [J.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})] [Φ.Additive] in
/-- Multiplication by `1` on `A` induces the identity of `𝒪`. -/
theorem moduleCatUnitAction_one :
    CategoryTheory.Adjunction.moduleCatUnitAction θ (1 : A) = 𝟙 _ := by
  rw [CategoryTheory.Adjunction.moduleCatUnitAction, one_smul, Φ.map_id, Category.id_comp, Iso.inv_hom_id]

omit [J.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})] [Φ.Additive] in
/-- The endomorphism of `𝒪` induced by multiplication by `a * b` is the one induced by `b`
followed by the one induced by `a`. -/
theorem moduleCatUnitAction_mul (a b : A) :
    CategoryTheory.Adjunction.moduleCatUnitAction θ (a * b) =
      CategoryTheory.Adjunction.moduleCatUnitAction θ b ≫ CategoryTheory.Adjunction.moduleCatUnitAction θ a := by
  have h : (a * b) • 𝟙 (ModuleCat.of A A) = (b • 𝟙 (ModuleCat.of A A)) ≫ (a • 𝟙 _) := by
    rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp, smul_smul]
  simp only [CategoryTheory.Adjunction.moduleCatUnitAction, h, Φ.map_comp, Category.assoc,
    Iso.hom_inv_id_assoc]

omit [J.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})] in
/-- The endomorphism of `𝒪` induced by multiplication by `a + b` is the sum of those induced by
`a` and by `b`. -/
theorem moduleCatUnitAction_add (a b : A) :
    CategoryTheory.Adjunction.moduleCatUnitAction θ (a + b) =
      CategoryTheory.Adjunction.moduleCatUnitAction θ a + CategoryTheory.Adjunction.moduleCatUnitAction θ b := by
  simp only [CategoryTheory.Adjunction.moduleCatUnitAction, add_smul, Φ.map_add, Preadditive.add_comp,
    Preadditive.comp_add]

omit [J.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})] in
/-- Multiplication by `0` on `A` induces the zero endomorphism of `𝒪`. -/
theorem moduleCatUnitAction_zero :
    CategoryTheory.Adjunction.moduleCatUnitAction θ (0 : A) = 0 := by
  simp only [CategoryTheory.Adjunction.moduleCatUnitAction, zero_smul, Φ.map_zero, Limits.zero_comp,
    Limits.comp_zero]

/-- The value on `1` of an endomorphism of the free module of rank one. -/
def unitEndValue (v : SheafOfModules.unit (ringSheafOfSite O) ⟶ SheafOfModules.unit _)
    (W : Cᵒᵖ) : O.obj.obj W :=
  v.val.app W (1 : O.obj.obj W)

omit [J.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})] in
/-- The value on `1` of a composite of endomorphisms of the free module of rank one is the
product of their values on `1`. -/
theorem unitEndValue_comp (v w : SheafOfModules.unit (ringSheafOfSite O) ⟶ SheafOfModules.unit _)
    (W : Cᵒᵖ) : unitEndValue (v ≫ w) W = unitEndValue v W * unitEndValue w W :=
  unit_hom_val_app_eq_mul w W (unitEndValue v W)

/-- **The action of `A` on `Φ(A) ≅ 𝒪` is multiplication by global functions.** The global
function attached to `a` is the value on `1` of the endomorphism of `𝒪` induced by
multiplication by `a`. -/
def unitActionGlobalFunctionsHom : A →+* GlobalFunctionRing O where
  toFun a := ⟨((SheafOfModules.unitHomEquiv _) (CategoryTheory.Adjunction.moduleCatUnitAction θ a)).val,
    ((SheafOfModules.unitHomEquiv _) (CategoryTheory.Adjunction.moduleCatUnitAction θ a)).property⟩
  map_one' := Subtype.ext (funext fun W => by
    change unitEndValue (CategoryTheory.Adjunction.moduleCatUnitAction θ (1 : A)) W = (1 : O.obj.obj W)
    rw [moduleCatUnitAction_one]
    rfl)
  map_mul' a b := Subtype.ext (funext fun W => by
    change unitEndValue (CategoryTheory.Adjunction.moduleCatUnitAction θ (a * b)) W =
      unitEndValue (CategoryTheory.Adjunction.moduleCatUnitAction θ a) W *
        unitEndValue (CategoryTheory.Adjunction.moduleCatUnitAction θ b) W
    rw [moduleCatUnitAction_mul, unitEndValue_comp]
    exact mul_comm _ _)
  map_zero' := Subtype.ext (funext fun W => by
    change unitEndValue (CategoryTheory.Adjunction.moduleCatUnitAction θ (0 : A)) W = (0 : O.obj.obj W)
    rw [moduleCatUnitAction_zero]
    rfl)
  map_add' a b := Subtype.ext (funext fun W => by
    change unitEndValue (CategoryTheory.Adjunction.moduleCatUnitAction θ (a + b)) W =
      unitEndValue (CategoryTheory.Adjunction.moduleCatUnitAction θ a) W +
        unitEndValue (CategoryTheory.Adjunction.moduleCatUnitAction θ b) W
    rw [moduleCatUnitAction_add]
    rfl)

omit [J.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})] in
/-- Multiplication by the global function attached to `a` is the endomorphism of `𝒪` induced by
multiplication by `a`. -/
theorem unitHomEquiv_symm_unitSection_unitActionGlobalFunctionsHom (a : A) :
    (SheafOfModules.unitHomEquiv _).symm (unitSection (unitActionGlobalFunctionsHom Φ θ a)) =
      CategoryTheory.Adjunction.moduleCatUnitAction θ a :=
  (SheafOfModules.unitHomEquiv _).symm_apply_apply _

end Stacks.Cohomology.SiteModules

namespace AlgebraicGeometry.Space

open Stacks.Cohomology.SiteModules

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
  {A : Type u} [CommRing A]

/-- **The inverse of `AlgebraicGeometry.Space.modelSectionsHomEquiv` is linear for any base-ring
datum**: precomposing with an endomorphism `w` of `𝒪_X` that is multiplication by `φ a` on the
model is multiplication by `a`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.modelSectionsHomEquiv_symm_comp_of_map (φ : A →+* Stacks.AlgebraicGeometry.Space.modelGlobalFunctions B S hS X)
    (F : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) (a : A) (w : Stacks.AlgebraicGeometry.Space.unitModule B S hS X.property ⟶
        Stacks.AlgebraicGeometry.Space.unitModule B S hS X.property)
    (hw : (Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquiv B S hS X).functor.map w =
      (SheafOfModules.unitHomEquiv _).symm (unitSection (φ a)))
    (v : Stacks.AlgebraicGeometry.Space.unitModule B S hS X.property ⟶ F) :
    (Stacks.AlgebraicGeometry.Space.modelSectionsHomEquiv B S hS X φ F).symm (w ≫ v) =
      a • (Stacks.AlgebraicGeometry.Space.modelSectionsHomEquiv B S hS X φ F).symm v := by
  refine Eq.trans ?_ (ModuleCat.restrictScalars.smul_def φ
    (M := (globalSectionsFunctor (ringSheafOfSite.{u, u, u}
      (Stacks.AlgebraicGeometry.Space.smallEtaleModelStructureSheaf B S hS X))).obj
        ((Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquiv B S hS X).functor.obj F)) a _).symm
  refine (SheafOfModules.unitHomEquiv
    ((Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquiv B S hS X).functor.obj F)).symm.injective ?_
  refine Eq.trans ?_ (unitHomEquiv_symm_smul
    (R := ringSheafOfSite.{u, u, u} (Stacks.AlgebraicGeometry.Space.smallEtaleModelStructureSheaf B S hS X))
    ((Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquiv B S hS X).functor.obj F) _ _).symm
  have h := fun u : Stacks.AlgebraicGeometry.Space.unitModule B S hS X.property ⟶ F =>
    Equiv.symm_apply_apply (SheafOfModules.unitHomEquiv
      ((Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquiv B S hS X).functor.obj F))
      ((Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquiv B S hS X).functor.map u)
  exact ((h (w ≫ v)).trans ((Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquiv B S hS X).functor.map_comp _ _)).trans
    (congrArg₂ (· ≫ ·) hw (h v).symm)

variable {B S hS X} (Φ : ModuleCat.{u} A ⥤ Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) [Φ.Additive]
  (θ : Φ.obj (ModuleCat.of A A) ≅ Stacks.AlgebraicGeometry.Space.unitModule B S hS X.property)

/-- The restriction of modules to the model of the small étale site is additive. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquiv_functor_additive :
    (Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquiv B S hS X).functor.Additive :=
  Stacks.SheafOfModules.pushforward_additive _

attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquiv_functor_additive

/-- `Φ` followed by the restriction to the model of the small étale site. -/
def _root_.Stacks.AlgebraicGeometry.Space.modelModulesFunctorOf : ModuleCat.{u} A ⥤ SheafOfModules.{u}
    (Stacks.Cohomology.SiteModules.ringSheafOfSite.{u, u, u}
      (Stacks.AlgebraicGeometry.Space.smallEtaleModelStructureSheaf B S hS X)) :=
  Φ ⋙ (Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquiv B S hS X).functor

/-- `Φ` followed by the restriction to the model of the small étale site is additive. -/
instance _root_.Stacks.AlgebraicGeometry.Space.additive_modelModulesFunctorOf : (Stacks.AlgebraicGeometry.Space.modelModulesFunctorOf Φ).Additive where
  map_add {_ _ f g} := by
    change (Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquiv B S hS X).functor.map (Φ.map (f + g)) = _
    rw [Φ.map_add, Functor.map_add]
    rfl

/-- The isomorphism `θ : Φ(A) ≅ 𝒪_X` read on the model of the small étale site. -/
def _root_.Stacks.AlgebraicGeometry.Space.unitIsoOnModel :
    (Stacks.AlgebraicGeometry.Space.modelModulesFunctorOf Φ).obj (ModuleCat.of A A) ≅
      SheafOfModules.unit (ringSheafOfSite.{u, u, u} (Stacks.AlgebraicGeometry.Space.smallEtaleModelStructureSheaf B S hS X)) :=
  (Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquiv B S hS X).functor.mapIso θ

/-- The base-ring datum `A →+* Γ(X, 𝒪_X)` given by the action of `A` on `Φ(A) ≅ 𝒪_X`. -/
def _root_.Stacks.AlgebraicGeometry.Space.unitActionBaseRingHom : A →+* Stacks.AlgebraicGeometry.Space.modelGlobalFunctions B S hS X :=
  unitActionGlobalFunctionsHom (O := Stacks.AlgebraicGeometry.Space.smallEtaleModelStructureSheaf B S hS X)
    (Stacks.AlgebraicGeometry.Space.modelModulesFunctorOf Φ) (Stacks.AlgebraicGeometry.Space.unitIsoOnModel Φ θ)

/-- Read on the model of the small étale site, the endomorphism of `𝒪_X` induced by
multiplication by `a` is multiplication by the global function `unitActionBaseRingHom Φ θ a`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.map_moduleCatUnitAction (a : A) :
    (Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquiv B S hS X).functor.map (Stacks.CategoryTheory.Adjunction.moduleCatUnitAction θ a) =
      (SheafOfModules.unitHomEquiv (SheafOfModules.unit (ringSheafOfSite.{u, u, u}
        (Stacks.AlgebraicGeometry.Space.smallEtaleModelStructureSheaf B S hS X)))).symm
          (unitSection (Stacks.AlgebraicGeometry.Space.unitActionBaseRingHom Φ θ a)) := by
  refine Eq.trans ?_ (unitHomEquiv_symm_unitSection_unitActionGlobalFunctionsHom
    (O := Stacks.AlgebraicGeometry.Space.smallEtaleModelStructureSheaf B S hS X) (Stacks.AlgebraicGeometry.Space.modelModulesFunctorOf Φ)
    (Stacks.AlgebraicGeometry.Space.unitIsoOnModel Φ θ) a).symm
  simp only [Stacks.CategoryTheory.Adjunction.moduleCatUnitAction, Functor.map_comp, Stacks.AlgebraicGeometry.Space.unitIsoOnModel,
    Functor.mapIso_inv, Functor.mapIso_hom]
  rfl

/-- **A left adjoint `Φ : ModuleCat A ⥤ Mod(𝒪_X)` with `Φ(A) ≅ 𝒪_X` is `𝒪_X ⊗_A -`** for the
base-ring datum given by the action of `A` on `Φ(A)`: both right adjoints are global sections,
identified with morphisms out of `𝒪_X` compatibly with the action of `A`. -/
def _root_.Stacks.AlgebraicGeometry.Space.baseRingTensorModuleIsoOfUnitIso {G : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property ⥤ ModuleCat.{u} A}
    (adj : Φ ⊣ G) :
    Stacks.AlgebraicGeometry.Space.baseRingTensorModule B S hS X (Stacks.AlgebraicGeometry.Space.unitActionBaseRingHom Φ θ) ≅ Φ :=
  Stacks.ModuleCat.leftAdjointIsoOfSectionsHomEquiv (Stacks.CategoryTheory.Adjunction.moduleCatUnitAction θ)
    (Stacks.AlgebraicGeometry.Space.modelSectionsHomEquiv B S hS X (Stacks.AlgebraicGeometry.Space.unitActionBaseRingHom Φ θ))
    ((Stacks.CategoryTheory.Adjunction.moduleCatSectionsHomEquiv adj θ))
    (fun f x => Stacks.AlgebraicGeometry.Space.modelSectionsHomEquiv_naturality B S hS X _ f x)
    (fun f x => (Stacks.CategoryTheory.Adjunction.moduleCatSectionsHomEquiv_naturality adj θ f x))
    (fun F x y => Stacks.AlgebraicGeometry.Space.modelSectionsHomEquiv_add B S hS X _ F x y)
    (fun F x y => (Stacks.CategoryTheory.Adjunction.moduleCatSectionsHomEquiv_add adj θ F x y))
    (fun F a x => by
      refine (Stacks.AlgebraicGeometry.Space.modelSectionsHomEquiv B S hS X (Stacks.AlgebraicGeometry.Space.unitActionBaseRingHom Φ θ) F).symm.injective ?_
      rw [Equiv.symm_apply_apply, Stacks.AlgebraicGeometry.Space.modelSectionsHomEquiv_symm_comp_of_map B S hS X
        (Stacks.AlgebraicGeometry.Space.unitActionBaseRingHom Φ θ) F a _ (Stacks.AlgebraicGeometry.Space.map_moduleCatUnitAction Φ θ a), Equiv.symm_apply_apply])
    (fun F a x => (Stacks.CategoryTheory.Adjunction.moduleCatSectionsHomEquiv_smul adj θ F a x))
    (Stacks.AlgebraicGeometry.Space.baseRingTensorModuleAdjunction B S hS X _) adj

end AlgebraicGeometry.Space

end
