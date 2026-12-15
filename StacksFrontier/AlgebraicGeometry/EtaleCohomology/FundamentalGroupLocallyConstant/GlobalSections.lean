module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FundamentalGroupLocallyConstant.Modules
public import StacksFrontier.CategoryTheory.Sites.LocallyConstant.GlobalSectionsInvariants

/-!
# Global sections under the dictionary of Stacks 0DV5 (3)

Let `X` be a connected scheme with a geometric point `x`, let `Λ` be a finite ring and let `ℱ`
be a finite type locally constant sheaf of `Λ`-modules on `X_étale`, corresponding under
Tag 0DV5 (3) to the finite `Λ`-module `M` with its continuous action of `π₁(X, x)`. Then the
global sections of `ℱ` are the invariants `M^{π₁(X, x)}`, naturally in `ℱ` and as `Λ`-modules.

## Main definitions

* `Stacks.GroupCohomology.finiteTypeContinuousModuleInvariants` — the invariants `M ↦ M^G` of
  a finite `Λ`-module with a continuous `G`-action, as a functor to `Λ`-modules. The ring `Λ`
  need not be commutative.
* `AlgebraicGeometry.finiteTypeLocallyConstantModuleSheafSections` — global sections of a finite
  type locally constant sheaf of `Λ`-modules on `X_étale`.

## Main results

* `AlgebraicGeometry.finiteTypeLocallyConstantModuleSheafSectionsIsoInvariants` — the natural
  isomorphism of `Λ`-modules `Γ(X, ℱ) ≅ M^{π₁(X, x)}`.

## Implementation notes

The dictionary of part (3) is that of part (2) read on scalar operations, and part (2) is that of
part (1) read on commutative group objects. The abelian group statement is
`Stacks.ConstantSheaf.finiteLocallyConstantAbelianSectionsIsoInvariants`, at the equivalence of
part (1). Its components are `Λ`-linear because multiplication by `a ∈ Λ` is, on both sides, the
image of one endomorphism of the underlying abelian sheaf, and the isomorphism is natural in
endomorphisms.

## References

* [Stacks Project, Tag 0DV5](https://stacks.math.columbia.edu/tag/0DV5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Stacks.ConstantSheaf Stacks.GroupCohomology

universe u r u' w

namespace Stacks.GroupCohomology

variable (Λ : Type r) [Ring Λ] (G : Type u') [Group G] [TopologicalSpace G]

/-- The invariants of a finite `Λ`-module with a continuous action of `G`, as a submodule. -/
def finiteTypeContinuousModuleInvariantsSubmodule (M : FiniteTypeContinuousModule.{r, u', w} Λ G) :
    Submodule Λ M.obj.obj.obj.V where
  carrier := {x | ∀ g : G, ConcreteCategory.hom (M.obj.obj.obj.ρ g).asHom x = x}
  zero_mem' := fun _ ↦ map_zero _
  add_mem' := fun ha hb g ↦ by rw [map_add, ha g, hb g]
  smul_mem' := fun a _ hx g ↦ by rw [map_smul, hx g]

/-- **The invariants `M^G` of a finite `Λ`-module with a continuous `G`-action**, as a functor
to `Λ`-modules. -/
def finiteTypeContinuousModuleInvariants :
    FiniteTypeContinuousModule.{r, u', w} Λ G ⥤ ModuleCat.{w} Λ where
  obj M := ModuleCat.of Λ (finiteTypeContinuousModuleInvariantsSubmodule Λ G M)
  map f := ModuleCat.ofHom
    { toFun := fun x ↦ ⟨f.hom.hom.hom.hom x.val, fun g ↦
        (ConcreteCategory.congr_hom (f.hom.hom.hom.comm g) x.val).symm.trans
          (congrArg _ ((Submodule.mem_carrier _).2 x.property g))⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }

/-- Membership in the invariants. -/
theorem mem_finiteTypeContinuousModuleInvariantsSubmodule
    {M : FiniteTypeContinuousModule.{r, u', w} Λ G} (x : M.obj.obj.obj.V) :
    x ∈ finiteTypeContinuousModuleInvariantsSubmodule Λ G M ↔
      ∀ g : G, ConcreteCategory.hom (M.obj.obj.obj.ρ g).asHom x = x :=
  Iff.rfl

end Stacks.GroupCohomology

namespace AlgebraicGeometry

variable (B : Stacks.AlgebraicGeometry.BigEtaleSite.{u}) (X : B.Scheme) [ConnectedSpace X.obj]
  (x : Stacks.AlgebraicGeometry.GeometricPoint X.obj) (Λ : Type r) [Ring Λ] [Finite Λ]

/-- Global sections of a finite type locally constant sheaf of `Λ`-modules on `X_étale`: its
sections over the final object of the small étale site. -/
abbrev _root_.Stacks.AlgebraicGeometry.finiteTypeLocallyConstantModuleSheafSections :
    ObjectProperty.FullSubcategory
        (fun F : Sheaf (Stacks.AlgebraicGeometry.SmallEtale.topology B X.obj X.property) (ModuleCat.{u + 1} Λ) ↦
          IsFiniteTypeLocallyConstant Λ (Stacks.AlgebraicGeometry.SmallEtale.topology B X.obj X.property) F) ⥤
      ModuleCat.{u + 1} Λ :=
  ObjectProperty.ι _ ⋙ sheafToPresheaf _ _ ⋙
    (CategoryTheory.evaluation _ _).obj (op (Stacks.AlgebraicGeometry.SmallEtale.final B X.obj X.property))

/-- The abelian sheaf underlying a finite type locally constant sheaf of `Λ`-modules, as a finite
locally constant abelian sheaf. -/
abbrev _root_.Stacks.AlgebraicGeometry.finiteTypeLocallyConstantModuleSheafAbelian
    (F : ObjectProperty.FullSubcategory
        (fun F : Sheaf (Stacks.AlgebraicGeometry.SmallEtale.topology B X.obj X.property) (ModuleCat.{u + 1} Λ) ↦
          IsFiniteTypeLocallyConstant Λ (Stacks.AlgebraicGeometry.SmallEtale.topology B X.obj X.property) F)) :
    (isFiniteLocallyConstantAbelianSheaf.{u, u + 1, u + 1}
      (Stacks.AlgebraicGeometry.SmallEtale.topology B X.obj X.property)).FullSubcategory :=
  ((finiteLocallyConstantModuleSheafScalarActionEquivalence (Stacks.AlgebraicGeometry.SmallEtale.topology B X.obj X.property)
    Λ).functor.obj ((Stacks.AlgebraicGeometry.finiteTypeLocallyConstantModuleSheafBridge B X Λ).inverse.obj F)).obj.obj
      (SingleObj.star Λ)

/-- The abelian group isomorphism `Γ(X, ℱ) ≅ M^{π₁(X, x)}` on the underlying abelian sheaf. -/
abbrev _root_.Stacks.AlgebraicGeometry.finiteTypeLocallyConstantModuleSheafAbelianIso
    (F : ObjectProperty.FullSubcategory
        (fun F : Sheaf (Stacks.AlgebraicGeometry.SmallEtale.topology B X.obj X.property) (ModuleCat.{u + 1} Λ) ↦
          IsFiniteTypeLocallyConstant Λ (Stacks.AlgebraicGeometry.SmallEtale.topology B X.obj X.property) F)) :=
  (finiteLocallyConstantAbelianSectionsIsoInvariants (Stacks.AlgebraicGeometry.SmallEtale.topology B X.obj X.property)
    (Stacks.AlgebraicGeometry.SmallEtale.finalIsTerminal B X.obj X.property) (Stacks.AlgebraicGeometry.EtaleFundamentalGroup X.obj x)
    (Stacks.AlgebraicGeometry.finiteLocallyConstantSetsEquivalence' B X x)).app
      (Stacks.AlgebraicGeometry.finiteTypeLocallyConstantModuleSheafAbelian B X Λ F)

/-- The abelian isomorphism `finiteTypeLocallyConstantModuleSheafAbelianIso` is `Λ`-linear. -/
theorem _root_.Stacks.AlgebraicGeometry.finiteTypeLocallyConstantModuleSheafAbelianIso_hom_smul
    (F : ObjectProperty.FullSubcategory
        (fun F : Sheaf (Stacks.AlgebraicGeometry.SmallEtale.topology B X.obj X.property) (ModuleCat.{u + 1} Λ) ↦
          IsFiniteTypeLocallyConstant Λ (Stacks.AlgebraicGeometry.SmallEtale.topology B X.obj X.property) F))
    (a : Λ) (y : (finiteTypeContinuousModuleInvariants Λ (Stacks.AlgebraicGeometry.EtaleFundamentalGroup X.obj x)).obj
      ((Stacks.AlgebraicGeometry.finiteTypeLocallyConstantModuleSheafEquivalence B X x Λ).functor.obj F)) :
    (Stacks.AlgebraicGeometry.finiteTypeLocallyConstantModuleSheafAbelianIso B X x Λ F).hom (a • y) =
      a • (show (Stacks.AlgebraicGeometry.finiteTypeLocallyConstantModuleSheafSections B X Λ).obj F from
        (Stacks.AlgebraicGeometry.finiteTypeLocallyConstantModuleSheafAbelianIso B X x Λ F).hom y) := by
  have h := ConcreteCategory.congr_hom
    ((finiteLocallyConstantAbelianSectionsIsoInvariants (Stacks.AlgebraicGeometry.SmallEtale.topology B X.obj X.property)
      (Stacks.AlgebraicGeometry.SmallEtale.finalIsTerminal B X.obj X.property) (Stacks.AlgebraicGeometry.EtaleFundamentalGroup X.obj x)
      (Stacks.AlgebraicGeometry.finiteLocallyConstantSetsEquivalence' B X x)).hom.naturality
        ((((finiteLocallyConstantModuleSheafScalarActionEquivalence
          (Stacks.AlgebraicGeometry.SmallEtale.topology B X.obj X.property) Λ).functor.obj
            ((Stacks.AlgebraicGeometry.finiteTypeLocallyConstantModuleSheafBridge B X Λ).inverse.obj F)).obj.map
            (show SingleObj.star Λ ⟶ SingleObj.star Λ from a)))) y
  exact h

/-- The `Λ`-linear isomorphism `M^{π₁(X, x)} ≃ Γ(X, ℱ)` at one sheaf. -/
def _root_.Stacks.AlgebraicGeometry.finiteTypeLocallyConstantModuleSheafSectionsLinearEquiv
    (F : ObjectProperty.FullSubcategory
        (fun F : Sheaf (Stacks.AlgebraicGeometry.SmallEtale.topology B X.obj X.property) (ModuleCat.{u + 1} Λ) ↦
          IsFiniteTypeLocallyConstant Λ (Stacks.AlgebraicGeometry.SmallEtale.topology B X.obj X.property) F)) :
    (finiteTypeContinuousModuleInvariants Λ (Stacks.AlgebraicGeometry.EtaleFundamentalGroup X.obj x)).obj
        ((Stacks.AlgebraicGeometry.finiteTypeLocallyConstantModuleSheafEquivalence B X x Λ).functor.obj F) ≃ₗ[Λ]
      (Stacks.AlgebraicGeometry.finiteTypeLocallyConstantModuleSheafSections B X Λ).obj F :=
  { (Stacks.AlgebraicGeometry.finiteTypeLocallyConstantModuleSheafAbelianIso B X x Λ F).addCommGroupIsoToAddEquiv with
    map_smul' := Stacks.AlgebraicGeometry.finiteTypeLocallyConstantModuleSheafAbelianIso_hom_smul B X x Λ F }

/-- **Global sections of a finite type locally constant sheaf of `Λ`-modules are the invariants
of the corresponding `π₁(X, x)`-module.** For a connected scheme `X` with a geometric point `x`
and a finite ring `Λ`, the global sections `Γ(X, ℱ)` of a finite type locally constant sheaf of
`Λ`-modules `ℱ` on `X_étale` are, as a `Λ`-module and naturally in `ℱ`, the invariants
`M^{π₁(X, x)}` of the finite `Λ`-module `M` with continuous `π₁(X, x)`-action that Tag 0DV5 (3)
attaches to `ℱ`. -/
def _root_.Stacks.AlgebraicGeometry.finiteTypeLocallyConstantModuleSheafSectionsIsoInvariants :
    (Stacks.AlgebraicGeometry.finiteTypeLocallyConstantModuleSheafEquivalence B X x Λ).functor ⋙
        finiteTypeContinuousModuleInvariants Λ (Stacks.AlgebraicGeometry.EtaleFundamentalGroup X.obj x) ≅
      Stacks.AlgebraicGeometry.finiteTypeLocallyConstantModuleSheafSections B X Λ :=
  NatIso.ofComponents
    (fun F ↦ (Stacks.AlgebraicGeometry.finiteTypeLocallyConstantModuleSheafSectionsLinearEquiv B X x Λ F).toModuleIso)
    (fun {F F'} f ↦ by
      ext y
      have h := ConcreteCategory.congr_hom
        ((finiteLocallyConstantAbelianSectionsIsoInvariants (Stacks.AlgebraicGeometry.SmallEtale.topology B X.obj X.property)
          (Stacks.AlgebraicGeometry.SmallEtale.finalIsTerminal B X.obj X.property) (Stacks.AlgebraicGeometry.EtaleFundamentalGroup X.obj x)
          (Stacks.AlgebraicGeometry.finiteLocallyConstantSetsEquivalence' B X x)).hom.naturality
            (((finiteLocallyConstantModuleSheafScalarActionEquivalence
              (Stacks.AlgebraicGeometry.SmallEtale.topology B X.obj X.property) Λ).functor.map
                ((Stacks.AlgebraicGeometry.finiteTypeLocallyConstantModuleSheafBridge B X Λ).inverse.map f)).hom.app
                  (SingleObj.star Λ))) y
      have hl : ((Stacks.AlgebraicGeometry.finiteTypeLocallyConstantModuleSheafEquivalence B X x Λ).functor ⋙
          finiteTypeContinuousModuleInvariants Λ (Stacks.AlgebraicGeometry.EtaleFundamentalGroup X.obj x)).map f y =
          ((finiteLocallyConstantAbelianEquivalenceOfSetEquivalence
            (Stacks.AlgebraicGeometry.SmallEtale.topology B X.obj X.property) (Stacks.AlgebraicGeometry.EtaleFundamentalGroup X.obj x)
            (Stacks.AlgebraicGeometry.finiteLocallyConstantSetsEquivalence' B X x)).functor ⋙
              Stacks.CategoryTheory.ContinuousGAddCommGrp.finiteInvariants (Stacks.AlgebraicGeometry.EtaleFundamentalGroup X.obj x)).map
            (((finiteLocallyConstantModuleSheafScalarActionEquivalence
              (Stacks.AlgebraicGeometry.SmallEtale.topology B X.obj X.property) Λ).functor.map
                ((Stacks.AlgebraicGeometry.finiteTypeLocallyConstantModuleSheafBridge B X Λ).inverse.map f)).hom.app
                  (SingleObj.star Λ)) y := rfl
      change (Stacks.AlgebraicGeometry.finiteTypeLocallyConstantModuleSheafAbelianIso B X x Λ F').hom
          (((Stacks.AlgebraicGeometry.finiteTypeLocallyConstantModuleSheafEquivalence B X x Λ).functor ⋙
            finiteTypeContinuousModuleInvariants Λ (Stacks.AlgebraicGeometry.EtaleFundamentalGroup X.obj x)).map f y) =
        (Stacks.AlgebraicGeometry.finiteTypeLocallyConstantModuleSheafSections B X Λ).map f
          ((Stacks.AlgebraicGeometry.finiteTypeLocallyConstantModuleSheafAbelianIso B X x Λ F).hom y)
      rw [hl]
      exact h)

end AlgebraicGeometry
