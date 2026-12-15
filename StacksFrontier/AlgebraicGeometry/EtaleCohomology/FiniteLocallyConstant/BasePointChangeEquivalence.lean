module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.BaseChangeRepresentable
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.RepresentationSheaf
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.EtaleFundamental.FundamentalGroupTheorem

/-!
# The equivalences of Tag 0DV5 at two base points

Let `X` be a connected scheme with geometric points `x̄`, `x̄'` and an isomorphism
`t : F_x̄ ≅ F_x̄'` of the geometric fibre functors (Tag 0BND (2)), inducing
`π₁(X, x̄) ≃ π₁(X, x̄')`. The equivalences of Tag 0BND (1) at the two points are compatible:
restricting the action of `π₁(X, x̄)` on the fibre at `x̄` along `π₁(X, x̄') ≃ π₁(X, x̄)` gives the
action on the fibre at `x̄'`, through `t` (`AlgebraicGeometry.finiteEtaleEquivalenceBasePointIso`).
The same holds for the equivalences of Tag 0DV5 (1) for sheaves of sets, and for the equivalence of
Tag 0DV5 (2) for finite locally constant abelian sheaves
(`Stacks.EtaleCohomology.finiteLocallyConstantAbelianSheafEquivalenceBasePointIso`).

## Main definitions

* `AlgebraicGeometry.etaleFundamentalGroupBasePointHom`: `π₁(X, x̄') →ₜ* π₁(X, x̄)`.
* `AlgebraicGeometry.finiteEtaleEquivalenceBasePointIso`.
* `Stacks.EtaleCohomology.finiteLocallyConstantSetsEquivalenceBasePointIso`.
* `Stacks.EtaleCohomology.finiteLocallyConstantAbelianSheafEquivalenceBasePointIso`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped FintypeCatDiscrete

universe u

namespace AlgebraicGeometry

section ResIso

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  (φ : G →ₜ* H)

/-- An equivariant bijection `A ≃ B` from the restriction along `φ` of a continuous finite
`H`-set to a continuous finite `G`-set gives an isomorphism `res_φ A ≅ B`. -/
public def _root_.Stacks.AlgebraicGeometry.contActionResIsoMk {A : ContAction FintypeCat.{u} H} {B : ContAction FintypeCat.{u} G}
    (e : A.obj.V ≃ B.obj.V)
    (he : ∀ g a, e (ConcreteCategory.hom (A.obj.ρ (φ g)).asHom a) =
      ConcreteCategory.hom (B.obj.ρ g).asHom (e a)) :
    (ContAction.res FintypeCat.{u} φ).obj A ≅ B :=
  ObjectProperty.isoMk _ (Action.mkIso (FintypeCat.equivEquivIso e)
    (fun g => FintypeCat.hom_ext _ _ fun a => he g a))

/-- Naturality of `AlgebraicGeometry.contActionResIsoMk`. -/
public theorem _root_.Stacks.AlgebraicGeometry.contActionResIsoMk_naturality {A₁ A₂ : ContAction FintypeCat.{u} H}
    {B₁ B₂ : ContAction FintypeCat.{u} G} (e₁ : A₁.obj.V ≃ B₁.obj.V) (e₂ : A₂.obj.V ≃ B₂.obj.V)
    (he₁ : ∀ g a, e₁ (ConcreteCategory.hom (A₁.obj.ρ (φ g)).asHom a) =
      ConcreteCategory.hom (B₁.obj.ρ g).asHom (e₁ a))
    (he₂ : ∀ g a, e₂ (ConcreteCategory.hom (A₂.obj.ρ (φ g)).asHom a) =
      ConcreteCategory.hom (B₂.obj.ρ g).asHom (e₂ a))
    (f : A₁ ⟶ A₂) (f' : B₁ ⟶ B₂)
    (hf : ∀ a, e₂ (f.hom.hom a) = f'.hom.hom (e₁ a)) :
    (ContAction.res FintypeCat.{u} φ).map f ≫ (Stacks.AlgebraicGeometry.contActionResIsoMk φ e₂ he₂).hom =
      (Stacks.AlgebraicGeometry.contActionResIsoMk φ e₁ he₁).hom ≫ f' :=
  ObjectProperty.hom_ext _ (Action.Hom.ext (FintypeCat.hom_ext _ _ fun a => hf a))

end ResIso

variable {X : Scheme.{u}} [ConnectedSpace X] {x x' : Stacks.AlgebraicGeometry.GeometricPoint X}

/-- **The change of base point `π₁(X, x̄') →ₜ* π₁(X, x̄)`** of an isomorphism `t : F_x̄ ≅ F_x̄'` of
geometric fibre functors: the inverse of conjugation by `t`. -/
public def _root_.Stacks.AlgebraicGeometry.etaleFundamentalGroupBasePointHom
    (t : Stacks.AlgebraicGeometry.finiteEtaleFiberFunctor x ≅ Stacks.AlgebraicGeometry.finiteEtaleFiberFunctor x') :
    Stacks.AlgebraicGeometry.EtaleFundamentalGroup X x' →ₜ* Stacks.AlgebraicGeometry.EtaleFundamentalGroup X x :=
  (Stacks.AlgebraicGeometry.etaleFundamentalGroupContinuousMulEquiv t).symm.toContinuousMonoidHom

/-- Conjugation by `t` sends `etaleFundamentalGroupBasePointHom t g` back to `g`. -/
public theorem _root_.Stacks.AlgebraicGeometry.etaleFundamentalGroupMulEquiv_basePointHom
    (t : Stacks.AlgebraicGeometry.finiteEtaleFiberFunctor x ≅ Stacks.AlgebraicGeometry.finiteEtaleFiberFunctor x')
    (g : Stacks.AlgebraicGeometry.EtaleFundamentalGroup X x') :
    Stacks.AlgebraicGeometry.etaleFundamentalGroupMulEquiv t (Stacks.AlgebraicGeometry.etaleFundamentalGroupBasePointHom t g) = g :=
  (Stacks.AlgebraicGeometry.etaleFundamentalGroupContinuousMulEquiv t).apply_symm_apply g

/-- The bijection of fibres at `x̄` and `x̄'` given by `t`, on the finite sets of the equivalences
of Tag 0BND (1). -/
public def _root_.Stacks.AlgebraicGeometry.finiteEtaleEquivalenceBasePointEquiv
    (t : Stacks.AlgebraicGeometry.finiteEtaleFiberFunctor x ≅ Stacks.AlgebraicGeometry.finiteEtaleFiberFunctor x') (Y : Stacks.AlgebraicGeometry.FiniteEtaleOver X) :
    ((Stacks.AlgebraicGeometry.finiteEtaleEquivalenceOfIsGaloisCategory X x).functor.obj Y).obj.V ≃
      ((Stacks.AlgebraicGeometry.finiteEtaleEquivalenceOfIsGaloisCategory X x').functor.obj Y).obj.V :=
  ((Stacks.AlgebraicGeometry.finiteEtaleEquivalenceOfIsGaloisCategoryFiberIso X x).app Y ≪≫ t.app Y ≪≫
    (Stacks.AlgebraicGeometry.finiteEtaleEquivalenceOfIsGaloisCategoryFiberIso X x').symm.app Y).toEquiv

/-- The bijection `finiteEtaleEquivalenceBasePointEquiv t Y` carries the action of
`etaleFundamentalGroupBasePointHom t g` on the fibre at `x̄` to the action of `g` on the fibre at
`x̄'`. -/
public theorem _root_.Stacks.AlgebraicGeometry.finiteEtaleEquivalenceBasePointEquiv_action
    (t : Stacks.AlgebraicGeometry.finiteEtaleFiberFunctor x ≅ Stacks.AlgebraicGeometry.finiteEtaleFiberFunctor x') (Y : Stacks.AlgebraicGeometry.FiniteEtaleOver X)
    (g : Stacks.AlgebraicGeometry.EtaleFundamentalGroup X x')
    (a : ((Stacks.AlgebraicGeometry.finiteEtaleEquivalenceOfIsGaloisCategory X x).functor.obj Y).obj.V) :
    Stacks.AlgebraicGeometry.finiteEtaleEquivalenceBasePointEquiv t Y
        (ConcreteCategory.hom (((Stacks.AlgebraicGeometry.finiteEtaleEquivalenceOfIsGaloisCategory X x).functor.obj Y).obj.ρ
          (Stacks.AlgebraicGeometry.etaleFundamentalGroupBasePointHom t g)).asHom a) =
      ConcreteCategory.hom (((Stacks.AlgebraicGeometry.finiteEtaleEquivalenceOfIsGaloisCategory X x').functor.obj Y).obj.ρ
        g).asHom
        (Stacks.AlgebraicGeometry.finiteEtaleEquivalenceBasePointEquiv t Y a) := by
  have h := Stacks.AlgebraicGeometry.etaleFundamentalGroupMulEquiv_action t Y (Stacks.AlgebraicGeometry.etaleFundamentalGroupBasePointHom t g) a
  rw [Stacks.AlgebraicGeometry.etaleFundamentalGroupMulEquiv_basePointHom] at h
  exact (congrArg ((Stacks.AlgebraicGeometry.finiteEtaleEquivalenceOfIsGaloisCategoryFiberIso X x').inv.app Y) h).trans
    (ConcreteCategory.congr_hom
      ((Stacks.AlgebraicGeometry.finiteEtaleEquivalenceOfIsGaloisCategoryFiberIso X x').hom_inv_id_app Y) _)

/-- **Tag 0BND (1) at two base points.** Restricting the action on the fibre at `x̄` along
`π₁(X, x̄') → π₁(X, x̄)` is the action on the fibre at `x̄'`, the comparison being `t`. -/
public def _root_.Stacks.AlgebraicGeometry.finiteEtaleEquivalenceBasePointIso
    (t : Stacks.AlgebraicGeometry.finiteEtaleFiberFunctor x ≅ Stacks.AlgebraicGeometry.finiteEtaleFiberFunctor x') :
    (Stacks.AlgebraicGeometry.finiteEtaleEquivalenceOfIsGaloisCategory X x).functor ⋙
        ContAction.res FintypeCat.{u} (Stacks.AlgebraicGeometry.etaleFundamentalGroupBasePointHom t) ≅
      (Stacks.AlgebraicGeometry.finiteEtaleEquivalenceOfIsGaloisCategory X x').functor :=
  NatIso.ofComponents
    (fun Y => Stacks.AlgebraicGeometry.contActionResIsoMk (Stacks.AlgebraicGeometry.etaleFundamentalGroupBasePointHom t)
      (Stacks.AlgebraicGeometry.finiteEtaleEquivalenceBasePointEquiv t Y) (Stacks.AlgebraicGeometry.finiteEtaleEquivalenceBasePointEquiv_action t Y))
    (fun {Y Z} h => Stacks.AlgebraicGeometry.contActionResIsoMk_naturality (Stacks.AlgebraicGeometry.etaleFundamentalGroupBasePointHom t) _ _ _ _ _ _
      (fun a => (congrArg ((Stacks.AlgebraicGeometry.finiteEtaleEquivalenceOfIsGaloisCategoryFiberIso X x').inv.app Z)
        ((congrArg (t.hom.app Z)
          (ConcreteCategory.congr_hom
            ((Stacks.AlgebraicGeometry.finiteEtaleEquivalenceOfIsGaloisCategoryFiberIso X x).hom.naturality h) a)).trans
          (ConcreteCategory.congr_hom (t.hom.naturality h)
            ((Stacks.AlgebraicGeometry.finiteEtaleEquivalenceOfIsGaloisCategoryFiberIso X x).hom.app Y a)))).trans
        (ConcreteCategory.congr_hom
          ((Stacks.AlgebraicGeometry.finiteEtaleEquivalenceOfIsGaloisCategoryFiberIso X x').inv.naturality h)
          (t.hom.app Y ((Stacks.AlgebraicGeometry.finiteEtaleEquivalenceOfIsGaloisCategoryFiberIso X x).hom.app Y a)))))

end AlgebraicGeometry

namespace Stacks.EtaleCohomology

variable (B : AlgebraicGeometry.BigEtaleSite.{u}) (X : B.Scheme) [ConnectedSpace X.obj] {x x' : AlgebraicGeometry.GeometricPoint X.obj}

/-- **Tag 0DV5 (1) at two base points**: the equivalence for finite locally constant sheaves of
sets at `x̄`, followed by restriction along `π₁(X, x̄') → π₁(X, x̄)`, is the one at `x̄'`. -/
public def finiteLocallyConstantSetsEquivalenceBasePointIso
    (t : AlgebraicGeometry.finiteEtaleFiberFunctor x ≅ AlgebraicGeometry.finiteEtaleFiberFunctor x') :
    (AlgebraicGeometry.finiteLocallyConstantSetsEquivalence B X x).functor ⋙
        ContAction.res FintypeCat.{u + 1} (AlgebraicGeometry.etaleFundamentalGroupBasePointHom t) ≅
      (AlgebraicGeometry.finiteLocallyConstantSetsEquivalence B X x').functor :=
  Functor.isoWhiskerLeft (AlgebraicGeometry.finiteLocallyConstantFiniteEtaleEquivalence B X).functor
    (Functor.isoWhiskerRight (AlgebraicGeometry.finiteEtaleEquivalenceBasePointIso t)
      (CategoryTheory.contActionUniverseEquivalence.{u, u + 1} (AlgebraicGeometry.EtaleFundamentalGroup X.obj x')).functor)

/-- **Tag 0DV5 (1) at two base points**, with the finite continuous sets presented as a full
subcategory of all continuous sets. -/
public def finiteLocallyConstantSetsEquivalence'BasePointIso
    (t : AlgebraicGeometry.finiteEtaleFiberFunctor x ≅ AlgebraicGeometry.finiteEtaleFiberFunctor x') :
    (AlgebraicGeometry.finiteLocallyConstantSetsEquivalence' B X x).functor ⋙
        AlgebraicGeometry.ContinuousGSet.resIsFinite (AlgebraicGeometry.etaleFundamentalGroupBasePointHom t) ≅
      𝟭 _ ⋙ (AlgebraicGeometry.finiteLocallyConstantSetsEquivalence' B X x').functor :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (AlgebraicGeometry.finiteLocallyConstantSetsEquivalence B X x).functor
      (eqToIso (AlgebraicGeometry.finiteActionToFiniteGSet_comp_resIsFinite
        (AlgebraicGeometry.etaleFundamentalGroupBasePointHom t))) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (finiteLocallyConstantSetsEquivalenceBasePointIso B X t)
      AlgebraicGeometry.finiteActionToFiniteGSet

/-- **The identity functor is the identity on commutative group objects**, for any braided
structure on it, in a cartesian monoidal category: its structure maps `ε`, `μ` are identities. -/
public def mapCommGrpIdIsoOfBraided.{v₁, u₁} {C : Type u₁} [Category.{v₁} C]
    (iC : CartesianMonoidalCategory C) (iB : BraidedCategory C) (i : (𝟭 C).Braided) :
    (𝟭 C).mapCommGrp ≅ 𝟭 (CommGrp C) :=
  NatIso.ofComponents (fun A => CommGrp.mkIso (Iso.refl _)
    (by
      let : (𝟭 C).Monoidal := i.toMonoidal
      let : (𝟭 C).LaxMonoidal := i.toMonoidal.toLaxMonoidal
      change (Functor.LaxMonoidal.ε (𝟭 C) ≫ (𝟭 C).map (MonObj.one (X := A.X))) ≫ 𝟙 A.X =
        MonObj.one (X := A.X)
      exact (Category.comp_id _).trans ((congrArg (· ≫ (𝟭 C).map (MonObj.one (X := A.X)))
        (toUnit_unique (Functor.LaxMonoidal.ε (𝟭 C)) (𝟙 _))).trans
          ((Category.id_comp _).trans (Functor.id_map _))))
    (by
      let : (𝟭 C).Monoidal := i.toMonoidal
      let : (𝟭 C).LaxMonoidal := i.toMonoidal.toLaxMonoidal
      have h : Functor.LaxMonoidal.μ (𝟭 C) A.X A.X = 𝟙 _ :=
        CartesianMonoidalCategory.hom_ext _ _
          ((Functor.Monoidal.μ_fst (𝟭 C) A.X A.X).trans (Category.id_comp _).symm)
          ((Functor.Monoidal.μ_snd (𝟭 C) A.X A.X).trans (Category.id_comp _).symm)
      change (Functor.LaxMonoidal.μ (𝟭 C) A.X A.X ≫ (𝟭 C).map (MonObj.mul (X := A.X))) ≫ 𝟙 A.X =
        (𝟙 A.X ⊗ₘ 𝟙 A.X) ≫ MonObj.mul (X := A.X)
      have h' : MonObj.mul (X := A.X) = (𝟙 A.X ⊗ₘ 𝟙 A.X) ≫ MonObj.mul (X := A.X) := by
        rw [MonoidalCategory.id_tensorHom_id, Category.id_comp]
      exact (Category.comp_id _).trans ((congrArg (· ≫ (𝟭 C).map (MonObj.mul (X := A.X))) h).trans
        (((Category.id_comp _).trans (Functor.id_map _)).trans h'))))
    (fun f => by
      ext
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- **Tag 0DV5 (2) at two base points**: the equivalence for finite locally constant abelian
sheaves at `x̄`, followed by restriction along `π₁(X, x̄') → π₁(X, x̄)`, is the one at `x̄'`. -/
public def finiteLocallyConstantAbelianSheafEquivalenceBasePointIso
    (t : AlgebraicGeometry.finiteEtaleFiberFunctor x ≅ AlgebraicGeometry.finiteEtaleFiberFunctor x') :
    (AlgebraicGeometry.finiteLocallyConstantAbelianSheafEquivalence B X x).functor ⋙
        CategoryTheory.ContinuousGAddCommGrp.resIsFinite (AlgebraicGeometry.etaleFundamentalGroupBasePointHom t) ≅
      𝟭 _ ⋙ (AlgebraicGeometry.finiteLocallyConstantAbelianSheafEquivalence B X x').functor :=
  @Stacks.ConstantSheaf.finiteLocallyConstantAbelianPullbackSquare.{u, u + 1, u + 1}
    _ _ _ _ (AlgebraicGeometry.SmallEtale.topology B X.obj X.property) (AlgebraicGeometry.SmallEtale.topology B X.obj X.property) _ _
    _ _ _ _ _ _
    (AlgebraicGeometry.etaleFundamentalGroupBasePointHom t) (𝟭 _) inferInstance (𝟭 _) (fun _ hA => hA)
    (AlgebraicGeometry.finiteLocallyConstantSetsEquivalence' B X x) (AlgebraicGeometry.finiteLocallyConstantSetsEquivalence' B X x')
    (𝟭 _) (Iso.refl _) (𝟭 _) (Iso.refl _)
    (Functor.isoWhiskerLeft _ (mapCommGrpIdIsoOfBraided _ _ _) ≪≫ Functor.rightUnitor _ ≪≫
      (Functor.leftUnitor _).symm)
    (finiteLocallyConstantSetsEquivalence'BasePointIso B X t)

end Stacks.EtaleCohomology

end
