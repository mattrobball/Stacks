module

public import StacksFrontier.Deformation.Examples.Geometric.SpacesInfinitesimalAutomorphismsLinearDerivations
public import StacksFrontier.Algebra.Homology.DerivedHomologyLinear

/-!
# `Ext⁰` out of the naive cotangent complex is `Hom(Ω, -)` linearly

Let `𝒜` be an abelian category, linear over a ring `R`.  For a map `f : X₀ ⟶ X₁` of `𝒜`, the
identification `Ext⁰_𝒜(double f, G) = Hom_𝒜(coker f, G)` of
`StacksDraft.TwoTermExt.twoTermExtZeroAddEquiv`, which is taking `H⁰`, is `R`-linear, because
the homology functor on the derived category is.  Applied to the naive cotangent complex of a
morphism `f : X ⟶ Y` of algebraic spaces this makes the degree `0` identification of
Stacks 0D0Y, `Ext⁰_{𝒪_X}(NL_{X/Y}, F) = Hom_{𝒪_X}(Ω_{X/Y}, F)`, linear over any ring `R` mapping
to the global functions `Γ(X, 𝒪_X)`.

## Main results

* `StacksDraft.TwoTermExt.twoTermExtZeroHom_smul`: taking `H⁰` is `R`-linear on `Ext⁰`.
* `AlgebraicGeometry.Space.naiveCotangentExtZeroAddEquivDifferentialsHom_smul` and
  `AlgebraicGeometry.Space.naiveCotangentExtZeroLinearEquivDifferentialsHom`:
  `Ext⁰_{𝒪_X}(NL_{X/Y}, F) ≃ₗ[R] Hom_{𝒪_X}(Ω_{X/Y}, F)`.

## References

* [Stacks Project, Tag 0D0Y](https://stacks.math.columbia.edu/tag/0D0Y)
* [Stacks Project, Tag 0E41](https://stacks.math.columbia.edu/tag/0E41)
-/

attribute [local instance] Stacks.AlgebraicGeometry.Space.derivationAddCommGroupModules
attribute [local instance] Stacks.AlgebraicGeometry.Space.derivationGlobalSectionModule
attribute [local instance] Stacks.AlgebraicGeometry.Space.modulesGlobalSectionLinear
attribute [local instance] Stacks.AlgebraicGeometry.Space.structureRingSheaf_isMulCommutative

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Stacks.Cohomology.SiteModules
open scoped IsMulCommutative

namespace StacksDraft.TwoTermExt

universe t v u

variable {R : Type*} [Ring R] {C : Type u} [Category.{v} C] [Abelian C] [Linear R C]
  [HasDerivedCategory.{t} C] {X₀ X₁ : C} (f : X₀ ⟶ X₁) (G : C)

/-- **Taking `H⁰` on `Ext⁰` out of a two-term complex is `R`-linear.** -/
theorem _root_.Stacks.StacksDraft.TwoTermExt.twoTermExtZeroHom_smul (r : R) (ξ : Stacks.StacksDraft.TwoTermExt.twoTermExt.{v, u, t} f G 0) :
    Stacks.StacksDraft.TwoTermExt.twoTermExtZeroHom.{v, u, t} f G (r • ξ) = r • Stacks.StacksDraft.TwoTermExt.twoTermExtZeroHom.{v, u, t} f G ξ := by
  rw [Stacks.StacksDraft.TwoTermExt.twoTermExtZeroHom_apply, Stacks.StacksDraft.TwoTermExt.twoTermExtZeroHom_apply]
  have h : (DerivedCategory.homologyFunctor C 0).shiftMap (r • ξ) 0 0 (by lia) =
      r • (DerivedCategory.homologyFunctor C 0).shiftMap ξ 0 0 (by lia) := by
    simp only [Functor.shiftMap]
    have h0 : ((DerivedCategory.homologyFunctor C 0).shift (0 : ℤ)).map (r • ξ) =
        r • ((DerivedCategory.homologyFunctor C 0).shift (0 : ℤ)).map ξ :=
      (DerivedCategory.homologyFunctor C 0).map_smul r ξ
    rw [h0, Linear.smul_comp]
  rw [h]
  exact (congrArg ((Stacks.StacksDraft.TwoTermExt.homologyZeroTwoTermIso.{v, u, t} f).inv ≫ ·)
    (Linear.smul_comp _ _ _ r _ _)).trans (Linear.comp_smul _ _ _ _ r _)

end StacksDraft.TwoTermExt

namespace Stacks.SheafOfModules

universe t z w v u

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [HasWeakSheafify J CommRingCat.{w}] [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  (A B : Sheaf J CommRingCat.{w}) (a : A ⟶ B)
  [HasSheafify J AddCommGrpCat.{max w u v z}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max w u v z}]
  [HasDerivedCategory.{t}
    (_root_.SheafOfModules.{max w u v z} (Stacks.SheafOfModules.Tensor.ringSheaf B))]
  {R : Type*} [Ring R]
  [Linear R (_root_.SheafOfModules.{max w u v z} (Stacks.SheafOfModules.Tensor.ringSheaf B))]
  (G : _root_.SheafOfModules.{max w u v z} (Stacks.SheafOfModules.Tensor.ringSheaf B))

/-- **`Ext⁰_B(NL_{B/A}, 𝒢) = Hom_B(Ω_{B/A}, 𝒢)` is `R`-linear**, for any `R`-linear structure on
the sheaves of `B`-modules. -/
theorem naiveCotangentExtZeroAddEquiv_smul (r : R)
    (ξ : naiveCotangentExt.{v, u, w, z, t} J A B a G 0) :
    naiveCotangentExtZeroAddEquiv.{v, u, w, z, t} J A B a G (r • ξ) =
      r • naiveCotangentExtZeroAddEquiv.{v, u, w, z, t} J A B a G ξ := by
  change (canonicalConormalCokernelIsoDifferentials.{v, u, w, z} J A B a).inv ≫
      StacksDraft.TwoTermExt.twoTermExtZeroHom _ G (r • ξ) =
    r • ((canonicalConormalCokernelIsoDifferentials.{v, u, w, z} J A B a).inv ≫
      StacksDraft.TwoTermExt.twoTermExtZeroHom _ G ξ)
  exact (congrArg ((canonicalConormalCokernelIsoDifferentials.{v, u, w, z} J A B a).inv ≫ ·)
    (StacksDraft.TwoTermExt.twoTermExtZeroHom_smul _ G r ξ)).trans (Linear.comp_smul _ _ _ _ r _)

end Stacks.SheafOfModules

namespace AlgebraicGeometry.Space

universe w u

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}

variable [HasDerivedCategory.{w} (Stacks.AlgebraicGeometry.Space.NaiveCotangentModules B S hS X)]
  {R : Type*} [CommRing R] (ψ : R →+* GlobalSectionRing (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X))

/-- The `R`-linear structure on the `𝒪_X`-modules in which `NL_{X/Y}` lives, induced by
`ψ : R →+* Γ(X, 𝒪_X)`. -/
@[instance_reducible]
def _root_.Stacks.AlgebraicGeometry.Space.naiveCotangentModulesLinear : Linear R (Stacks.AlgebraicGeometry.Space.NaiveCotangentModules B S hS X) :=
  letI := linearSheafOfModules
    (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS X).O)
  Stacks.CategoryTheory.Linear.ofRingHom (D := Stacks.AlgebraicGeometry.Space.NaiveCotangentModules B S hS X)
    (S := GlobalSectionRing
      (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS X).O)) ψ

omit [HasDerivedCategory.{w} (Stacks.AlgebraicGeometry.Space.NaiveCotangentModules B S hS X)] in
/-- Reading a map out of the module of differentials of Stacks 04BN at the universe of `NL_{X/Y}`
as a derivation into `F` is linear over the global functions. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.derivationULiftAddEquiv_siteDifferentialsHomAddEquiv_smul (f : X ⟶ Y)
    (F : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) (r : R)
    (g : Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentialsOfSite.{u, u + 1, u, u}
        (Stacks.AlgebraicGeometry.Space.inverseImageStructureSheaf B S hS f) (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS X).O
        (Stacks.AlgebraicGeometry.Space.structureSharpInverseImage B S hS f) ⟶ Stacks.AlgebraicGeometry.Space.naiveCotangentCoefficient B S hS F) :
    letI := Stacks.AlgebraicGeometry.Space.naiveCotangentModulesLinear B S hS ψ
    Stacks.AlgebraicGeometry.Space.derivationULiftAddEquiv B S hS f F (Stacks.AlgebraicGeometry.Space.siteDifferentialsHomAddEquiv B S hS f _ (r • g)) =
      ψ r • Stacks.AlgebraicGeometry.Space.derivationULiftAddEquiv B S hS f F (Stacks.AlgebraicGeometry.Space.siteDifferentialsHomAddEquiv B S hS f _ g) := by
  let := Stacks.AlgebraicGeometry.Space.naiveCotangentModulesLinear B S hS ψ
  ext U x
  let dX := (Stacks.AlgebraicGeometry.SheafOfModules.universalDerivationOfSite.{u, u + 1, u, u}
    (Stacks.AlgebraicGeometry.Space.inverseImageStructureSheaf B S hS f) (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS X).O
    (Stacks.AlgebraicGeometry.Space.structureSharpInverseImage B S hS f)).d x
  let c : (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS X).O).obj.obj U :=
    (ψ r).val U
  exact (congrArg ULift.down ((g.val.app U).hom.map_smul c dX) :)

/-- **The degree `0` identification of Stacks 0D0Y is `R`-linear**, for a ring `R` acting on
`𝒪_X`-modules through `ψ : R →+* Γ(X, 𝒪_X)`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.naiveCotangentExtZeroAddEquivDifferentialsHom_smul (f : X ⟶ Y)
    (F : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) (r : R)
    (ξ : Stacks.CategoryTheory.DerivedCategory.Ext (DerivedCategory.Q.obj (Stacks.AlgebraicGeometry.Space.naiveCotangentComplex B S hS f))
        ((DerivedCategory.singleFunctor _ 0).obj (Stacks.AlgebraicGeometry.Space.naiveCotangentCoefficient B S hS F)) 0) :
    letI := Stacks.AlgebraicGeometry.Space.naiveCotangentModulesLinear B S hS ψ
    letI := Stacks.AlgebraicGeometry.Space.modulesLinearOfRingHom B S hS ψ
    Stacks.AlgebraicGeometry.Space.naiveCotangentExtZeroAddEquivDifferentialsHom B S hS f F (r • ξ) =
      r • Stacks.AlgebraicGeometry.Space.naiveCotangentExtZeroAddEquivDifferentialsHom B S hS f F ξ := by
  let := Stacks.AlgebraicGeometry.Space.naiveCotangentModulesLinear B S hS ψ
  let := Stacks.AlgebraicGeometry.Space.modulesLinearOfRingHom B S hS ψ
  have key : Stacks.AlgebraicGeometry.Space.naiveCotangentExtZeroAddEquivDerivations B S hS f F (r • ξ) =
      ψ r • Stacks.AlgebraicGeometry.Space.naiveCotangentExtZeroAddEquivDerivations B S hS f F ξ := by
    let E := Stacks.SheafOfModules.naiveCotangentExtZeroAddEquiv.{u, u + 1, u, u, w}
      (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj) (Stacks.AlgebraicGeometry.Space.inverseImageStructureSheaf B S hS f)
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS X).O (Stacks.AlgebraicGeometry.Space.structureSharpInverseImage B S hS f)
      (Stacks.AlgebraicGeometry.Space.naiveCotangentCoefficient B S hS F)
    have h : E (r • ξ) = r • E ξ :=
      Stacks.SheafOfModules.naiveCotangentExtZeroAddEquiv_smul.{w, u, u, u, u + 1}
        (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj) (Stacks.AlgebraicGeometry.Space.inverseImageStructureSheaf B S hS f)
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS X).O (Stacks.AlgebraicGeometry.Space.structureSharpInverseImage B S hS f)
        (Stacks.AlgebraicGeometry.Space.naiveCotangentCoefficient B S hS F) r ξ
    exact ((congrArg (fun g => Stacks.AlgebraicGeometry.Space.derivationULiftAddEquiv B S hS f F
      (Stacks.AlgebraicGeometry.Space.siteDifferentialsHomAddEquiv B S hS f _ g)) h).trans
        (Stacks.AlgebraicGeometry.Space.derivationULiftAddEquiv_siteDifferentialsHomAddEquiv_smul B S hS ψ f F r (E ξ)) :)
  apply (Stacks.AlgebraicGeometry.Space.differentialsHomAddEquiv B S hS f F).injective
  refine Eq.trans ?_ ((Stacks.AlgebraicGeometry.Space.differentialsHomGlobalSectionLinearEquiv B S hS f F).map_smul (ψ r) _).symm
  simp only [Stacks.AlgebraicGeometry.Space.naiveCotangentExtZeroAddEquivDifferentialsHom, AddEquiv.trans_apply,
    AddEquiv.apply_symm_apply]
  exact key.trans (congrArg (ψ r • ·)
    (AddEquiv.apply_symm_apply (Stacks.AlgebraicGeometry.Space.differentialsHomAddEquiv B S hS f F) _).symm)

/-- **`Ext⁰_{𝒪_X}(NL_{X/Y}, F) = Hom_{𝒪_X}(Ω_{X/Y}, F)` as `R`-modules**, for a ring `R` acting on
`𝒪_X`-modules through `ψ : R →+* Γ(X, 𝒪_X)`: the degree `0` identification of Stacks 0D0Y. -/
def _root_.Stacks.AlgebraicGeometry.Space.naiveCotangentExtZeroLinearEquivDifferentialsHom (f : X ⟶ Y)
    (F : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) :
    letI := Stacks.AlgebraicGeometry.Space.naiveCotangentModulesLinear B S hS ψ
    letI := Stacks.AlgebraicGeometry.Space.modulesLinearOfRingHom B S hS ψ
    Stacks.CategoryTheory.DerivedCategory.Ext (DerivedCategory.Q.obj (Stacks.AlgebraicGeometry.Space.naiveCotangentComplex B S hS f))
        ((DerivedCategory.singleFunctor _ 0).obj (Stacks.AlgebraicGeometry.Space.naiveCotangentCoefficient B S hS F)) 0 ≃ₗ[R]
      (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS f ⟶ F) :=
  letI := Stacks.AlgebraicGeometry.Space.naiveCotangentModulesLinear B S hS ψ
  letI := Stacks.AlgebraicGeometry.Space.modulesLinearOfRingHom B S hS ψ
  { Stacks.AlgebraicGeometry.Space.naiveCotangentExtZeroAddEquivDifferentialsHom B S hS f F with
    map_smul' := Stacks.AlgebraicGeometry.Space.naiveCotangentExtZeroAddEquivDifferentialsHom_smul B S hS ψ f F }

/-- The `R`-linear identification of Stacks 0D0Y has the underlying map
`AlgebraicGeometry.Space.naiveCotangentExtZeroAddEquivDifferentialsHom`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.naiveCotangentExtZeroLinearEquivDifferentialsHom_apply (f : X ⟶ Y)
    (F : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property)
    (ξ : Stacks.CategoryTheory.DerivedCategory.Ext (DerivedCategory.Q.obj (Stacks.AlgebraicGeometry.Space.naiveCotangentComplex B S hS f))
        ((DerivedCategory.singleFunctor _ 0).obj (Stacks.AlgebraicGeometry.Space.naiveCotangentCoefficient B S hS F)) 0) :
    Stacks.AlgebraicGeometry.Space.naiveCotangentExtZeroLinearEquivDifferentialsHom B S hS ψ f F ξ =
      Stacks.AlgebraicGeometry.Space.naiveCotangentExtZeroAddEquivDifferentialsHom B S hS f F ξ :=
  rfl

end AlgebraicGeometry.Space
