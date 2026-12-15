module

public import StacksFrontier.AlgebraicGeometry.Quot.ProperFlatDeformationTensorExtension
public import StacksFrontier.AlgebraicGeometry.Spaces.ModulePullbackGlobalSectionSets
public import StacksFrontier.AlgebraicGeometry.Spaces.Thickenings.ConormalInverseImageGlobalSectionSets
public import StacksFrontier.AlgebraicGeometry.Spaces.Thickenings.EtaleRestrictionModulePullback
public import StacksFrontier.AlgebraicGeometry.Spaces.Thickenings.RestrictedFirstOrderExtension
public import StacksFrontier.Deformation.ToposThickening.AlgebraExtensionBaseProblem

/-!
# Global sections of sheaves of sets along an étale restriction

For an étale morphism `a : U ⟶ X` of algebraic spaces, the inverse image of modules `a^*` is étale
restriction (Stacks 03LW, `AlgebraicGeometry.Space.modulePullbackIsoEtaleRestrictionModule`).
This file records how that identification acts on global sections, on underlying sheaves of sets:
the pulled-back section `a^*w` of an `𝒪_X`-module, read in the étale restriction, is the image of
`w` along `a⁻¹` followed by the comparison `a⁻¹ ≅ (restriction)` of Stacks 03LQ. Applied to the
conormal module of a first-order thickening `Z ⊆ X` and `ρ : U ≅ Z`, it reads the kernel inclusion
of the restricted extension `0 → 𝒞_{Z/X}|_U → (ι⁻¹𝒪_X)|_U → 𝒪_U → 0` on the class `ρ^*ι^*s` of a
global section `s` of the ideal of `Z`.

## Main results

* The pulled-back global section `a^*w`, read in the étale restriction, on underlying sheaves of
  sets, and the same followed by the restriction of a morphism out of the underlying sheaf of
  sets.
* `AlgebraicGeometry.Space.ringOneHom_comp_map_comp_firstOrderAlgebraExtension_inclSheafSets`:
  the kernel inclusion of the extension of a first-order thickening is `𝒞_{Z/X} ⟶ ι⁻¹𝒪_X`.

## References

* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
* [Stacks Project, Tag 04CN](https://stacks.math.columbia.edu/tag/04CN)
-/

attribute [local instance]
  Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_isContinuous_smallEtalePostcomp

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf

attribute [local instance] Stacks.MorphismOfTopoi.preservesFiniteLimits

universe u

namespace Stacks.SheafOfModules

variable {C D : Type*} [Category C] [Category D] {J : GrothendieckTopology C}
  {K : GrothendieckTopology D} {F : C ⥤ D} [F.IsContinuous J K]
  [J.HasSheafCompose (CategoryTheory.forget RingCat.{u})]
  [J.HasSheafCompose (CategoryTheory.forget AddCommGrpCat.{u})]
  {R' : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}

omit [J.HasSheafCompose (CategoryTheory.forget RingCat.{u})] in
/-- Along an equality of ring maps `φ = ψ`, the comparison of the two pushforwards of modules is
the identity on underlying sheaves of sets. -/
theorem moduleSheafFunctor_map_eqToHom_pushforward_app
    {φ ψ : R' ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R} (h : φ = ψ)
    (p : _root_.SheafOfModules.pushforward.{u} φ = _root_.SheafOfModules.pushforward.{u} ψ)
    (N : _root_.SheafOfModules.{u} R) :
    (CategoryTheory.Sheaf.moduleSheafFunctor R').map ((eqToHom p).app N) =
      𝟙 ((CategoryTheory.Sheaf.moduleSheafFunctor R').obj ((_root_.SheafOfModules.pushforward.{u} φ).obj N)) := by
  subst h
  simp

end Stacks.SheafOfModules

namespace CategoryTheory.Functor

variable {C D : Type*} [Category C] [Category D] [HasTerminal C] [HasTerminal D]

/-- A chase through the image of global sections along `Φ` and a natural transformation
`e : Φ ⟶ Ψ`: if `r ≫ m` is `Φ(x₁ ≫ x₂)` read through `e` and `x₁ ≫ x₂ ≫ i = y`, then
`r ≫ m ≫ Ψ(i)` is `Φ(y)` read through `e`. -/
theorem _root_.Stacks.CategoryTheory.Functor.comp_comp_map_eq_globalSectionMap_comp_app (Φ : C ⥤ D) [IsIso (terminalComparison Φ)]
    {Ψ : C ⥤ D} (e : Φ ⟶ Ψ) {P : D} {L N A : C} {r : ⊤_ D ⟶ P} {m : P ⟶ Ψ.obj N}
    {x₁ : ⊤_ C ⟶ L} {x₂ : L ⟶ N} {i : N ⟶ A} {y : ⊤_ C ⟶ A}
    (h₁ : r ≫ m = (Stacks.CategoryTheory.Functor.globalSectionMap Φ (x₁ ≫ x₂)) ≫ e.app N) (h₃ : x₁ ≫ x₂ ≫ i = y) :
    r ≫ m ≫ Ψ.map i = (Stacks.CategoryTheory.Functor.globalSectionMap Φ y) ≫ e.app A := by
  rw [← Category.assoc, h₁, Category.assoc, ← e.naturality, ← Category.assoc,
    Stacks.CategoryTheory.Functor.globalSectionMap_comp, Category.assoc, h₃]

end CategoryTheory.Functor

namespace AlgebraicGeometry.Space

open Stacks.Sheaves.RingedToposModules Stacks.SheafOfModules.ChangeOfRings
  Stacks.Sheaves.FinitePresentation Stacks.Sheaves.ToposPushforward Stacks.Sheaves.ToposPullback

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Discrete limits of presheaves of sets on the small étale site (instance search times out
without this shortcut). -/
local instance (priority := high) _root_.Stacks.AlgebraicGeometry.Space.hasLimitsOfShape_discrete_RestrictedConormalGlobalSectionSets
    (Z : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) (J : Type u) :
    HasLimitsOfShape (Discrete J) ((Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Z).Cᵒᵖ ⥤ Type u) :=
  inferInstance

/-- The terminal sheaf of sets on the small étale site (instance search times out without this
shortcut). -/
local instance (priority := high) _root_.Stacks.AlgebraicGeometry.Space.hasTerminal_topos_RestrictedConormalGlobalSectionSets
    (Z : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) : HasTerminal (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Z).Topos :=
  haveI : HasLimitsOfShape (Discrete PEmpty.{1})
      ((Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Z.obj)ᵒᵖ ⥤ Type u) :=
    functorCategoryHasLimitsOfShape
  hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape
    (sheafToPresheaf (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS Z.obj) (Type u))

/-- The terminal sheaf of sets on the small étale site, stated on sheaves (instance search times
out without this shortcut). -/
local instance (priority := high) _root_.Stacks.AlgebraicGeometry.Space.hasTerminal_sheaf_RestrictedConormalGlobalSectionSets
    (F : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :
    HasTerminal (Sheaf (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS F) (Type u)) :=
  haveI : HasLimitsOfShape (Discrete PEmpty.{1}) ((Stacks.AlgebraicGeometry.Space.SmallEtale B S hS F)ᵒᵖ ⥤ Type u) :=
    functorCategoryHasLimitsOfShape
  hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape
    (sheafToPresheaf (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS F) (Type u))

/-- **The unit of extension of scalars followed by Stacks 03LW is the comparison of Stacks 03LQ**,
on underlying sheaves of sets. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.moduleSheafFunctor_map_extendScalarsFSharpAdjunction_unit_comp_modulePullbackIsoEtale
    {U X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (a : U ⟶ X) (ha : Stacks.AlgebraicGeometry.Space.IsEtale B S hS a.hom)
    (N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) :
    (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (inverseImageRingSheaf.{u, u, u, u + 1, u, u + 1}
          (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B S hS a).toToposHom
          (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS X).O))).map
        ((Stacks.AlgebraicGeometry.Space.extendScalarsFSharpAdjunction B S hS a).unit.app
          ((inverseImageModules (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B S hS a).toToposHom
            (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS X).O)).obj
            N)) ≫
      (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS U)).map
        ((Stacks.AlgebraicGeometry.Space.modulePullbackIsoEtaleModulePullback B S hS a ha).hom.app N) =
      (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU_inverseImageIso B S hS a ha).hom.app
        ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).obj N) := by
  refine Sheaf.hom_ext (NatTrans.ext (funext fun V ↦ ?_))
  ext m
  exact Stacks.AlgebraicGeometry.Space.modulePullbackIsoEtaleModulePullback_unit_app B S hS a ha N V m

/-- **The identification of Stacks 03LW with étale restriction is that with étale pullback**, on
underlying sheaves of sets: the two differ by the comparison of two pushforwards along equal ring
maps. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.moduleSheafFunctor_map_modulePullbackIsoEtaleRestrictionModule_hom_app
    {U X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (a : U ⟶ X) (ha : Stacks.AlgebraicGeometry.Space.IsEtale B S hS a.hom)
    (N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) :
    (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS U)).map
        ((Stacks.AlgebraicGeometry.Space.modulePullbackIsoEtaleRestrictionModule B S hS a ha).hom.app N) =
      (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS U)).map
        ((Stacks.AlgebraicGeometry.Space.modulePullbackIsoEtaleModulePullback B S hS a ha).hom.app N) := by
  have he := Stacks.SheafOfModules.moduleSheafFunctor_map_eqToHom_pushforward_app
    (J := Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS U.obj) (K := Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
    (F := Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS a ha)
    (R := (sheafCompose (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
      (forget₂ CommRingCat.{u} RingCat.{u})).obj (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS X).O)
    (Stacks.AlgebraicGeometry.Space.forget₂_map_etaleRestrictionStructureSheafIso_inv B S hS a ha).symm
    (Stacks.AlgebraicGeometry.Space.etaleRestrictionModule_eq_etaleModulePullback B S hS a ha).symm N
  exact (Functor.map_comp _ _ _).trans ((congrArg (_ ≫ ·) he).trans (Category.comp_id _))

/-- **A pulled-back global section, read in the étale restriction**: for `a : U ⟶ X` étale and a
global section `w` of an `𝒪_X`-module `N`, the unit section followed by `a^*w` and
`a^*N ≅ N|_U` (Stacks 03LW) is the image of `w` along `a⁻¹` followed by the comparison
`a⁻¹ ≅ (restriction)` of Stacks 03LQ, on underlying sheaves of sets. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.ringOneHom_comp_map_modulePullbackGlobalSection_comp_isoEtaleRestriction_hom_app
    {U X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (a : U ⟶ X) (ha : Stacks.AlgebraicGeometry.Space.IsEtale B S hS a.hom)
    {N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property}
    (w : SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X) ⟶ N) :
    Stacks.CategoryTheory.Sheaf.ringOneHom (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS U) ≫
        (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS U)).map
          (Stacks.AlgebraicGeometry.Space.modulePullbackGlobalSection B S hS a w ≫
            (Stacks.AlgebraicGeometry.Space.modulePullbackIsoEtaleRestrictionModule B S hS a ha).hom.app N) =
      (Stacks.CategoryTheory.Functor.globalSectionMap (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B S hS a).toToposHom.inverseImage
          (Stacks.CategoryTheory.Sheaf.ringOneHom (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X) ≫
            (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).map w)) ≫
        (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU_inverseImageIso B S hS a ha).hom.app
          ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).obj N) := by
  refine (congrArg (Stacks.CategoryTheory.Sheaf.ringOneHom (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS U) ≫ ·)
    ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS U)).map_comp
      (Stacks.AlgebraicGeometry.Space.modulePullbackGlobalSection B S hS a w)
      ((Stacks.AlgebraicGeometry.Space.modulePullbackIsoEtaleRestrictionModule B S hS a ha).hom.app N))).trans ?_
  refine (congrArg (fun t ↦ Stacks.CategoryTheory.Sheaf.ringOneHom (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS U) ≫
      (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS U)).map
        (Stacks.AlgebraicGeometry.Space.modulePullbackGlobalSection B S hS a w) ≫ t)
    (Stacks.AlgebraicGeometry.Space.moduleSheafFunctor_map_modulePullbackIsoEtaleRestrictionModule_hom_app B S hS a ha N)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS U)).map
      ((Stacks.AlgebraicGeometry.Space.modulePullbackIsoEtaleModulePullback B S hS a ha).hom.app N))
    (Stacks.AlgebraicGeometry.Space.ringOneHom_comp_map_modulePullbackGlobalSection B S hS a w)).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    (Stacks.AlgebraicGeometry.Space.moduleSheafFunctor_map_extendScalarsFSharpAdjunction_unit_comp_modulePullbackIsoEtale
      B S hS a ha N))

/-- For `a : U ⟶ X` étale, a global section `w` of an `𝒪_X`-module `N` and a morphism `j` from
the underlying sheaf of sets of `N` to a sheaf of sets `T`, the pulled-back section `a^*w` read in
the étale restriction and followed by the restriction of `j` is the image along `a⁻¹` of any
global section `y` of `T` equal to the unit section followed by `w` and `j`, followed by the
comparison `a⁻¹ ≅ (restriction)` of Stacks 03LQ. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.ringOneHom_comp_map_modulePullbackGlobalSection_comp_isoEtaleRestriction_hom_app_comp_map
    {U X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (a : U ⟶ X) (ha : Stacks.AlgebraicGeometry.Space.IsEtale B S hS a.hom)
    {N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property}
    (w : SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X) ⟶ N)
    {T : Sheaf (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj) (Type u)}
    (j : (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).obj N ⟶ T)
    {y : ⊤_ (Sheaf (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj) (Type u)) ⟶ T}
    (hy : Stacks.CategoryTheory.Sheaf.ringOneHom (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X) ≫
      (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).map w ≫ j = y) :
    Stacks.CategoryTheory.Sheaf.ringOneHom (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS U) ≫
        (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS U)).map
          (Stacks.AlgebraicGeometry.Space.modulePullbackGlobalSection B S hS a w ≫
            (Stacks.AlgebraicGeometry.Space.modulePullbackIsoEtaleRestrictionModule B S hS a ha).hom.app N) ≫
        (Stacks.AlgebraicGeometry.Space.smallEtaleSetRestriction B S hS a ha).map j =
      (Stacks.CategoryTheory.Functor.globalSectionMap (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B S hS a).toToposHom.inverseImage y) ≫
        (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU_inverseImageIso B S hS a ha).hom.app T :=
  Stacks.CategoryTheory.Functor.comp_comp_map_eq_globalSectionMap_comp_app _ _
    (Stacks.AlgebraicGeometry.Space.ringOneHom_comp_map_modulePullbackGlobalSection_comp_isoEtaleRestriction_hom_app
      B S hS a ha w) hy

/-- The kernel inclusion of the extension of a first-order thickening is
`𝒞_{Z/X} ⟶ i⁻¹𝒪_X`, on global sections of underlying sheaves of sets. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.ringOneHom_comp_map_comp_firstOrderAlgebraExtension_inclSheafSets
    {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (Z : Stacks.AlgebraicGeometry.Space.ClosedSubspaces B S hS X.obj)
    (hZ : Stacks.AlgebraicGeometry.Space.IsFirstOrderThickening B S hS X Z.val) (g : X ⟶ Y)
    (w : SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS
      (⟨Z.val.toFunctor, Z.property.1⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)) ⟶ Stacks.AlgebraicGeometry.Space.conormalModule B S hS X Z) :
    Stacks.CategoryTheory.Sheaf.ringOneHom (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS
        (⟨Z.val.toFunctor, Z.property.1⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)) ≫
        (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS
          (⟨Z.val.toFunctor, Z.property.1⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS))).map w ≫
        (Stacks.AlgebraicGeometry.Space.firstOrderAlgebraExtension B S hS Z hZ g).inclSheafSets =
      Stacks.CategoryTheory.Sheaf.ringOneHom (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS
          (⟨Z.val.toFunctor, Z.property.1⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)) ≫
        (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheafInverseImage B S hS
          (Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS X Z))).map
          ((SheafOfModules.restrictScalars (Stacks.AlgebraicGeometry.Space.structureSharpRingInverseImage B S hS
              (Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS X Z))).map w ≫
            Stacks.AlgebraicGeometry.Space.conormalInverseImageι B S hS Z hZ) :=
  Stacks.CategoryTheory.Sheaf.hom_ext_sections fun _ _ ↦ Stacks.AlgebraicGeometry.Space.firstOrderAlgebraExtension_incl B S hS Z hZ g _

end AlgebraicGeometry.Space

end
