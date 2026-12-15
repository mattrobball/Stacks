module

public import StacksFrontier.AlgebraicGeometry.Quot.RelativelyPerfectDirectImageReduction
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.RelativeTorAtGeometricPoint
public import StacksFrontier.CategoryTheory.Sites.Cohomology.TorAmplitude.StalkwiseSlicePoints
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.StalkwiseFiniteTor
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkSemilinearComparison
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryCompQh

/-!
# Relative perfectness over a smaller base

Let `h : W ⟶ T` be a morphism of a big fppf site, and let `f : Z₁ ⟶ Z₂` over `W` and
`g : Y₁ ⟶ Y₂` over `T` be flat, locally finitely presented morphisms of algebraic spaces matched by
identifications `εᵢ : Λ_h Zᵢ ≅ Yᵢ` of the lower-shriek extensions (Stacks 04SG). This file proves
`AlgebraicGeometry.Space.SmallerBaseRelativelyPerfectComparison`: an object `K` of `D(𝒪_{Y₁})` is
`Y₂`-perfect (Stacks 0DKN) exactly when the corresponding object of `D(𝒪_{Z₁})` is `Z₂`-perfect.

Pseudo-coherence is `AlgebraicGeometry.Space.isPseudoCoherent_smallerBaseDerivedEquivalence_iff`.
The Tor clause is read at the geometric stalks. It is first made local and stalkwise on one
space: `E`, read in `D(f⁻¹𝒪_Y)`, locally has finite Tor dimension exactly when every chart has a
covering sieve on each member of which one interval bounds the Tor amplitude of `E_x̄` over
`(f⁻¹𝒪_Y)_x̄` at all geometric points `x̄` lifting to it. Then the change of base is compared at
the stalks:

* a geometric point of `Z₁` over `W` and a geometric point of `Y₁` over `T` whose point charts
  correspond have the same fibre functors along the equivalence of small étale sites; every
  geometric point on either side has a partner;
* the stalks of the structure sheaves and of the modules correspond along this matching;
* `(f⁻¹𝒪_{Z₂})_x̄` and `(g⁻¹𝒪_{Y₂})_x̄` are the stalks of `𝒪_{Z₂}` and `𝒪_{Y₂}` at the images
  (Stacks 04K2), and the two fibres of the structure maps correspond, by the uniqueness clause of
  Stacks 04NG.

## Main results

* `AlgebraicGeometry.Space.locallyHasFiniteTorDimension_derivedScalarRestriction_iff`: the Tor
  clause of Stacks 0DKN is a local bound on the geometric stalks.
* `AlgebraicGeometry.Space.stalkStructureMap_smallerBase`: the fibres of the structure maps over
  the two bases agree.
* `AlgebraicGeometry.Space.stalkTorAmplitude_smallerBase_iff`: the stalkwise Tor amplitude over
  the two bases agrees.
* `AlgebraicGeometry.Space.smallerBaseRelativelyPerfectComparison`: the proposition
  `AlgebraicGeometry.Space.SmallerBaseRelativelyPerfectComparison` holds.

## References

* [Stacks Project, Tag 0DKN](https://stacks.math.columbia.edu/tag/0DKN)
* [Stacks Project, Tag 04SG](https://stacks.math.columbia.edu/tag/04SG)
* [Stacks Project, Tag 04K2](https://stacks.math.columbia.edu/tag/04K2)
* [Stacks Project, Tag 04NG](https://stacks.math.columbia.edu/tag/04NG)
-/

attribute [local instance] Stacks.AlgebraicGeometry.Space.geometricStalkFunctor_additive
attribute [local instance] Stacks.AlgebraicGeometry.Space.geometricStalkFunctor_preservesFiniteColimits
attribute [local instance] Stacks.AlgebraicGeometry.Space.geometricStalkFunctor_preservesFiniteLimits
attribute [local instance] Stacks.AlgebraicGeometry.Space.inverseImageStalkFunctor_additive
attribute [local instance] Stacks.AlgebraicGeometry.Space.inverseImageStalkFunctor_preservesFiniteColimits
attribute [local instance] Stacks.AlgebraicGeometry.Space.inverseImageStalkFunctor_preservesFiniteLimits
attribute [local instance 10000] Stacks.AlgebraicGeometry.Space.modules_abelian
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify_over
attribute [local instance]
  Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify_over_addCommGrpCat
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_hasWeakSheafify_over
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective_over
attribute [local instance]
  Stacks.AlgebraicGeometry.Space.smallerBaseModulesEquivalenceOfIso_functor_additive
attribute [local instance]
  Stacks.AlgebraicGeometry.Space.smallerBaseSmallEtaleEquivalenceOfIso_functor_isContinuous_ringedSite
attribute [local instance]
  Stacks.AlgebraicGeometry.Space.smallerBaseSmallEtaleEquivalenceOfIso_inverse_isContinuous_ringedSite

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v₁ v₂ u₁ u₂ u₃ v₃ e

namespace CategoryTheory.GrothendieckTopology.Point

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} (e : C ≌ D)
  (Ψ' : J.Point.{w}) (Ψ : K.Point.{w}) (θ : Ψ'.fiber ≅ e.functor ⋙ Ψ.fiber)

/-- The functor of neighbourhoods induced by an equivalence of sites matching the fibre functors
of two points. -/
def _root_.Stacks.CategoryTheory.GrothendieckTopology.Point.elementsFunctorOfFiberIso : Ψ'.fiber.Elements ⥤ Ψ.fiber.Elements :=
  NatTrans.mapElements θ.hom ⋙ Functor.Elements.precomp e.functor Ψ.fiber

/-- The functor of neighbourhoods induced by an equivalence of sites is faithful. -/
instance _root_.Stacks.CategoryTheory.GrothendieckTopology.Point.elementsFunctorOfFiberIso_faithful : (Stacks.CategoryTheory.GrothendieckTopology.Point.elementsFunctorOfFiberIso e Ψ' Ψ θ).Faithful where
  map_injective {_ _} _ _ hfg :=
    Functor.Elements.hom_ext (e.functor.map_injective (congrArg Functor.Elements.Hom.hom hfg))

/-- The functor of neighbourhoods induced by an equivalence of sites is full. -/
instance _root_.Stacks.CategoryTheory.GrothendieckTopology.Point.elementsFunctorOfFiberIso_full : (Stacks.CategoryTheory.GrothendieckTopology.Point.elementsFunctorOfFiberIso e Ψ' Ψ θ).Full where
  map_surjective {x y} φ := by
    refine ⟨⟨e.functor.preimage φ.hom, ?_⟩, ?_⟩
    · apply (ConcreteCategory.bijective_of_isIso (θ.hom.app y.obj)).1
      have h1 : θ.hom.app y.obj (Ψ'.fiber.map (e.functor.preimage φ.hom) x.val) =
          Ψ.fiber.map (e.functor.map (e.functor.preimage φ.hom)) (θ.hom.app x.obj x.val) :=
        ConcreteCategory.congr_hom (θ.hom.naturality (e.functor.preimage φ.hom)) x.val
      exact h1.trans ((congrArg (fun k : e.functor.obj x.obj ⟶ e.functor.obj y.obj =>
        Ψ.fiber.map k (θ.hom.app x.obj x.val)) (e.functor.map_preimage φ.hom)).trans φ.map_val)
    · exact Functor.Elements.hom_ext (e.functor.map_preimage φ.hom)

/-- The functor of neighbourhoods induced by an equivalence of sites is essentially surjective. -/
instance _root_.Stacks.CategoryTheory.GrothendieckTopology.Point.elementsFunctorOfFiberIso_essSurj : (Stacks.CategoryTheory.GrothendieckTopology.Point.elementsFunctorOfFiberIso e Ψ' Ψ θ).EssSurj where
  mem_essImage z := by
    refine ⟨Ψ'.fiber.elementsMk (e.inverse.obj z.obj)
        (θ.inv.app _ (Ψ.fiber.map (e.counitIso.inv.app z.obj) z.val)),
      ⟨Functor.Elements.isoMk (e.counitIso.app z.obj) ?_⟩⟩
    change Ψ.fiber.map _ (θ.hom.app _ (θ.inv.app _ _)) = _
    rw [← types_comp_apply (θ.inv.app _) (θ.hom.app _), Iso.inv_hom_id_app]
    change (Ψ.fiber.map (e.counitIso.inv.app z.obj) ≫
      Ψ.fiber.map (e.counitIso.hom.app z.obj)) z.val = _
    rw [← Functor.map_comp, Iso.inv_hom_id_app, Functor.map_id]
    rfl

/-- The functor of neighbourhoods is an equivalence. -/
instance _root_.Stacks.CategoryTheory.GrothendieckTopology.Point.elementsFunctorOfFiberIso_isEquivalence :
    (Stacks.CategoryTheory.GrothendieckTopology.Point.elementsFunctorOfFiberIso e Ψ' Ψ θ).IsEquivalence where

variable {A : Type u₃} [Category.{v₃} A] [HasColimitsOfSize.{w, w} A]

/-- **The stalk of a presheaf is unchanged by an equivalence of sites matching two points.** -/
def _root_.Stacks.CategoryTheory.GrothendieckTopology.Point.presheafFiberIsoOfEquivalence (P : Dᵒᵖ ⥤ A) :
    Ψ'.presheafFiber.obj (e.functor.op ⋙ P) ≅ Ψ.presheafFiber.obj P :=
  Functor.Final.colimitIso (Stacks.CategoryTheory.GrothendieckTopology.Point.elementsFunctorOfFiberIso e Ψ' Ψ θ).op
    ((Functor.Elements.π Ψ.fiber).op ⋙ P)

/-- The comparison of `CategoryTheory.GrothendieckTopology.Point.presheafFiberIsoOfEquivalence`
takes the germ at `(X, x)` to the germ at the image neighbourhood `(e X, θ x)`. -/
@[reassoc]
theorem _root_.Stacks.CategoryTheory.GrothendieckTopology.Point.toPresheafFiber_presheafFiberIsoOfEquivalence_hom (P : Dᵒᵖ ⥤ A) (X : C)
    (x : Ψ'.fiber.obj X) :
    Ψ'.toPresheafFiber X x (e.functor.op ⋙ P) ≫ (Stacks.CategoryTheory.GrothendieckTopology.Point.presheafFiberIsoOfEquivalence e Ψ' Ψ θ P).hom =
      Ψ.toPresheafFiber (e.functor.obj X) (θ.hom.app X x) P :=
  Functor.Final.ι_colimitIso_hom (Stacks.CategoryTheory.GrothendieckTopology.Point.elementsFunctorOfFiberIso e Ψ' Ψ θ).op
    ((Functor.Elements.π Ψ.fiber).op ⋙ P) (op (Ψ'.fiber.elementsMk X x))

end CategoryTheory.GrothendieckTopology.Point

namespace Stacks

open _root_.CategoryTheory.GrothendieckTopology

section ReindexStalk

variable {C' : Type u₁} [Category.{v₁} C'] {C : Type u₂} [Category.{v₂} C]
  [LocallySmall.{w} C] [LocallySmall.{w} C']
  {J' : GrothendieckTopology C'} {J : GrothendieckTopology C} (e : C' ≌ C)
  [e.functor.IsContinuous J' J] [e.inverse.IsContinuous J J']
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J'.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  (Ψ' : J'.Point.{w}) (Ψ : J.Point.{w}) (θ : Ψ'.fiber ≅ e.functor ⋙ Ψ.fiber)
  (O : Sheaf J CommRingCat.{w})

/-- A sheaf of commutative rings transported along an equivalence of sites. -/
abbrev reindexCommRingSheaf (J' : GrothendieckTopology C') [e.functor.IsContinuous J' J] :
    Sheaf J' CommRingCat.{w} :=
  (e.functor.sheafPushforwardContinuous CommRingCat.{w} J' J).obj O

/-- The stalks of a sheaf of commutative rings and of its transport along an equivalence of sites
matching two points. -/
def reindexRingStalkIso :
    (Ψ'.presheafFiber (A := CommRingCat.{w})).obj (reindexCommRingSheaf e O J').obj ≅
      (Ψ.presheafFiber (A := CommRingCat.{w})).obj O.obj :=
  CategoryTheory.GrothendieckTopology.Point.presheafFiberIsoOfEquivalence e Ψ' Ψ θ O.obj

omit [LocallySmall.{w, v₂, u₂} C] [LocallySmall.{w, v₁, u₁} C'] [e.inverse.IsContinuous J J'] in
/-- The comparison of ring stalks takes germs to germs. -/
theorem reindexRingStalkIso_hom_ringStalkGerm (U : C') (ξ : Ψ'.fiber.obj U)
    (a : (commRingSheafToRingSheaf (reindexCommRingSheaf e O J')).obj.obj (op U)) :
    (reindexRingStalkIso e Ψ' Ψ θ O).hom.hom
        (ringStalkGerm Ψ' (reindexCommRingSheaf e O J') U ξ a) =
      ringStalkGerm Ψ O (e.functor.obj U) (θ.hom.app U ξ) a :=
  ConcreteCategory.congr_hom
    (CategoryTheory.GrothendieckTopology.Point.toPresheafFiber_presheafFiberIsoOfEquivalence_hom e Ψ' Ψ θ O.obj U ξ) a

/-- The module equivalence of an equivalence of sites, at the sheaf of rings of a sheaf of
commutative rings. -/
abbrev reindexModuleFunctor (J' : GrothendieckTopology C') [e.functor.IsContinuous J' J]
    [e.inverse.IsContinuous J J'] [J'.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] :
    SheafOfModules.{w} (commRingSheafToRingSheaf O) ⥤
      SheafOfModules.{w} (commRingSheafToRingSheaf (reindexCommRingSheaf e O J')) :=
  (SheafOfModules.reindexEquivalence e (commRingSheafToRingSheaf O)).functor

/-- The stalk of a transported module, on underlying abelian groups. -/
def reindexModuleStalkAddIso (M : SheafOfModules.{w} (commRingSheafToRingSheaf O)) :
    (forget₂ _ AddCommGrpCat.{w}).obj
        (moduleStalk Ψ' (reindexCommRingSheaf e O J') ((reindexModuleFunctor e O J').obj M)) ≅
      (forget₂ _ AddCommGrpCat.{w}).obj ((ModuleCat.restrictScalars
        (reindexRingStalkIso e Ψ' Ψ θ O).hom.hom).obj (moduleStalk Ψ O M)) :=
  AlgebraicGeometry.RingedSite.moduleStalkForget₂Iso Ψ' (reindexCommRingSheaf e O J') _ ≪≫
    CategoryTheory.GrothendieckTopology.Point.presheafFiberIsoOfEquivalence e Ψ' Ψ θ M.val.presheaf ≪≫
    (AlgebraicGeometry.RingedSite.moduleStalkRestrictScalarsForget₂Iso Ψ O _ M).symm

/-- The comparison of module stalks takes germs to germs. -/
lemma reindexModuleStalkAddIso_hom_germ (M : SheafOfModules.{w} (commRingSheafToRingSheaf O))
    (U : C') (ξ : Ψ'.fiber.obj U) (t : ((reindexModuleFunctor e O J').obj M).val.obj (op U)) :
    (reindexModuleStalkAddIso e Ψ' Ψ θ O M).hom
        (moduleStalkGerm Ψ' (reindexCommRingSheaf e O J') ((reindexModuleFunctor e O J').obj M)
          U ξ t) =
      moduleStalkGerm Ψ O M (e.functor.obj U) (θ.hom.app U ξ) t := by
  change (CategoryTheory.GrothendieckTopology.Point.presheafFiberIsoOfEquivalence e Ψ' Ψ θ M.val.presheaf).hom.hom
      (Ψ'.toPresheafFiber U ξ (e.functor.op ⋙ M.val.presheaf) t) =
    Ψ.toPresheafFiber (e.functor.obj U) (θ.hom.app U ξ) M.val.presheaf t
  exact ConcreteCategory.congr_hom
    (CategoryTheory.GrothendieckTopology.Point.toPresheafFiber_presheafFiberIsoOfEquivalence_hom e Ψ' Ψ θ M.val.presheaf U ξ) t

/-- The comparison of module stalks is semilinear over the comparison of ring stalks. -/
lemma reindexModuleStalkAddIso_hom_smul (M : SheafOfModules.{w} (commRingSheafToRingSheaf O))
    (r : (Ψ'.presheafFiber (A := CommRingCat.{w})).obj (reindexCommRingSheaf e O J').obj)
    (n : moduleStalk Ψ' (reindexCommRingSheaf e O J') ((reindexModuleFunctor e O J').obj M)) :
    (reindexModuleStalkAddIso e Ψ' Ψ θ O M).hom (r • n) =
      (reindexRingStalkIso e Ψ' Ψ θ O).hom.hom r •
        @id (moduleStalk Ψ O M) ((reindexModuleStalkAddIso e Ψ' Ψ θ O M).hom n) := by
  obtain ⟨W₁, y₁, s, rfl⟩ := moduleStalkGerm_jointly_surjective Ψ' (reindexCommRingSheaf e O J')
    ((reindexModuleFunctor e O J').obj M) n
  obtain ⟨W₂, y₂, a, rfl⟩ := ringStalkGerm_jointly_surjective Ψ' (reindexCommRingSheaf e O J') r
  obtain ⟨W, y, g₁, g₂, h₁, h₂⟩ := exists_common_nbhd (Φ := Ψ') y₁ y₂
  have hs := moduleStalkGerm_restrict Ψ' (reindexCommRingSheaf e O J')
    ((reindexModuleFunctor e O J').obj M) g₁ y s
  have ha := ringStalkGerm_restrict Ψ' (reindexCommRingSheaf e O J') g₂ y a
  rw [h₁] at hs
  rw [h₂] at ha
  rw [← hs, ← ha]
  refine (congrArg (reindexModuleStalkAddIso e Ψ' Ψ θ O M).hom
    (moduleStalkGerm_smul Ψ' (reindexCommRingSheaf e O J') _ W y _ _).symm).trans ?_
  refine (reindexModuleStalkAddIso_hom_germ e Ψ' Ψ θ O M W y _).trans ?_
  refine (moduleStalkGerm_smul Ψ O M (e.functor.obj W) (θ.hom.app W y) _ _).trans ?_
  rw [reindexRingStalkIso_hom_ringStalkGerm]
  exact congrArg (fun m => ringStalkGerm Ψ O (e.functor.obj W) (θ.hom.app W y) _ • m)
    (reindexModuleStalkAddIso_hom_germ e Ψ' Ψ θ O M W y _).symm

/-- **The stalk of a module transported along an equivalence of sites matching two points** is
the stalk of the module, with its scalars restricted along the comparison of the ring stalks. -/
def reindexModuleStalkIso (M : SheafOfModules.{w} (commRingSheafToRingSheaf O)) :
    moduleStalk Ψ' (reindexCommRingSheaf e O J') ((reindexModuleFunctor e O J').obj M) ≅
      (ModuleCat.restrictScalars (reindexRingStalkIso e Ψ' Ψ θ O).hom.hom).obj
        (moduleStalk Ψ O M) :=
  ModuleCat.isoMk (reindexModuleStalkAddIso e Ψ' Ψ θ O M) (fun r => by
    ext n
    exact (reindexModuleStalkAddIso_hom_smul e Ψ' Ψ θ O M r n).symm)

/-- `Stacks.reindexModuleStalkIso` takes germs to germs. -/
lemma reindexModuleStalkIso_hom_germ (M : SheafOfModules.{w} (commRingSheafToRingSheaf O))
    (U : C') (ξ : Ψ'.fiber.obj U) (t : ((reindexModuleFunctor e O J').obj M).val.obj (op U)) :
    (reindexModuleStalkIso e Ψ' Ψ θ O M).hom
        (moduleStalkGerm Ψ' (reindexCommRingSheaf e O J') ((reindexModuleFunctor e O J').obj M)
          U ξ t) =
      moduleStalkGerm Ψ O M (e.functor.obj U) (θ.hom.app U ξ) t :=
  reindexModuleStalkAddIso_hom_germ e Ψ' Ψ θ O M U ξ t

/-- `Stacks.reindexModuleStalkIso`, naturally in the module. -/
def reindexModuleStalkNatIso :
    reindexModuleFunctor e O J' ⋙ sheafModuleFiberOfCommRing Ψ' (reindexCommRingSheaf e O J') ≅
      sheafModuleFiberOfCommRing Ψ O ⋙
        ModuleCat.restrictScalars (reindexRingStalkIso e Ψ' Ψ θ O).hom.hom :=
  NatIso.ofComponents (reindexModuleStalkIso e Ψ' Ψ θ O) (fun {M M'} g => by
    ext n
    obtain ⟨W, y, t, rfl⟩ := moduleStalkGerm_jointly_surjective Ψ' (reindexCommRingSheaf e O J')
      ((reindexModuleFunctor e O J').obj M) n
    change (reindexModuleStalkIso e Ψ' Ψ θ O M').hom ((sheafModuleFiberOfCommRing Ψ'
        (reindexCommRingSheaf e O J')).map ((reindexModuleFunctor e O J').map g)
          (moduleStalkGerm Ψ' _ _ W y t)) =
      (sheafModuleFiberOfCommRing Ψ O).map g
        ((reindexModuleStalkIso e Ψ' Ψ θ O M).hom (moduleStalkGerm Ψ' _ _ W y t))
    rw [moduleStalkGerm_naturality, reindexModuleStalkIso_hom_germ, reindexModuleStalkIso_hom_germ]
    exact (moduleStalkGerm_naturality Ψ O g (e.functor.obj W) (θ.hom.app W y) t).symm)

end ReindexStalk

end Stacks

namespace AlgebraicGeometry.Space

section LocalStalkBound

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] Stacks.hasSheafCompose_forget₂_commRingCat

/-- Canonical Tor amplitude is invariant under an isomorphism of derived objects. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.hasTorAmplitudeCanonical_iff_of_iso {R : Type u₁} [CommRing R]
    {E F : DerivedCategory (ModuleCat.{u₁} R)} (e : E ≅ F) (a b : ℤ) :
    Stacks.StacksDraft.TorAmplitude.HasTorAmplitudeCanonical R E a b ↔
      Stacks.StacksDraft.TorAmplitude.HasTorAmplitudeCanonical R F a b :=
  ⟨Stacks.AlgebraicGeometry.BaseChangeTorAmplitude.hasTorAmplitudeCanonical_of_iso e a b,
    Stacks.AlgebraicGeometry.BaseChangeTorAmplitude.hasTorAmplitudeCanonical_of_iso e.symm a b⟩

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u₁}) (S : Scheme.{u₁}) (hS : B.Contains S)
    {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (f : X ⟶ Y)

/-- The Tor amplitude of the geometric stalk `E_x̄`, read over the stalk of `f⁻¹𝒪_Y`, lies in
`[a, b]`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.GeometricStalkTorAmplitude (E : DerivedCategory (Stacks.AlgebraicGeometry.Space.Modules.{u₁, u₁} B S hS X.obj X.property))
    (x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS X.obj) (a b : ℤ) : Prop :=
  Stacks.StacksDraft.TorAmplitude.HasTorAmplitudeCanonical
    (((Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS X.obj x X.property).presheafFiber (A := CommRingCat.{u₁})).obj
      (Stacks.AlgebraicGeometry.Space.inverseImageRingedSite B S hS f).O.obj)
    ((ModuleCat.restrictScalars.{u₁} (Stacks.AlgebraicGeometry.Space.inverseImageStalkRingHom B S hS f x)).mapDerivedCategory.obj
      ((Stacks.AlgebraicGeometry.Space.geometricStalkFunctor B S hS x).mapDerivedCategory.obj E)) a b

/-- The geometric stalks of `E` are bounded locally on the small étale site of `X`: every chart
`U` carries a covering sieve on each member `V` of which one interval contains the Tor amplitude
of `E` at every geometric point lifting to `V`. -/
def _root_.Stacks.AlgebraicGeometry.Space.HasLocalStalkTorBound (E : DerivedCategory (Stacks.AlgebraicGeometry.Space.Modules.{u₁, u₁} B S hS X.obj X.property)) : Prop :=
  ∀ U : (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property).C, ∃ R : Sieve U,
    R ∈ (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property).J U ∧
    ∀ ⦃V : (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property).C⦄ (k : V ⟶ U), R k → ∃ a b : ℤ,
      ∀ (x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS X.obj), (Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS X.obj x X.property).fiber.obj V →
        Stacks.AlgebraicGeometry.Space.GeometricStalkTorAmplitude B S hS f E x a b

variable
  [HasDerivedCategory.{e} (Stacks.AlgebraicGeometry.RingedSite.Modules.{u₁ + 1, u₁, u₁} (Stacks.AlgebraicGeometry.Space.inverseImageRingedSite B S hS f))]

/-- Sheafification of abelian presheaves on a slice of `(X_étale, f⁻¹𝒪_Y)`. -/
local instance (priority := high) _root_.Stacks.AlgebraicGeometry.Space.inverseImageSlice_hasSheafify_smallerBase
    (V : (Stacks.AlgebraicGeometry.Space.inverseImageRingedSite B S hS f).C) :
    HasSheafify ((Stacks.AlgebraicGeometry.Space.inverseImageRingedSite B S hS f).over V).J AddCommGrpCat.{u₁} :=
  Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify_over_addCommGrpCat B S hS X.obj X.property V

attribute [local instance] Stacks.AlgebraicGeometry.Space.inverseImageRingedSite_hasWeakSheafify_over
  Stacks.AlgebraicGeometry.Space.inverseImageRingedSite_wEqualsLocallyBijective_over
  Stacks.AlgebraicGeometry.RingedSite.sliceHasSheafify Stacks.AlgebraicGeometry.RingedSite.sliceWEqualsLocallyBijective
  Stacks.AlgebraicGeometry.RingedSite.sliceRestrictionPreservesFiniteLimits
  Stacks.AlgebraicGeometry.RingedSite.sliceRestrictionPreservesFiniteColimits

variable
    [∀ U : (Stacks.AlgebraicGeometry.Space.inverseImageRingedSite B S hS f).C,
      HasDerivedCategory.{e}
        (Stacks.AlgebraicGeometry.RingedSite.Modules.{u₁ + 1, u₁, u₁} ((Stacks.AlgebraicGeometry.Space.inverseImageRingedSite B S hS f).over U))]

attribute [local instance] Stacks.AlgebraicGeometry.RingedSite.sliceHasDerivedCategory
  Stacks.SheafOfModules.DerivedTensorProduct.sliceDerived
  Stacks.AlgebraicGeometry.Space.inverseImageRingedSite_slice_sheafTensor_additive
  Stacks.AlgebraicGeometry.Space.inverseImageRingedSite_slice_sheafTensor_obj_additive
  Stacks.AlgebraicGeometry.Space.inverseImageRingedSite_slice_hasMapBifunctor
  Stacks.SheafOfModules.DerivedTensorProduct.sliceTensorAdditive
  Stacks.SheafOfModules.DerivedTensorProduct.sliceTensorObjAdditive
  Stacks.SheafOfModules.DerivedTensorProduct.sliceHasMapBifunctor

open Stacks.SheafOfModules.DerivedTensorProduct in
/-- **The Tor clause of relative perfectness is a local bound on the geometric stalks.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.locallyHasFiniteTorDimension_derivedScalarRestriction_iff
    (T : ∀ U : (Stacks.AlgebraicGeometry.Space.inverseImageRingedSite B S hS f).C,
      Stacks.SheafOfModules.DerivedTensorProduct.{u₁ + 1, u₁, u₁, e}
        ((Stacks.AlgebraicGeometry.Space.inverseImageRingedSite B S hS f).over U))
    (E : DerivedCategory (Stacks.AlgebraicGeometry.Space.Modules.{u₁, u₁} B S hS X.obj X.property)) :
    LocallyHasFiniteTorDimension.{u₁ + 1, u₁, u₁, e} T
        ((Stacks.AlgebraicGeometry.Space.derivedScalarRestriction B S hS f).obj E) ↔
      Stacks.AlgebraicGeometry.Space.HasLocalStalkTorBound B S hS f E := by
  constructor
  · intro hE U
    obtain ⟨P, hP, hamp⟩ := hE U
    refine ⟨Sieve.generate P, hP, fun V k hk => ?_⟩
    obtain ⟨V', w, s, hs, rfl⟩ := hk
    obtain ⟨a, b, hab⟩ := hamp s hs
    refine ⟨a, b, fun x ξ => ?_⟩
    let Φ : (Stacks.AlgebraicGeometry.Space.inverseImageRingedSite B S hS
        f).J.Point.{u₁} := Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS X.obj x X.property
    have := Stacks.AlgebraicGeometry.Space.inverseImageSlice_hasSheafify_smallerBase B S hS f V'
    have := Stacks.AlgebraicGeometry.Space.inverseImageRingedSite_wEqualsLocallyBijective_over f V'
    have h₁ := hasTorAmplitudeCanonical_derivedModuleFiber.{u₁ + 1, u₁, u₁, e} (T V') _ a b
      hab (Φ.over ((Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS X.obj x X.property).fiber.map w ξ))
    have h₂ := (Stacks.AlgebraicGeometry.RingedSite.hasTorAmplitudeCanonical_derivedModuleFiber_over_iff Φ _ _ a b).1 h₁
    exact (Stacks.AlgebraicGeometry.Space.hasTorAmplitudeCanonical_iff_of_iso (Stacks.AlgebraicGeometry.Space.derivedScalarRestrictionStalkIso B S hS f x E)
      a b).1 h₂
  · intro hE
    refine locallyHasFiniteTorDimension_of_stalkwise_family T _
      (t := fun V => Σ x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS X.obj,
        (Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS X.obj x X.property).fiber.obj V)
      (fun V ψ => ((Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS X.obj ψ.1 X.property :
        (Stacks.AlgebraicGeometry.Space.inverseImageRingedSite B S hS f).J.Point.{u₁}).over ψ.2))
      (fun V => Stacks.AlgebraicGeometry.Space.isConservativeFamilyOfPoints_etaleSitePointOver B S hS X.property V) (fun U => ?_)
    obtain ⟨R, hR, hb⟩ := hE U
    refine ⟨R.arrows, by simpa only [Sieve.generate_sieve] using hR, fun V k hk => ?_⟩
    obtain ⟨a, b, hab⟩ := hb k hk
    refine ⟨a, b, fun ψ => ?_⟩
    let Φ : (Stacks.AlgebraicGeometry.Space.inverseImageRingedSite B S hS
        f).J.Point.{u₁} := Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS X.obj ψ.1 X.property
    exact (Stacks.AlgebraicGeometry.RingedSite.hasTorAmplitudeCanonical_derivedModuleFiber_over_iff Φ ψ.2 _ a b).2
      ((Stacks.AlgebraicGeometry.Space.hasTorAmplitudeCanonical_iff_of_iso (Stacks.AlgebraicGeometry.Space.derivedScalarRestrictionStalkIso B S hS f ψ.1 E)
        a b).2 (hab ψ.1 ψ.2))

end LocalStalkBound


/-! ### The geometric fibre as a hom functor of charts -/

section PointChart

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u₁}} {S : Scheme.{u₁}} {hS : B.Contains S}
  {F : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u₁}

/-- The chart of `F` on the field spectrum of a geometric point, given by the section the point
carries. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.geometricPointChart (x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS F) : CostructuredArrow yoneda F :=
  CostructuredArrow.mk (yonedaEquiv.symm x.val.value : yoneda.obj x.val.siteObject ⟶ F)

/-- A lift of a geometric point into an étale chart is a morphism of charts from its point
chart. -/
def _root_.Stacks.AlgebraicGeometry.Space.geometricFiberEquivHom (x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS F) (U : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS F) :
    Stacks.AlgebraicGeometry.Space.GeometricFiber B S hS F x U ≃
      (Stacks.AlgebraicGeometry.Space.geometricPointChart x ⟶ (Stacks.AlgebraicGeometry.Space.SmallEtale.inclusion B S hS F).obj U) where
  toFun p := CostructuredArrow.homMk p.val (by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
    exact p.property.trans (yonedaEquiv.apply_symm_apply _).symm)
  invFun k := ⟨k.left, by
    have hk := congrArg yonedaEquiv (CostructuredArrow.w k)
    rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map] at hk
    exact hk.trans (yonedaEquiv.apply_symm_apply _)⟩
  left_inv p := rfl
  right_inv k := by
    apply CostructuredArrow.hom_ext
    rfl

/-- **The geometric fibre functor is the hom functor out of the point chart.** -/
def _root_.Stacks.AlgebraicGeometry.Space.geometricFiberIsoCoyoneda (x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS F) :
    Stacks.AlgebraicGeometry.Space.geometricFiber B S hS F x ≅
      Stacks.AlgebraicGeometry.Space.SmallEtale.inclusion B S hS F ⋙ coyoneda.obj (op (Stacks.AlgebraicGeometry.Space.geometricPointChart x)) :=
  NatIso.ofComponents (fun U => (Stacks.AlgebraicGeometry.Space.geometricFiberEquivHom x U).toIso) (fun {U V} k => by
    ext p
    apply CostructuredArrow.hom_ext
    rfl)

end PointChart

section FiberTransport

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u₁}} {S₁ S₂ : Scheme.{u₁}} {hS₁ : B.Contains S₁} {hS₂ : B.Contains S₂}
  {F₁ : (Stacks.AlgebraicGeometry.BigFppfOver B S₁ hS₁)ᵒᵖ ⥤ Type u₁} {F₂ : (Stacks.AlgebraicGeometry.BigFppfOver B S₂ hS₂)ᵒᵖ ⥤ Type u₁}
  (Γ : CostructuredArrow yoneda F₁ ⥤ CostructuredArrow yoneda F₂) (hΓ : Γ.FullyFaithful)
  {x₁ : Stacks.AlgebraicGeometry.Space.GeometricPoint B S₁ hS₁ F₁} {x₂ : Stacks.AlgebraicGeometry.Space.GeometricPoint B S₂ hS₂ F₂}
  (ι : Γ.obj (Stacks.AlgebraicGeometry.Space.geometricPointChart x₁) ≅ Stacks.AlgebraicGeometry.Space.geometricPointChart x₂)

/-- **Geometric fibres along a fully faithful functor of charts**, matching the point charts. -/
def _root_.Stacks.AlgebraicGeometry.Space.geometricFiberIsoOfChartIso :
    Stacks.AlgebraicGeometry.Space.geometricFiber B S₁ hS₁ F₁ x₁ ≅
      Stacks.AlgebraicGeometry.Space.SmallEtale.inclusion B S₁ hS₁ F₁ ⋙ Γ ⋙ coyoneda.obj (op (Stacks.AlgebraicGeometry.Space.geometricPointChart x₂)) :=
  Stacks.AlgebraicGeometry.Space.geometricFiberIsoCoyoneda x₁ ≪≫
    NatIso.ofComponents (fun U => Equiv.toIso
      { toFun := fun p => ι.inv ≫ Γ.map p
        invFun := fun q => hΓ.preimage (ι.hom ≫ q)
        left_inv := fun p => by simp
        right_inv := fun q => by simp }) (fun {U V} k => by
        ext p
        simp)

end FiberTransport


section ChangeOfBasePoints

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u₁}} {W T : Scheme.{u₁}} {hW : B.Contains W} {hT : B.Contains T}
  (h : B.obj hW ⟶ B.obj hT)

/-- The section of `Λ_h F` that the extension of a chart carries is the factorization through `W`
of the structure morphism of the chart, with the section of the chart. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.yonedaEquiv_relocalizeChart {F : (Stacks.AlgebraicGeometry.BigFppfOver B W hW)ᵒᵖ ⥤ Type u₁}
    {U : Stacks.AlgebraicGeometry.BigFppfOver B W hW} (a : yoneda.obj U ⟶ F) :
    yonedaEquiv (Stacks.AlgebraicGeometry.relocalizeChart B W T hW hT h a) =
      Stacks.CategoryTheory.OverShriek.relocalizeMk h F (W := op ((Over.map h).obj U)) U.hom (yonedaEquiv a) rfl := by
  apply Subtype.ext
  change (⟨𝟙 U.left ≫ U.hom,
    a.app _ (Over.homMk (𝟙 U.left) rfl : Over.mk (𝟙 U.left ≫ U.hom) ⟶ U)⟩ :
      Σ ψ : ((Over.map h).obj U).left ⟶ B.obj hW, F.obj (op (Over.mk ψ))) = ⟨U.hom, yonedaEquiv a⟩
  rw [← map_yonedaEquiv]
  exact Stacks.CategoryTheory.OverShriek.sigmaMk_eq_self F _ _ (by simp)

/-- The charts of `F` over `W` and of `G` over `T`, for `ε : Λ_h F ≅ G`: extend along `h`, then
compose with `ε`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.smallerBaseChartsFunctor {F : (Stacks.AlgebraicGeometry.BigFppfOver B W hW)ᵒᵖ ⥤ Type u₁}
    {G : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ ⥤ Type u₁}
    (ε : (Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor h).obj F ≅ G) :
    CostructuredArrow yoneda F ⥤ CostructuredArrow yoneda G :=
  Stacks.AlgebraicGeometry.Space.relocalizeChartsFunctor B W T hW hT h F ⋙ (CostructuredArrow.mapIso ε).functor

/-- `AlgebraicGeometry.Space.smallerBaseChartsFunctor` is fully faithful. -/
def _root_.Stacks.AlgebraicGeometry.Space.smallerBaseChartsFunctorFullyFaithful {F : (Stacks.AlgebraicGeometry.BigFppfOver B W hW)ᵒᵖ ⥤ Type u₁}
    {G : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ ⥤ Type u₁}
    (ε : (Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor h).obj F ≅ G) :
    (Stacks.AlgebraicGeometry.Space.smallerBaseChartsFunctor h ε).FullyFaithful :=
  (Functor.FullyFaithful.ofFullyFaithful _).comp (CostructuredArrow.mapIso ε).fullyFaithfulFunctor

variable {Z : Stacks.AlgebraicGeometry.AlgebraicSpaces B W hW} {Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B T hT}
  (ε : (Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor h).obj Z.obj ≅ Y.obj)

/-- **The geometric fibres over the smaller base**: a geometric point `x'` of `Z` over `W` and a
geometric point `x` of `Y` over `T` whose point charts correspond have the same fibre functors,
along the equivalence of small étale sites. -/
def _root_.Stacks.AlgebraicGeometry.Space.smallerBaseFiberIso {x' : Stacks.AlgebraicGeometry.Space.GeometricPoint B W hW Z.obj} {x : Stacks.AlgebraicGeometry.Space.GeometricPoint B T hT Y.obj}
    (ι : (Stacks.AlgebraicGeometry.Space.smallerBaseChartsFunctor h ε).obj (Stacks.AlgebraicGeometry.Space.geometricPointChart x') ≅ Stacks.AlgebraicGeometry.Space.geometricPointChart x) :
    (Stacks.AlgebraicGeometry.Space.etaleSitePoint B W hW Z.obj x' Z.property).fiber ≅
      (Stacks.AlgebraicGeometry.Space.smallerBaseSmallEtaleEquivalenceOfIso B h ε).functor ⋙
        (Stacks.AlgebraicGeometry.Space.etaleSitePoint B T hT Y.obj x Y.property).fiber :=
  Stacks.AlgebraicGeometry.Space.geometricFiberIsoOfChartIso _ (Stacks.AlgebraicGeometry.Space.smallerBaseChartsFunctorFullyFaithful h ε) ι ≪≫
    Functor.isoWhiskerLeft (Stacks.AlgebraicGeometry.Space.smallerBaseSmallEtaleEquivalenceOfIso B h ε).functor
      (Stacks.AlgebraicGeometry.Space.geometricFiberIsoCoyoneda x).symm

/-- The lift matched with a lift `p` is the extension of `p` along `h`, read through the matching
of the point charts. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.smallerBaseFiberIso_hom_app_val {x' : Stacks.AlgebraicGeometry.Space.GeometricPoint B W hW Z.obj}
    {x : Stacks.AlgebraicGeometry.Space.GeometricPoint B T hT Y.obj}
    (ι : (Stacks.AlgebraicGeometry.Space.smallerBaseChartsFunctor h ε).obj (Stacks.AlgebraicGeometry.Space.geometricPointChart x') ≅ Stacks.AlgebraicGeometry.Space.geometricPointChart x)
    (U : Stacks.AlgebraicGeometry.Space.SmallEtale B W hW Z.obj) (p : Stacks.AlgebraicGeometry.Space.GeometricFiber B W hW Z.obj x' U) :
    ((Stacks.AlgebraicGeometry.Space.smallerBaseFiberIso h ε ι).hom.app U p).val = ι.inv.left ≫ (Over.map h).map p.val :=
  rfl

/-- A geometric point of `F` over `W`, read over `T`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.relocalizeGeometricPoint {F : (Stacks.AlgebraicGeometry.BigFppfOver B W hW)ᵒᵖ ⥤ Type u₁}
    (x' : Stacks.AlgebraicGeometry.Space.GeometricPoint B W hW F) :
    Stacks.AlgebraicGeometry.Space.GeometricPoint B T hT ((Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor h).obj F) :=
  ⟨x'.val.relocalize B W T hW hT h F, x'.property⟩

/-- The extension of the point chart of a field-valued point is the point chart of its
extension. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.relocalizeChart_yonedaEquiv_symm {F : (Stacks.AlgebraicGeometry.BigFppfOver B W hW)ᵒᵖ ⥤ Type u₁}
    (x' : Stacks.AlgebraicGeometry.Space.FieldValuedPoint B W hW F) :
    Stacks.AlgebraicGeometry.relocalizeChart B W T hW hT h (yonedaEquiv.symm x'.value : yoneda.obj x'.siteObject ⟶ F) =
      (yonedaEquiv.symm (x'.relocalize B W T hW hT h F).value :
        yoneda.obj ((Over.map h).obj x'.siteObject) ⟶ _) := by
  refine yonedaEquiv.injective ((Stacks.AlgebraicGeometry.Space.yonedaEquiv_relocalizeChart h _).trans ?_)
  refine Eq.trans ?_ (Equiv.apply_symm_apply yonedaEquiv _).symm
  exact congrArg (fun s : F.obj (op x'.siteObject) =>
    Stacks.CategoryTheory.OverShriek.relocalizeMk h F (W := op ((Over.map h).obj x'.siteObject)) x'.siteObject.hom s rfl)
    (Equiv.apply_symm_apply yonedaEquiv _)

/-- The point chart of the extension of a geometric point is the extension of its point chart. -/
def _root_.Stacks.AlgebraicGeometry.Space.smallerBasePointChartIso {F : (Stacks.AlgebraicGeometry.BigFppfOver B W hW)ᵒᵖ ⥤ Type u₁}
    {G : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ ⥤ Type u₁} (ε : (Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor h).obj F ≅ G)
    (x' : Stacks.AlgebraicGeometry.Space.GeometricPoint B W hW F) :
    (Stacks.AlgebraicGeometry.Space.smallerBaseChartsFunctor h ε).obj (Stacks.AlgebraicGeometry.Space.geometricPointChart x') ≅
      Stacks.AlgebraicGeometry.Space.geometricPointChart (Stacks.AlgebraicGeometry.Space.geometricPointMap ε.hom (Stacks.AlgebraicGeometry.Space.relocalizeGeometricPoint h x')) :=
  CostructuredArrow.isoMk (Iso.refl ((Over.map h).obj x'.val.siteObject))
    ((congrArg (· ≫ _) (yoneda.map_id _)).trans ((Category.id_comp _).trans
      ((congrArg (· ≫ ε.hom) (Stacks.AlgebraicGeometry.Space.relocalizeChart_yonedaEquiv_symm h x'.val)).trans
        (yonedaEquiv_symm_naturality_right _ ε.hom _)).symm))

/-- The extension of the chart of a section, followed by a morphism out of `Λ_h F`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.relocalizeChart_yonedaEquiv_symm_comp {F : (Stacks.AlgebraicGeometry.BigFppfOver B W hW)ᵒᵖ ⥤ Type u₁}
    {G : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ ⥤ Type u₁} {U : Stacks.AlgebraicGeometry.BigFppfOver B W hW} (s : F.obj (op U))
    (φ : (Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor h).obj F ⟶ G) :
    Stacks.AlgebraicGeometry.relocalizeChart B W T hW hT h (yonedaEquiv.symm s) ≫ φ =
      yonedaEquiv.symm (φ.app _ (Stacks.CategoryTheory.OverShriek.relocalizeMk h F (W := op ((Over.map h).obj U))
        U.hom s rfl)) := by
  refine yonedaEquiv.injective ?_
  refine Eq.trans (yonedaEquiv_comp _ φ) (Eq.trans ?_ (Equiv.apply_symm_apply yonedaEquiv _).symm)
  refine congrArg (φ.app _) ((Stacks.AlgebraicGeometry.Space.yonedaEquiv_relocalizeChart h _).trans ?_)
  exact congrArg (fun t : F.obj (op U) =>
    Stacks.CategoryTheory.OverShriek.relocalizeMk h F (W := op ((Over.map h).obj U)) U.hom t rfl)
    (Equiv.apply_symm_apply yonedaEquiv _)

/-- Restricting a section of `Λ_h F` along a morphism which is the identity on the underlying
object reads off the factorization the section carries. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.relocalize_map_of_left_eq_id {F : (Stacks.AlgebraicGeometry.BigFppfOver B W hW)ᵒᵖ ⥤ Type u₁}
    {V : Stacks.AlgebraicGeometry.BigFppfOver B T hT} (q : ((Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor h).obj F).obj (op V))
    (g : (Over.map h).obj (Over.mk q.val.1) ⟶ V) (hg : g.left = 𝟙 _) :
    ((Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor h).obj F).map g.op q =
      Stacks.CategoryTheory.OverShriek.relocalizeMk h F (W :=
          op ((Over.map h).obj (Over.mk q.val.1))) q.val.1 q.val.2 rfl :=
  Subtype.ext (Stacks.CategoryTheory.OverShriek.sigmaMk_eq_self F q.val.2 _ hg)

/-- A geometric point of `G` over `T`, read over `W` through `ε`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.derelocalizeGeometricPoint {F : (Stacks.AlgebraicGeometry.BigFppfOver B W hW)ᵒᵖ ⥤ Type u₁}
    {G : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ ⥤ Type u₁} (ε : (Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor h).obj F ≅ G)
    (x : Stacks.AlgebraicGeometry.Space.GeometricPoint B T hT G) : Stacks.AlgebraicGeometry.Space.GeometricPoint B W hW F :=
  ⟨(Stacks.AlgebraicGeometry.Space.FieldValuedPoint.map B T hT G ε.inv x.val).derelocalize B W T hW hT h F, x.property⟩

/-- Every geometric point over `T` arises from one over `W`, up to an isomorphism of point charts
which is the identity on the underlying scheme. -/
def _root_.Stacks.AlgebraicGeometry.Space.smallerBasePointChartIsoOfDerelocalize {F : (Stacks.AlgebraicGeometry.BigFppfOver B W hW)ᵒᵖ ⥤ Type u₁}
    {G : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ ⥤ Type u₁} (ε : (Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor h).obj F ≅ G)
    (x : Stacks.AlgebraicGeometry.Space.GeometricPoint B T hT G) :
    (Stacks.AlgebraicGeometry.Space.smallerBaseChartsFunctor h ε).obj (Stacks.AlgebraicGeometry.Space.geometricPointChart (Stacks.AlgebraicGeometry.Space.derelocalizeGeometricPoint h ε x)) ≅
      Stacks.AlgebraicGeometry.Space.geometricPointChart x :=
  let q := (Stacks.AlgebraicGeometry.Space.FieldValuedPoint.map B T hT G ε.inv x.val).value
  let ι₀ : (Over.map h).obj (Over.mk q.val.1) ≅ x.val.siteObject :=
    Over.isoMk (Iso.refl _) ((Category.id_comp _).trans (Stacks.CategoryTheory.OverShriek.relocalizeFactors h F q).symm)
  CostructuredArrow.isoMk ι₀ (by
    refine (yonedaEquiv_symm_naturality_left _ G _).trans ?_
    refine Eq.trans ?_ (Stacks.AlgebraicGeometry.Space.relocalizeChart_yonedaEquiv_symm_comp h q.val.2 ε.hom).symm
    refine congrArg yonedaEquiv.symm ?_
    have hx : x.val.value = ε.hom.app _ q := by
      change x.val.value =
        ε.hom.app (op x.val.siteObject) (ε.inv.app (op x.val.siteObject) x.val.value)
      exact (ConcreteCategory.congr_hom (ε.inv_hom_id_app (op x.val.siteObject)) x.val.value).symm
    refine (congrArg (G.map ι₀.hom.op) hx).trans ?_
    refine (NatTrans.naturality_apply ε.hom ι₀.hom.op q).symm.trans ?_
    exact congrArg (ε.hom.app _) (Stacks.AlgebraicGeometry.Space.relocalize_map_of_left_eq_id h q ι₀.hom rfl))

/-- **Matched point charts along a matched pair of morphisms.** If `f : F₁ ⟶ F₂` over `W` and
`g : G₁ ⟶ G₂` over `T` correspond through `ε₁` and `ε₂`, a matching of the point charts of `x'`
and `x` induces one of the point charts of their images, with the same underlying morphism. -/
def _root_.Stacks.AlgebraicGeometry.Space.smallerBasePointChartIsoMap {F₁ F₂ : (Stacks.AlgebraicGeometry.BigFppfOver B W hW)ᵒᵖ ⥤ Type u₁}
    {G₁ G₂ : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ ⥤ Type u₁}
    (ε₁ : (Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor h).obj F₁ ≅ G₁)
    (ε₂ : (Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor h).obj F₂ ≅ G₂) {f : F₁ ⟶ F₂} {g : G₁ ⟶ G₂}
    (hfg : ε₁.hom ≫ g = (Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor h).map f ≫ ε₂.hom)
    {x' : Stacks.AlgebraicGeometry.Space.GeometricPoint B W hW F₁} {x : Stacks.AlgebraicGeometry.Space.GeometricPoint B T hT G₁}
    (ι : (Stacks.AlgebraicGeometry.Space.smallerBaseChartsFunctor h ε₁).obj (Stacks.AlgebraicGeometry.Space.geometricPointChart x') ≅ Stacks.AlgebraicGeometry.Space.geometricPointChart x) :
    (Stacks.AlgebraicGeometry.Space.smallerBaseChartsFunctor h ε₂).obj (Stacks.AlgebraicGeometry.Space.geometricPointChart (Stacks.AlgebraicGeometry.Space.geometricPointMap f x')) ≅
      Stacks.AlgebraicGeometry.Space.geometricPointChart (Stacks.AlgebraicGeometry.Space.geometricPointMap g x) :=
  CostructuredArrow.isoMk ((CostructuredArrow.proj yoneda G₁).mapIso ι) (by
    have hι := CostructuredArrow.w ι.hom
    change yoneda.map ι.hom.left ≫ yonedaEquiv.symm (g.app _ x.val.value) =
      Stacks.AlgebraicGeometry.relocalizeChart B W T hW hT h (yonedaEquiv.symm (f.app _ x'.val.value)) ≫ ε₂.hom
    rw [← yonedaEquiv_symm_naturality_right, ← yonedaEquiv_symm_naturality_right,
      ← Stacks.AlgebraicGeometry.relocalizeChart_comp, Category.assoc, ← hfg, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ g) hι)

/-- The lifts matched by `AlgebraicGeometry.Space.smallerBaseFiberIso` at a point and at its
image are compatible with a morphism of charts over `f`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.smallerBaseFiberIso_hom_app_val_comp {Z₁ Z₂ : Stacks.AlgebraicGeometry.AlgebraicSpaces B W hW}
    {Y₁ Y₂ : Stacks.AlgebraicGeometry.AlgebraicSpaces B T hT}
    (ε₁ : (Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor h).obj Z₁.obj ≅ Y₁.obj)
    (ε₂ : (Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor h).obj Z₂.obj ≅ Y₂.obj) {f : Z₁ ⟶ Z₂} {g : Y₁ ⟶ Y₂}
    (hfg : ε₁.hom ≫ g.hom = (Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor h).map f.hom ≫ ε₂.hom)
    {x' : Stacks.AlgebraicGeometry.Space.GeometricPoint B W hW Z₁.obj} {x : Stacks.AlgebraicGeometry.Space.GeometricPoint B T hT Y₁.obj}
    (ι : (Stacks.AlgebraicGeometry.Space.smallerBaseChartsFunctor h ε₁).obj (Stacks.AlgebraicGeometry.Space.geometricPointChart x') ≅ Stacks.AlgebraicGeometry.Space.geometricPointChart x)
    {U : Stacks.AlgebraicGeometry.Space.SmallEtale B W hW Z₁.obj} {V : Stacks.AlgebraicGeometry.Space.SmallEtale B W hW Z₂.obj}
    (p : Stacks.AlgebraicGeometry.Space.GeometricFiber B W hW Z₁.obj x' U)
    (q : Stacks.AlgebraicGeometry.Space.GeometricFiber B W hW Z₂.obj (Stacks.AlgebraicGeometry.Space.geometricPointMap f.hom x') V)
    (g' : U.obj.left ⟶ V.obj.left) (hpq : p.val ≫ g' = q.val) :
    ((Stacks.AlgebraicGeometry.Space.smallerBaseFiberIso h ε₁ ι).hom.app U p).val ≫ (Over.map h).map g' =
      ((Stacks.AlgebraicGeometry.Space.smallerBaseFiberIso h ε₂ (Stacks.AlgebraicGeometry.Space.smallerBasePointChartIsoMap h ε₁ ε₂ hfg ι)).hom.app V q).val :=
  (Category.assoc _ _ _).trans (congrArg (ι.inv.left ≫ ·)
    (((Over.map h).map_comp _ _).symm.trans (congrArg (Over.map h).map hpq)))

end ChangeOfBasePoints





section StalkStructureMap

open CategoryTheory.GrothendieckTopology

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u₁}} {W T : Scheme.{u₁}} {hW : B.Contains W} {hT : B.Contains T}
  (h : B.obj hW ⟶ B.obj hT)

/-- The stalks of the structure sheaves at matched geometric points over the two bases. -/
def _root_.Stacks.AlgebraicGeometry.Space.smallerBaseStalkRingIso {Z : Stacks.AlgebraicGeometry.AlgebraicSpaces B W hW} {Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B T hT}
    (ε : (Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor h).obj Z.obj ≅ Y.obj)
    {x' : Stacks.AlgebraicGeometry.Space.GeometricPoint B W hW Z.obj} {x : Stacks.AlgebraicGeometry.Space.GeometricPoint B T hT Y.obj}
    (ι : (Stacks.AlgebraicGeometry.Space.smallerBaseChartsFunctor h ε).obj (Stacks.AlgebraicGeometry.Space.geometricPointChart x') ≅ Stacks.AlgebraicGeometry.Space.geometricPointChart x) :
    ((Stacks.AlgebraicGeometry.Space.etaleSitePoint B W hW Z.obj x' Z.property).presheafFiber (A := CommRingCat.{u₁})).obj
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B W hW Z).O.obj ≅
      ((Stacks.AlgebraicGeometry.Space.etaleSitePoint B T hT Y.obj x Y.property).presheafFiber (A := CommRingCat.{u₁})).obj
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B T hT Y).O.obj :=
  Stacks.CategoryTheory.GrothendieckTopology.Point.presheafFiberIsoOfEquivalence (Stacks.AlgebraicGeometry.Space.smallerBaseSmallEtaleEquivalenceOfIso B h ε)
    (Stacks.AlgebraicGeometry.Space.etaleSitePoint B W hW Z.obj x' Z.property) (Stacks.AlgebraicGeometry.Space.etaleSitePoint B T hT Y.obj x Y.property)
    (Stacks.AlgebraicGeometry.Space.smallerBaseFiberIso h ε ι) (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B T hT Y).O.obj

/-- `AlgebraicGeometry.Space.smallerBaseStalkRingIso` takes germs to germs. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.smallerBaseStalkRingIso_hom_germ {Z : Stacks.AlgebraicGeometry.AlgebraicSpaces B W hW}
    {Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B T hT} (ε : (Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor h).obj Z.obj ≅ Y.obj)
    {x' : Stacks.AlgebraicGeometry.Space.GeometricPoint B W hW Z.obj} {x : Stacks.AlgebraicGeometry.Space.GeometricPoint B T hT Y.obj}
    (ι : (Stacks.AlgebraicGeometry.Space.smallerBaseChartsFunctor h ε).obj (Stacks.AlgebraicGeometry.Space.geometricPointChart x') ≅ Stacks.AlgebraicGeometry.Space.geometricPointChart x)
    (U : Stacks.AlgebraicGeometry.Space.SmallEtale B W hW Z.obj) (ξ : Stacks.AlgebraicGeometry.Space.GeometricFiber B W hW Z.obj x' U)
    (s : (Stacks.AlgebraicGeometry.Space.structurePresheaf B W hW Z.obj).obj (op U)) :
    (Stacks.AlgebraicGeometry.Space.smallerBaseStalkRingIso h ε ι).hom
        ((Stacks.AlgebraicGeometry.Space.etaleSitePoint B W hW Z.obj x' Z.property).toPresheafFiber U ξ
          (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B W hW Z).O.obj s) =
      (Stacks.AlgebraicGeometry.Space.etaleSitePoint B T hT Y.obj x Y.property).toPresheafFiber
        ((Stacks.AlgebraicGeometry.Space.smallerBaseSmallEtaleEquivalenceOfIso B h ε).functor.obj U)
        ((Stacks.AlgebraicGeometry.Space.smallerBaseFiberIso h ε ι).hom.app U ξ) (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B T hT Y).O.obj s :=
  ConcreteCategory.congr_hom (Stacks.CategoryTheory.GrothendieckTopology.Point.toPresheafFiber_presheafFiberIsoOfEquivalence_hom
    (Stacks.AlgebraicGeometry.Space.smallerBaseSmallEtaleEquivalenceOfIso B h ε) (Stacks.AlgebraicGeometry.Space.etaleSitePoint B W hW Z.obj x' Z.property)
    (Stacks.AlgebraicGeometry.Space.etaleSitePoint B T hT Y.obj x Y.property) (Stacks.AlgebraicGeometry.Space.smallerBaseFiberIso h ε ι)
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B T hT Y).O.obj U ξ) s

/-- The inverse of `AlgebraicGeometry.Space.smallerBaseStalkRingIso` takes germs to germs. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.smallerBaseStalkRingIso_inv_germ {Z : Stacks.AlgebraicGeometry.AlgebraicSpaces B W hW}
    {Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B T hT} (ε : (Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor h).obj Z.obj ≅ Y.obj)
    {x' : Stacks.AlgebraicGeometry.Space.GeometricPoint B W hW Z.obj} {x : Stacks.AlgebraicGeometry.Space.GeometricPoint B T hT Y.obj}
    (ι : (Stacks.AlgebraicGeometry.Space.smallerBaseChartsFunctor h ε).obj (Stacks.AlgebraicGeometry.Space.geometricPointChart x') ≅ Stacks.AlgebraicGeometry.Space.geometricPointChart x)
    (U : Stacks.AlgebraicGeometry.Space.SmallEtale B W hW Z.obj) (ξ : Stacks.AlgebraicGeometry.Space.GeometricFiber B W hW Z.obj x' U)
    (s : (Stacks.AlgebraicGeometry.Space.structurePresheaf B W hW Z.obj).obj (op U)) :
    (Stacks.AlgebraicGeometry.Space.smallerBaseStalkRingIso h ε ι).inv
        ((Stacks.AlgebraicGeometry.Space.etaleSitePoint B T hT Y.obj x Y.property).toPresheafFiber
          ((Stacks.AlgebraicGeometry.Space.smallerBaseSmallEtaleEquivalenceOfIso B h ε).functor.obj U)
          ((Stacks.AlgebraicGeometry.Space.smallerBaseFiberIso h ε ι).hom.app U ξ) (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B T hT Y).O.obj s) =
      (Stacks.AlgebraicGeometry.Space.etaleSitePoint B W hW Z.obj x' Z.property).toPresheafFiber U ξ
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B W hW Z).O.obj s := by
  rw [← Stacks.AlgebraicGeometry.Space.smallerBaseStalkRingIso_hom_germ]
  exact ConcreteCategory.congr_hom (Stacks.AlgebraicGeometry.Space.smallerBaseStalkRingIso h ε ι).hom_inv_id _

variable {Z₁ Z₂ : Stacks.AlgebraicGeometry.AlgebraicSpaces B W hW} {Y₁ Y₂ : Stacks.AlgebraicGeometry.AlgebraicSpaces B T hT}
  (ε₁ : (Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor h).obj Z₁.obj ≅ Y₁.obj)
  (ε₂ : (Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor h).obj Z₂.obj ≅ Y₂.obj) {f : Z₁ ⟶ Z₂} {g : Y₁ ⟶ Y₂}
  (hfg : ε₁.hom ≫ g.hom = (Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor h).map f.hom ≫ ε₂.hom)
  {x' : Stacks.AlgebraicGeometry.Space.GeometricPoint B W hW Z₁.obj} {x : Stacks.AlgebraicGeometry.Space.GeometricPoint B T hT Y₁.obj}
  (ι : (Stacks.AlgebraicGeometry.Space.smallerBaseChartsFunctor h ε₁).obj (Stacks.AlgebraicGeometry.Space.geometricPointChart x') ≅ Stacks.AlgebraicGeometry.Space.geometricPointChart x)

include hfg in
/-- A commutative diagram of étale charts over `f`, read over `T`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.smallerBase_chartDiagram_comm {U : Stacks.AlgebraicGeometry.Space.SmallEtale B W hW Z₁.obj} {V : Stacks.AlgebraicGeometry.Space.SmallEtale B W hW Z₂.obj}
    (g' : U.obj.left ⟶ V.obj.left) (hcomm : U.obj.hom ≫ f.hom = CategoryTheory.yoneda.map g' ≫ V.obj.hom) :
    ((Stacks.AlgebraicGeometry.Space.smallerBaseSmallEtaleEquivalenceOfIso B h ε₁).functor.obj U).obj.hom ≫ g.hom =
      CategoryTheory.yoneda.map ((Over.map h).map g') ≫
        ((Stacks.AlgebraicGeometry.Space.smallerBaseSmallEtaleEquivalenceOfIso B h ε₂).functor.obj V).obj.hom := by
  change (Stacks.AlgebraicGeometry.relocalizeChart B W T hW hT h U.obj.hom ≫ ε₁.hom) ≫ g.hom =
    CategoryTheory.yoneda.map ((Over.map h).map g') ≫ (Stacks.AlgebraicGeometry.relocalizeChart B W T hW hT h V.obj.hom ≫ ε₂.hom)
  rw [Category.assoc, hfg, ← Category.assoc, Stacks.AlgebraicGeometry.relocalizeChart_comp, hcomm,
    ← Stacks.AlgebraicGeometry.relocalizeChart_naturality, Category.assoc]

/-- **The fibre of the structure map over the smaller base**: at matched geometric points, the
fibre at `x'` of the structure map of `f` is the fibre at `x` of the structure map of `g`, read
through the comparisons of the stalks. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.stalkStructureMap_smallerBase :
    Stacks.AlgebraicGeometry.Space.stalkStructureMap B W hW f x' =
      (Stacks.AlgebraicGeometry.Space.smallerBaseStalkRingIso h ε₂ (Stacks.AlgebraicGeometry.Space.smallerBasePointChartIsoMap h ε₁ ε₂ hfg ι)).hom ≫
        Stacks.AlgebraicGeometry.Space.stalkStructureMap B T hT g x ≫ (Stacks.AlgebraicGeometry.Space.smallerBaseStalkRingIso h ε₁ ι).inv := by
  set φ := (Stacks.AlgebraicGeometry.Space.smallerBaseStalkRingIso h ε₂ (Stacks.AlgebraicGeometry.Space.smallerBasePointChartIsoMap h ε₁ ε₂ hfg ι)).hom ≫
        Stacks.AlgebraicGeometry.Space.stalkStructureMap B T hT g x ≫ (Stacks.AlgebraicGeometry.Space.smallerBaseStalkRingIso h ε₁ ι).inv with hφ
  have key : Stacks.AlgebraicGeometry.Space.IsEtaleLocalRingMap f.hom x'
      (((Stacks.AlgebraicGeometry.Space.pointStalkRingEquiv B W hW Z₁ x').toRingHom.comp φ.hom).comp
        (Stacks.AlgebraicGeometry.Space.pointStalkRingEquiv B W hW Z₂ (Stacks.AlgebraicGeometry.Space.geometricPointMap f.hom x')).symm.toRingHom) := by
    intro U V g' hcomm hpoint
    refine RingHom.ext fun s => ?_
    have hY : (Stacks.AlgebraicGeometry.Space.pointStalkRingEquiv B W hW Z₂ (Stacks.AlgebraicGeometry.Space.geometricPointMap f.hom x')).symm
        (Stacks.AlgebraicGeometry.Space.etaleLocalRingGerm B W hW Z₂.obj (Stacks.AlgebraicGeometry.Space.geometricPointMap f.hom x') (op V) s) =
        (Stacks.AlgebraicGeometry.Space.etaleSitePoint B W hW Z₂.obj (Stacks.AlgebraicGeometry.Space.geometricPointMap f.hom x')
            Z₂.property).toPresheafFiber V.chart
          ⟨V.point, V.point_comp⟩ (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B W hW Z₂).O.obj s := by
      rw [RingEquiv.symm_apply_eq]
      exact (Stacks.AlgebraicGeometry.Space.pointStalkRingEquiv_germ_neighborhood B W hW Z₂ _ V s).symm
    have hX := Stacks.AlgebraicGeometry.Space.pointStalkRingEquiv_germ_neighborhood B W hW Z₁ x' U
      (Scheme.Γ.map (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map g')) s)
    let d : Stacks.AlgebraicGeometry.Space.ChartDiagram B T hT Y₁.obj Y₂.obj g.hom :=
      ⟨(Stacks.AlgebraicGeometry.Space.smallerBaseSmallEtaleEquivalenceOfIso B h ε₁).functor.obj U.chart,
        (Stacks.AlgebraicGeometry.Space.smallerBaseSmallEtaleEquivalenceOfIso B h ε₂).functor.obj V.chart,
        (Over.map h).map g', Stacks.AlgebraicGeometry.Space.smallerBase_chartDiagram_comm h ε₁ ε₂ hfg g' hcomm⟩
    have hd := Stacks.AlgebraicGeometry.Space.stalkStructureMap_toPresheafFiber B T hT g x d
      ((Stacks.AlgebraicGeometry.Space.smallerBaseFiberIso h ε₁ ι).hom.app U.chart ⟨U.point, U.point_comp⟩)
      ((Stacks.AlgebraicGeometry.Space.smallerBaseFiberIso h ε₂ (Stacks.AlgebraicGeometry.Space.smallerBasePointChartIsoMap h ε₁ ε₂ hfg ι)).hom.app V.chart
        ⟨V.point, V.point_comp⟩)
      (Stacks.AlgebraicGeometry.Space.smallerBaseFiberIso_hom_app_val_comp h ε₁ ε₂ hfg ι _ _ g' hpoint) s
    change _ = Stacks.AlgebraicGeometry.Space.pointStalkRingEquiv B W hW Z₁ x' (φ.hom
      ((Stacks.AlgebraicGeometry.Space.pointStalkRingEquiv B W hW Z₂ (Stacks.AlgebraicGeometry.Space.geometricPointMap f.hom x')).symm
        (Stacks.AlgebraicGeometry.Space.etaleLocalRingGerm B W hW Z₂.obj (Stacks.AlgebraicGeometry.Space.geometricPointMap f.hom x') (op V) s)))
    rw [hY, hφ]
    change _ = Stacks.AlgebraicGeometry.Space.pointStalkRingEquiv B W hW Z₁ x' ((Stacks.AlgebraicGeometry.Space.smallerBaseStalkRingIso h ε₁ ι).inv
      (Stacks.AlgebraicGeometry.Space.stalkStructureMap B T hT g x ((Stacks.AlgebraicGeometry.Space.smallerBaseStalkRingIso h ε₂
        (Stacks.AlgebraicGeometry.Space.smallerBasePointChartIsoMap h ε₁ ε₂ hfg ι)).hom
          ((Stacks.AlgebraicGeometry.Space.etaleSitePoint B W hW Z₂.obj (Stacks.AlgebraicGeometry.Space.geometricPointMap f.hom x')
              Z₂.property).toPresheafFiber V.chart
            ⟨V.point, V.point_comp⟩ (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B W hW Z₂).O.obj s))))
    have e1 := Stacks.AlgebraicGeometry.Space.smallerBaseStalkRingIso_hom_germ h ε₂ (Stacks.AlgebraicGeometry.Space.smallerBasePointChartIsoMap h ε₁ ε₂ hfg ι)
      V.chart ⟨V.point, V.point_comp⟩ s
    have e3 := Stacks.AlgebraicGeometry.Space.smallerBaseStalkRingIso_inv_germ h ε₁ ι U.chart ⟨U.point, U.point_comp⟩
      (Scheme.Γ.map (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map g')) s)
    refine hX.symm.trans (congrArg (Stacks.AlgebraicGeometry.Space.pointStalkRingEquiv B W hW Z₁ x') ?_)
    refine e3.symm.trans ?_
    refine Eq.trans ?_ (congrArg (fun z => (Stacks.AlgebraicGeometry.Space.smallerBaseStalkRingIso h ε₁ ι).inv
      (Stacks.AlgebraicGeometry.Space.stalkStructureMap B T hT g x z)) e1).symm
    exact congrArg (fun z => (Stacks.AlgebraicGeometry.Space.smallerBaseStalkRingIso h ε₁ ι).inv z) hd.symm
  have huniq := (Stacks.AlgebraicGeometry.Space.existsUnique_etaleLocalRingMap Z₁.property f.hom x').unique key
    (Stacks.AlgebraicGeometry.Space.isEtaleLocalRingMap_stalkStructureMap B W hW f x')
  ext z
  have h2 := DFunLike.congr_fun huniq (Stacks.AlgebraicGeometry.Space.pointStalkRingEquiv B W hW Z₂ (Stacks.AlgebraicGeometry.Space.geometricPointMap f.hom x') z)
  simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom] at h2
  have h3 := ((Stacks.AlgebraicGeometry.Space.pointStalkRingEquiv B W hW Z₁ x').injective h2).symm
  have e := (Stacks.AlgebraicGeometry.Space.pointStalkRingEquiv B W hW Z₂ (Stacks.AlgebraicGeometry.Space.geometricPointMap f.hom x')).symm_apply_apply z
  exact (congrArg (fun w => (Stacks.AlgebraicGeometry.Space.stalkStructureMap B W hW f x').hom w) e).symm.trans
    (h3.trans (congrArg φ.hom e))

end StalkStructureMap



section RestrictScalarsTorAmplitude

attribute [local instance 10000] HasDerivedCategory.standard

variable {R₀ R₁ R₂ : Type u₁} [CommRing R₀] [CommRing R₁] [CommRing R₂]

/-- Derived restriction of scalars along a composite is the composite of derived restrictions of
scalars. -/
def _root_.Stacks.AlgebraicGeometry.Space.restrictScalarsMapDerivedCompIso (β : R₀ →+* R₁) (σ : R₁ →+* R₂) (τ : R₀ →+* R₂)
    (hτ : τ = σ.comp β) (N : DerivedCategory (ModuleCat.{u₁} R₂)) :
    (ModuleCat.restrictScalars.{u₁} τ).mapDerivedCategory.obj N ≅
      (ModuleCat.restrictScalars.{u₁} β).mapDerivedCategory.obj
        ((ModuleCat.restrictScalars.{u₁} σ).mapDerivedCategory.obj N) :=
  (Stacks.CategoryTheory.Functor.mapDerivedCategoryCompIsoOfIso
    (ModuleCat.restrictScalarsComp'.{u₁} β σ τ hτ).symm).app N

/-- **Tor amplitude over a source ring isomorphic to the base ring of a restriction of
scalars.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.hasTorAmplitudeCanonical_restrictScalars_iff_of_ringEquiv (ι : R₀ ≃+* R₁)
    (σ : R₁ →+* R₂) (τ : R₀ →+* R₂) (hτ : τ = σ.comp ι.toRingHom)
    (N : DerivedCategory (ModuleCat.{u₁} R₂)) (a b : ℤ) :
    Stacks.StacksDraft.TorAmplitude.HasTorAmplitudeCanonical R₁
        ((ModuleCat.restrictScalars.{u₁} σ).mapDerivedCategory.obj N) a b ↔
      Stacks.StacksDraft.TorAmplitude.HasTorAmplitudeCanonical R₀
        ((ModuleCat.restrictScalars.{u₁} τ).mapDerivedCategory.obj N) a b := by
  refine (Stacks.AlgebraicGeometry.Scheme.Hom.hasTorAmplitudeCanonical_restrictScalars_ringEquiv_obj_iff ι _ a b).symm.trans
    (Stacks.AlgebraicGeometry.Space.hasTorAmplitudeCanonical_iff_of_iso (Stacks.AlgebraicGeometry.Space.restrictScalarsMapDerivedCompIso ι.toRingHom σ τ hτ N)
      a b).symm

end RestrictScalarsTorAmplitude


section StalkTorAmplitudeStructureMap

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] Stacks.hasSheafCompose_forget₂_commRingCat

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u₁}) (S : Scheme.{u₁}) (hS : B.Contains S)
    {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (f : X ⟶ Y)

/-- The Tor amplitude of a geometric stalk read over `(f⁻¹𝒪_Y)_x̄` is its Tor amplitude read over
`𝒪_{Y, f(x̄)}` along the fibre of the structure map (Stacks 04K2). -/
theorem _root_.Stacks.AlgebraicGeometry.Space.stalkTorAmplitude_iff_stalkStructureMap
    (E : DerivedCategory (Stacks.AlgebraicGeometry.Space.Modules.{u₁, u₁} B S hS X.obj X.property)) (x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S
        hS X.obj)
    (a b : ℤ) :
    Stacks.AlgebraicGeometry.Space.GeometricStalkTorAmplitude B S hS f E x a b ↔
      Stacks.StacksDraft.TorAmplitude.HasTorAmplitudeCanonical
        (((Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS Y.obj (Stacks.AlgebraicGeometry.Space.geometricPointMap f.hom x) Y.property).sheafFiber
          (A := CommRingCat.{u₁})).obj (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y).O)
        ((ModuleCat.restrictScalars.{u₁} (Stacks.AlgebraicGeometry.Space.stalkStructureMap B S hS f x).hom).mapDerivedCategory.obj
          ((Stacks.AlgebraicGeometry.Space.geometricStalkFunctor B S hS x).mapDerivedCategory.obj E)) a b :=
  Stacks.AlgebraicGeometry.Space.hasTorAmplitudeCanonical_restrictScalars_iff_of_ringEquiv
    ((Stacks.AlgebraicGeometry.Space.smallEtaleInverseImageFiberRingIso B S hS f x).app
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y).O).commRingCatIsoToRingEquiv
    (Stacks.AlgebraicGeometry.Space.inverseImageStalkRingHom B S hS f x) (Stacks.AlgebraicGeometry.Space.stalkStructureMap B S hS f x).hom
    (RingHom.ext fun z => (Stacks.AlgebraicGeometry.Space.inverseImageStalkRingHom_fiberRingIso B S hS f x z).symm) _ a b

end StalkTorAmplitudeStructureMap


section MatchedStalks

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] Stacks.hasSheafCompose_forget₂_commRingCat

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u₁}} {W T : Scheme.{u₁}} {hW : B.Contains W} {hT : B.Contains T}
  (h : B.obj hW ⟶ B.obj hT)

/-- `AlgebraicGeometry.Space.smallerBaseStalkRingIso` as a ring homomorphism, with its source and
target spelled as the stalks of the structure sheaves of the small étale ringed sites. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.smallerBaseStalkRingHom {Z : Stacks.AlgebraicGeometry.AlgebraicSpaces B W hW} {Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B T hT}
    (ε : (Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor h).obj Z.obj ≅ Y.obj)
    {x' : Stacks.AlgebraicGeometry.Space.GeometricPoint B W hW Z.obj} {x : Stacks.AlgebraicGeometry.Space.GeometricPoint B T hT Y.obj}
    (ι : (Stacks.AlgebraicGeometry.Space.smallerBaseChartsFunctor h ε).obj (Stacks.AlgebraicGeometry.Space.geometricPointChart x') ≅ Stacks.AlgebraicGeometry.Space.geometricPointChart x) :
    ((Stacks.AlgebraicGeometry.Space.etaleSitePoint B W hW Z.obj x' Z.property).presheafFiber (A := CommRingCat.{u₁})).obj
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B W hW Z.obj Z.property).O.obj ⟶
      ((Stacks.AlgebraicGeometry.Space.etaleSitePoint B T hT Y.obj x Y.property).presheafFiber (A := CommRingCat.{u₁})).obj
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B T hT Y.obj Y.property).O.obj :=
  (Stacks.AlgebraicGeometry.Space.smallerBaseStalkRingIso h ε ι).hom

/-- **The derived geometric stalks over the smaller base**: at matched geometric points, the
derived stalk of the object corresponding to `E` is the derived stalk of `E`, with its scalars
restricted along the comparison of the stalks of the structure sheaves. -/
def _root_.Stacks.AlgebraicGeometry.Space.smallerBaseDerivedStalkIso {Z : Stacks.AlgebraicGeometry.AlgebraicSpaces B W hW} {Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B T hT}
    (ε : (Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor h).obj Z.obj ≅ Y.obj)
    {x' : Stacks.AlgebraicGeometry.Space.GeometricPoint B W hW Z.obj} {x : Stacks.AlgebraicGeometry.Space.GeometricPoint B T hT Y.obj}
    (ι : (Stacks.AlgebraicGeometry.Space.smallerBaseChartsFunctor h ε).obj (Stacks.AlgebraicGeometry.Space.geometricPointChart x') ≅ Stacks.AlgebraicGeometry.Space.geometricPointChart x)
    (E : DerivedCategory (Stacks.AlgebraicGeometry.Space.Modules.{u₁, u₁} B T hT Y.obj Y.property)) :
    (Stacks.AlgebraicGeometry.Space.geometricStalkFunctor B W hW x').mapDerivedCategory.obj
        ((Stacks.AlgebraicGeometry.Space.smallerBaseDerivedEquivalence B h ε).functor.obj E) ≅
      (ModuleCat.restrictScalars.{u₁} (Stacks.AlgebraicGeometry.Space.smallerBaseStalkRingHom h ε ι).hom).mapDerivedCategory.obj
        ((Stacks.AlgebraicGeometry.Space.geometricStalkFunctor B T hT x).mapDerivedCategory.obj E) :=
  let N : (Stacks.AlgebraicGeometry.Space.smallerBaseModulesEquivalenceOfIso B h ε).functor ⋙ Stacks.AlgebraicGeometry.Space.geometricStalkFunctor B W hW x' ≅
      Stacks.AlgebraicGeometry.Space.geometricStalkFunctor B T hT x ⋙
        ModuleCat.restrictScalars.{u₁} (Stacks.AlgebraicGeometry.Space.smallerBaseStalkRingHom h ε ι).hom :=
    Stacks.reindexModuleStalkNatIso (Stacks.AlgebraicGeometry.Space.smallerBaseSmallEtaleEquivalenceOfIso B h ε)
      (Stacks.AlgebraicGeometry.Space.etaleSitePoint B W hW Z.obj x' Z.property) (Stacks.AlgebraicGeometry.Space.etaleSitePoint B T hT Y.obj x Y.property)
      (Stacks.AlgebraicGeometry.Space.smallerBaseFiberIso h ε ι) (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B T hT Y).O
      (J' := Stacks.AlgebraicGeometry.Space.SmallEtale.topology B W hW Z.obj)
  let K := DerivedCategory.Q.objPreimage E
  let eK : DerivedCategory.Q.obj K ≅ E := DerivedCategory.Q.objObjPreimageIso E
  let F₂ := Stacks.AlgebraicGeometry.Space.geometricStalkFunctor B W hW x'
  let G₁ := Stacks.AlgebraicGeometry.Space.geometricStalkFunctor B T hT x
  let G₂ := ModuleCat.restrictScalars.{u₁} (Stacks.AlgebraicGeometry.Space.smallerBaseStalkRingHom h ε ι).hom
  let Φ := (Stacks.AlgebraicGeometry.Space.smallerBaseModulesEquivalenceOfIso B h ε).functor
  let c : (F₂.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≅
      (G₂.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((G₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
    HomologicalComplex.Hom.isoOfComponents (fun i => N.app (K.X i))
      (fun i j _ => (N.hom.naturality (K.d i j)).symm)
  F₂.mapDerivedCategory.mapIso ((Stacks.AlgebraicGeometry.Space.smallerBaseDerivedEquivalence B h ε).functor.mapIso eK.symm) ≪≫
    F₂.mapDerivedCategory.mapIso ((Stacks.AlgebraicGeometry.Space.smallerBaseDerivedEquivalenceFactors B h ε).app K) ≪≫
    F₂.mapDerivedCategoryFactors.app ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≪≫
    DerivedCategory.Q.mapIso c ≪≫
    (G₂.mapDerivedCategoryFactors.app
      ((G₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)).symm ≪≫
    G₂.mapDerivedCategory.mapIso (G₁.mapDerivedCategoryFactors.app K).symm ≪≫
    G₂.mapDerivedCategory.mapIso (G₁.mapDerivedCategory.mapIso eK)

variable {Z₁ Z₂ : Stacks.AlgebraicGeometry.AlgebraicSpaces B W hW} {Y₁ Y₂ : Stacks.AlgebraicGeometry.AlgebraicSpaces B T hT}
  (ε₁ : (Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor h).obj Z₁.obj ≅ Y₁.obj)
  (ε₂ : (Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor h).obj Z₂.obj ≅ Y₂.obj) {f : Z₁ ⟶ Z₂} {g : Y₁ ⟶ Y₂}
  (hfg : ε₁.hom ≫ g.hom = (Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor h).map f.hom ≫ ε₂.hom)
  {x' : Stacks.AlgebraicGeometry.Space.GeometricPoint B W hW Z₁.obj} {x : Stacks.AlgebraicGeometry.Space.GeometricPoint B T hT Y₁.obj}
  (ι : (Stacks.AlgebraicGeometry.Space.smallerBaseChartsFunctor h ε₁).obj (Stacks.AlgebraicGeometry.Space.geometricPointChart x') ≅ Stacks.AlgebraicGeometry.Space.geometricPointChart x)

include hfg ι in
/-- **Stalkwise relative Tor amplitude over the smaller base**: at matched geometric points, the
Tor amplitude of the geometric stalk of `E` read over the target of `g` is that of the
corresponding object read over the target of `f`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.stalkTorAmplitude_smallerBase_iff (E : DerivedCategory
    (Stacks.AlgebraicGeometry.Space.Modules.{u₁, u₁} B T hT Y₁.obj Y₁.property))
    (a b : ℤ) :
    Stacks.AlgebraicGeometry.Space.GeometricStalkTorAmplitude B T hT g E x a b ↔
      Stacks.AlgebraicGeometry.Space.GeometricStalkTorAmplitude B W hW f ((Stacks.AlgebraicGeometry.Space.smallerBaseDerivedEquivalence B h ε₁).functor.obj E)
        x' a b := by
  rw [Stacks.AlgebraicGeometry.Space.stalkTorAmplitude_iff_stalkStructureMap, Stacks.AlgebraicGeometry.Space.stalkTorAmplitude_iff_stalkStructureMap]
  refine (Stacks.AlgebraicGeometry.Space.hasTorAmplitudeCanonical_restrictScalars_iff_of_ringEquiv
    (Stacks.AlgebraicGeometry.Space.smallerBaseStalkRingIso h ε₂
      (Stacks.AlgebraicGeometry.Space.smallerBasePointChartIsoMap h ε₁ ε₂ hfg ι)).commRingCatIsoToRingEquiv
    (Stacks.AlgebraicGeometry.Space.stalkStructureMap B T hT g x).hom
    ((Stacks.AlgebraicGeometry.Space.smallerBaseStalkRingHom h ε₁ ι).hom.comp (Stacks.AlgebraicGeometry.Space.stalkStructureMap B W hW f x').hom) ?_ _ a b).trans
    (Stacks.AlgebraicGeometry.Space.hasTorAmplitudeCanonical_iff_of_iso
      (Stacks.AlgebraicGeometry.Space.restrictScalarsMapDerivedCompIso (Stacks.AlgebraicGeometry.Space.stalkStructureMap B W hW f x').hom
        (Stacks.AlgebraicGeometry.Space.smallerBaseStalkRingHom h ε₁ ι).hom _ rfl _ ≪≫
        (ModuleCat.restrictScalars.{u₁}
          (Stacks.AlgebraicGeometry.Space.stalkStructureMap B W hW f x').hom).mapDerivedCategory.mapIso
          (Stacks.AlgebraicGeometry.Space.smallerBaseDerivedStalkIso h ε₁ ι E).symm) a b)
  rw [Stacks.AlgebraicGeometry.Space.stalkStructureMap_smallerBase h ε₁ ε₂ hfg ι]
  ext z
  exact ConcreteCategory.congr_hom (Stacks.AlgebraicGeometry.Space.smallerBaseStalkRingIso h ε₁ ι).inv_hom_id _

include hfg in
/-- **The local stalk bound over the smaller base.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.hasLocalStalkTorBound_smallerBase_iff
    (E : DerivedCategory (Stacks.AlgebraicGeometry.Space.Modules.{u₁, u₁} B T hT Y₁.obj Y₁.property)) :
    Stacks.AlgebraicGeometry.Space.HasLocalStalkTorBound B T hT g E ↔
      Stacks.AlgebraicGeometry.Space.HasLocalStalkTorBound B W hW f ((Stacks.AlgebraicGeometry.Space.smallerBaseDerivedEquivalence B h ε₁).functor.obj E) := by
  let e := Stacks.AlgebraicGeometry.Space.smallerBaseSmallEtaleEquivalenceOfIso B h ε₁
  have hF : e.functor.IsCocontinuous (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B W hW Z₁.obj Z₁.property).J
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B T hT Y₁.obj Y₁.property).J :=
    (e.toAdjunction.isCocontinuous_iff_coverPreserving _ _).2
      (CoverPreserving.of_isContinuous _ _ _)
  have hG : e.inverse.IsCocontinuous (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B T hT Y₁.obj Y₁.property).J
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B W hW Z₁.obj Z₁.property).J :=
    (e.symm.toAdjunction.isCocontinuous_iff_coverPreserving _ _).2
      (CoverPreserving.of_isContinuous (F := e.functor) _ _)
  constructor
  · intro hY U'
    obtain ⟨R, hR, hb⟩ := hY (e.functor.obj U')
    refine ⟨R.functorPullback e.functor, e.functor.cover_lift _ _ hR, fun V' k' hk' => ?_⟩
    obtain ⟨a, b, hab⟩ := hb (e.functor.map k') hk'
    refine ⟨a, b, fun x' ξ' => ?_⟩
    let ι := Stacks.AlgebraicGeometry.Space.smallerBasePointChartIso h ε₁ x'
    exact (Stacks.AlgebraicGeometry.Space.stalkTorAmplitude_smallerBase_iff h ε₁ ε₂ hfg ι E a b).1
      (hab _ ((Stacks.AlgebraicGeometry.Space.smallerBaseFiberIso h ε₁ ι).hom.app V' ξ'))
  · intro hZ U
    obtain ⟨R', hR', hb⟩ := hZ (e.inverse.obj U)
    refine ⟨R'.functorPullback e.inverse, e.inverse.cover_lift _ _ hR', fun V k hk => ?_⟩
    obtain ⟨a, b, hab⟩ := hb (e.inverse.map k) hk
    refine ⟨a, b, fun x ξ => ?_⟩
    let ι := Stacks.AlgebraicGeometry.Space.smallerBasePointChartIsoOfDerelocalize h ε₁ x
    exact (Stacks.AlgebraicGeometry.Space.stalkTorAmplitude_smallerBase_iff h ε₁ ε₂ hfg ι E a b).2
      (hab _ ((Stacks.AlgebraicGeometry.Space.smallerBaseFiberIso h ε₁ ι).inv.app (e.inverse.obj V)
        ((Stacks.AlgebraicGeometry.Space.etaleSitePoint B T hT Y₁.obj x Y₁.property).fiber.map (e.counitIso.inv.app V) ξ)))

end MatchedStalks


attribute [local instance] Stacks.AlgebraicGeometry.Space.inverseImageRingedSite_hasWeakSheafify_over
  Stacks.AlgebraicGeometry.Space.inverseImageRingedSite_wEqualsLocallyBijective_over
  Stacks.AlgebraicGeometry.Space.inverseImageRingedSite_hasDerivedCategory
  Stacks.hasSheafCompose_forget₂_commRingCat
  Stacks.AlgebraicGeometry.RingedSite.sliceHasSheafify
  Stacks.AlgebraicGeometry.RingedSite.sliceWEqualsLocallyBijective
  Stacks.AlgebraicGeometry.RingedSite.sliceRestrictionPreservesFiniteLimits
  Stacks.AlgebraicGeometry.RingedSite.sliceRestrictionPreservesFiniteColimits
  Stacks.AlgebraicGeometry.Space.inverseImageRingedSite_slice_hasDerivedCategory
  Stacks.AlgebraicGeometry.RingedSite.sliceHasDerivedCategory
  Stacks.SheafOfModules.DerivedTensorProduct.sliceDerived
  Stacks.AlgebraicGeometry.Space.inverseImageRingedSite_slice_sheafTensor_additive
  Stacks.AlgebraicGeometry.Space.inverseImageRingedSite_slice_sheafTensor_obj_additive
  Stacks.AlgebraicGeometry.Space.inverseImageRingedSite_slice_hasMapBifunctor
  Stacks.SheafOfModules.DerivedTensorProduct.sliceTensorAdditive
  Stacks.SheafOfModules.DerivedTensorProduct.sliceTensorObjAdditive
  Stacks.SheafOfModules.DerivedTensorProduct.sliceHasMapBifunctor
  Stacks.AlgebraicGeometry.Space.instModulesHasDerivedCategory

section ChangeOfBase

attribute [local instance 10000] HasDerivedCategory.standard

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u₁}) {W T : Scheme.{u₁}} {hW : B.Contains W} {hT : B.Contains T}
  (h : B.obj hW ⟶ B.obj hT)

/-- **Relative perfectness over the smaller base** (Stacks 0DKN read through Stacks 04SG): the
proposition `AlgebraicGeometry.Space.SmallerBaseRelativelyPerfectComparison` holds.

Pseudo-coherence is `AlgebraicGeometry.Space.isPseudoCoherent_smallerBaseDerivedEquivalence_iff`.
The Tor clause is read at the geometric stalks, locally on the small étale site
(`AlgebraicGeometry.Space.locallyHasFiniteTorDimension_derivedScalarRestriction_iff`): a geometric
point over `W` and its extension over `T` have the same fibre functor along the equivalence of
small étale sites (`AlgebraicGeometry.Space.smallerBaseFiberIso`), every geometric point over `T`
arises so (`AlgebraicGeometry.Space.smallerBasePointChartIsoOfDerelocalize`), the stalks of the
structure sheaves and of the modules correspond, and so do the fibres of the structure maps, by
the uniqueness clause of Stacks 04NG (`AlgebraicGeometry.Space.stalkStructureMap_smallerBase`). -/
theorem _root_.Stacks.AlgebraicGeometry.Space.smallerBaseRelativelyPerfectComparison : Stacks.AlgebraicGeometry.Space.SmallerBaseRelativelyPerfectComparison B h := by
  intro Z₁ Z₂ Y₁ Y₂ ε₁ ε₂ f g hfg hgfl hglfp hffl hflfp K
  refine and_congr (Stacks.AlgebraicGeometry.Space.isPseudoCoherent_smallerBaseDerivedEquivalence_iff B h ε₁ K).symm ?_
  exact (Stacks.AlgebraicGeometry.Space.locallyHasFiniteTorDimension_derivedScalarRestriction_iff B T hT g _ K).trans
    ((Stacks.AlgebraicGeometry.Space.hasLocalStalkTorBound_smallerBase_iff h ε₁ ε₂ hfg K).trans
      (Stacks.AlgebraicGeometry.Space.locallyHasFiniteTorDimension_derivedScalarRestriction_iff B W hW f _ _).symm)

end ChangeOfBase

end AlgebraicGeometry.Space
