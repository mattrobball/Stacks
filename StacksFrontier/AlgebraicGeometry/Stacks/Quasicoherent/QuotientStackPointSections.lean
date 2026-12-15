module

public import StacksFrontier.AlgebraicGeometry.Spaces.ChartDiagramBaseChangeComparison
public import StacksFrontier.AlgebraicGeometry.Spaces.EtaleSourceModuleFMapCompDischarge
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuasicoherentTransition
public import StacksFrontier.AlgebraicGeometry.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
public import StacksFrontier.AlgebraicGeometry.Spaces.FlatModulePointChartIndependence
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.PointTransitionComp
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.PullbackTransportChartSection
public import StacksFrontier.AlgebraicGeometry.Spaces.ModulePullbackCompChartSection
public import StacksFrontier.AlgebraicGeometry.Spaces.SectionsOfPullback
public import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.QuotientStackChartExtension
public import StacksFrontier.AlgebraicGeometry.Stacks.Sheaves.QuasiCoherentDerivedCategory
public import StacksFrontier.AlgebraicGeometry.Stacks.Sheaves.QuasiCoherentModulesAndAffines

/-!
# The module of sections along points on the pointwise quotient

Let `(𝒢, α)` be a quasi-coherent module on a groupoid `(U, R, s, t, c)` in algebraic spaces
(Stacks 0441) and let `[U/_pR]` be its pointwise groupoid fibration: an object is a scheme `T` of
the site with a point `a ∈ U(T)`, and an arrow `(T', a') ⟶ (T, a)` is a morphism `h : T' ⟶ T`
with a point `r ∈ R(T')` from `a'` to `h^*a`. The proof of Stacks 06WT defines
`ℱ(T, a) = Γ(T, a^*𝒢)`, with restriction along `(h, r)` the pullback along `h` followed by `α`
read along `r`. This file constructs that presheaf of modules on the affine objects of `[U/_pR]`,
as a module on the chaotic affine ringed site of Stacks 0H0E.

## Main definitions

* `AlgebraicGeometry.Stack.pointSectionRestrict`: the restriction `Γ(T, a^*𝒢) ⟶ Γ(T', a'^*𝒢)`.
* `AlgebraicGeometry.Stack.pointPresheaf`: the presheaf of `𝒪`-modules `(T, a) ↦ Γ(T, a^*𝒢)` on
  the affine points.
* `AlgebraicGeometry.Stack.pointModuleSheaf`: the same as a module on the chaotic affine site.

## Main results

* `AlgebraicGeometry.Stack.pointSectionRestrict_comp`: the restriction maps compose, by the cocycle
  condition of Stacks 0441 (`AlgebraicGeometry.Space.pointTransition_comp`).
* `AlgebraicGeometry.Stack.pointSectionRestrict_id`: the restriction along an identity is the
  identity at an affine point.

## Implementation notes

The sections at `(T, a)` are the sections of `a^*𝒢` over the identity chart of `T`, where `a` is
read as a morphism of algebraic spaces from the represented space of `T`. All equations between
morphisms of modules are proved for abstract morphisms and instantiated, and every argument of
those instantiations is given explicitly.

## References

* [Stacks Project, Tag 06WT](https://stacks.math.columbia.edu/tag/06WT)
* [Stacks Project, Tag 0H0E](https://stacks.math.columbia.edu/tag/0H0E)
-/

attribute [local instance] Stacks.AlgebraicGeometry.Space.isIso_pullbackTransport

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

/-- Over a bijective algebra map `R → R'`, `m ↦ 1 ⊗ m` is injective on `R' ⊗_R M`. -/
theorem Stacks.injective_one_tmul_of_bijective {R R' M : Type*} [CommRing R] [CommRing R']
    [Algebra R R'] [AddCommGroup M] [Module R M] (hφ : Function.Bijective (algebraMap R R')) :
    Function.Injective (fun m : M => (1 : R') ⊗ₜ[R] m) := by
  let e := RingEquiv.ofBijective (algebraMap R R') hφ
  have he : ∀ r : R, e.symm (algebraMap R R' r) = r := fun r => e.symm_apply_apply r
  let g : TensorProduct R R' M →ₗ[R] M := TensorProduct.lift
    { toFun := fun c => { toFun := fun m => e.symm c • m
                          map_add' := fun m m' => smul_add _ m m'
                          map_smul' := fun r m => by
                            simp only [RingHom.id_apply, smul_smul, mul_comm] }
      map_add' := fun c c' => by ext m; simp [add_smul]
      map_smul' := fun r c => by
        ext m
        change e.symm (r • c) • m = r • (e.symm c • m)
        rw [Algebra.smul_def, map_mul, he, smul_smul] }
  intro m m' h
  have hg := congrArg g h
  simpa [g] using hg

/-- A presheaf of modules from modules and semilinear restriction maps which are functorial on
elements. -/
def Stacks.PresheafOfModules.mkOfSemilinear {D : Type*} [Category D] {R : Dᵒᵖ ⥤ RingCat.{u}}
    (obj : ∀ X, ModuleCat.{u} (R.obj X))
    (map : ∀ {X Y : Dᵒᵖ} (f : X ⟶ Y), obj X →ₛₗ[(R.map f).hom] obj Y)
    (map_id : ∀ X (x : obj X), map (𝟙 X) x = x)
    (map_comp : ∀ {X Y Z : Dᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) (x : obj X),
      map (f ≫ g) x = map g (map f x)) : PresheafOfModules.{u} R :=
  PresheafOfModules.mk (obj := obj)
    (map := fun f => ModuleCat.semilinearMapAddEquiv (R.map f).hom _ _ (map f))
    (map_id := fun X => by
      ext x
      exact map_id X x)
    (map_comp := fun f g => by
      ext x
      exact map_comp f g x)

/-- The restriction maps of `Stacks.PresheafOfModules.mkOfSemilinear` are the given semilinear
maps. -/
theorem Stacks.PresheafOfModules.mkOfSemilinear_map_apply {D : Type*} [Category D]
    {R : Dᵒᵖ ⥤ RingCat.{u}} (obj : ∀ X, ModuleCat.{u} (R.obj X))
    (map : ∀ {X Y : Dᵒᵖ} (f : X ⟶ Y), obj X →ₛₗ[(R.map f).hom] obj Y)
    (map_id : ∀ X (x : obj X), map (𝟙 X) x = x)
    (map_comp : ∀ {X Y Z : Dᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) (x : obj X),
      map (f ≫ g) x = map g (map f x)) {X Y : Dᵒᵖ} (f : X ⟶ Y) (x : obj X) :
    (Stacks.PresheafOfModules.mkOfSemilinear obj map map_id map_comp).map f x = map f x :=
  rfl

namespace AlgebraicGeometry.Space

variable {C : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}

/-- **Chart sections are injective over affine charts along a bijective change of rings.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.injective_modulePullbackChartSection {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces C S hS} (f : X ⟶ Y)
    (N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} C S hS Y.obj Y.property) (hN : (Stacks.SheafOfModules.IsQuasicoherentOnSite N))
    (d : Stacks.AlgebraicGeometry.Space.ChartDiagram C S hS X.obj Y.obj f.hom)
    (haU : IsAffine ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver C S hS X.obj ⋙ Stacks.AlgebraicGeometry.BigFppfOver.toScheme C S hS).obj d.U))
    (haV : IsAffine ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver C S hS Y.obj ⋙ Stacks.AlgebraicGeometry.BigFppfOver.toScheme C S hS).obj d.V))
    (hφ : Function.Bijective (Stacks.AlgebraicGeometry.Space.chartDiagramRestrict C S hS f d)) :
    Function.Injective (Stacks.AlgebraicGeometry.Space.modulePullbackChartSection C S hS f N d) := by
  let := Stacks.AlgebraicGeometry.Space.chartDiagramAlgebra C S hS f d
  have hb := Stacks.AlgebraicGeometry.Space.bijective_modulePullbackChartBaseChange_of_isQuasicoherentOnSite C S hS f N hN d
    haU haV
  have h1 := Stacks.injective_one_tmul_of_bijective (M := N.val.obj (op d.V)) hφ
  have key : ∀ m, Stacks.AlgebraicGeometry.Space.modulePullbackChartBaseChange C S hS f N d (TensorProduct.tmul _ 1 m) =
      Stacks.AlgebraicGeometry.Space.modulePullbackChartSection C S hS f N d m := fun m =>
    (Stacks.AlgebraicGeometry.Space.modulePullbackChartBaseChange_tmul C S hS f N d 1 m).trans (one_smul _ _)
  intro m m' h
  exact h1 (hb.1 ((key m).trans (h.trans (key m').symm)))

/-- An isomorphism of modules is injective on sections. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.injective_val_app_of_isIso {Z : Stacks.AlgebraicGeometry.AlgebraicSpaces C S hS}
    {M₁ M₂ : Stacks.AlgebraicGeometry.Space.Modules.{u, u} C S hS Z.obj Z.property} (φ : M₁ ⟶ M₂) (hφ : IsIso φ)
    (W : (Stacks.AlgebraicGeometry.Space.SmallEtale C S hS Z.obj)ᵒᵖ) : Function.Injective (φ.val.app W) := by
  intro x y h
  have hx : ∀ z : M₁.val.obj W, (inv φ).val.app W (φ.val.app W z) = z := fun z =>
    (Stacks.AlgebraicGeometry.Space.comp_val_app_apply C S hS φ (inv φ) W z).symm.trans
      (congrArg (fun m : M₁ ⟶ M₁ => m.val.app W z) (IsIso.hom_inv_id φ))
  exact ((hx x).symm.trans (congrArg ((inv φ).val.app W) h)).trans (hx y)

/-- A composite `comp₃ x y z` of three isomorphisms is an isomorphism. -/
theorem _root_.Stacks.CategoryTheory.isIso_comp₃ {D : Type*} [Category D] {X₁ X₂ X₃ X₄ : D}
    (x : X₁ ⟶ X₂) (y : X₂ ⟶ X₃) (z : X₃ ⟶ X₄) [IsIso x] [IsIso y] [IsIso z] :
    IsIso (Stacks.CategoryTheory.comp₃ x y z) := by
  unfold Stacks.CategoryTheory.comp₃
  infer_instance

/-- The reindexing `transitionReindex F α f` of an isomorphism `α` along `f` is an
isomorphism. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_transitionReindex {U V W : Stacks.AlgebraicGeometry.AlgebraicSpaces C S hS}
    (F : Stacks.AlgebraicGeometry.Space.Modules.{u, u} C S hS U.obj U.property)
    {a b : V ⟶ U} (α : (Stacks.AlgebraicGeometry.Space.modulePullback C S hS a).obj F ⟶ (Stacks.AlgebraicGeometry.Space.modulePullback C S hS b).obj F)
    [IsIso α] (f : W ⟶ V) : IsIso (Stacks.AlgebraicGeometry.Space.transitionReindex C S hS F α f) := by
  unfold Stacks.AlgebraicGeometry.Space.transitionReindex
  infer_instance

/-- The twist `transitionTwist F α r hx hy` of an isomorphism `α` along `r` is an isomorphism. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_transitionTwist {U V W : Stacks.AlgebraicGeometry.AlgebraicSpaces C S hS} (F : Stacks.AlgebraicGeometry.Space.Modules.{u, u} C S hS U.obj
    U.property)
    {a b : V ⟶ U} (α : (Stacks.AlgebraicGeometry.Space.modulePullback C S hS a).obj F ⟶ (Stacks.AlgebraicGeometry.Space.modulePullback C S hS b).obj F)
    [IsIso α] {x y : W ⟶ U} (r : W ⟶ V) (hx : r ≫ b = x) (hy : r ≫ a = y) :
    IsIso (Stacks.AlgebraicGeometry.Space.transitionTwist F α r hx hy) := by
  have := Stacks.AlgebraicGeometry.Space.isIso_transitionReindex F α r
  exact Stacks.CategoryTheory.isIso_comp₃ (Stacks.AlgebraicGeometry.Space.pullbackTransport F hy.symm) (Stacks.AlgebraicGeometry.Space.transitionReindex C S hS F α r)
    (Stacks.AlgebraicGeometry.Space.pullbackTransport F hx)

/-- The transition `pointTransition M f a r hs ht : f^*(a^*𝒢) ⟶ a'^*𝒢` of a quasi-coherent module
on a groupoid is an isomorphism. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_pointTransition {A : Stacks.AlgebraicGeometry.AlgebraicSpaces C S hS} {G : Stacks.AlgebraicGeometry.GroupoidInAlgebraicSpaces C S hS A}
    (M : Stacks.AlgebraicGeometry.Space.QuasicoherentModule C S hS G) {X X' : Stacks.AlgebraicGeometry.AlgebraicSpaces C S hS} (f : X' ⟶ X)
    (a : X ⟶ G.objects) {a' : X' ⟶ G.objects} (r : X' ⟶ G.arrows) (hs : r ≫ G.source = a')
    (ht : r ≫ G.target = f ≫ a) : IsIso (Stacks.AlgebraicGeometry.Space.pointTransition M f a r hs ht) := by
  have := Stacks.AlgebraicGeometry.Space.QuasicoherentModule.isIso_alpha M
  have := Stacks.AlgebraicGeometry.Space.isIso_transitionTwist M.F.obj M.alpha r hs ht
  exact Stacks.CategoryTheory.isIso_comp₃ ((Stacks.AlgebraicGeometry.Space.modulePullbackCompIso C S hS f a).app M.F.obj).hom
    (Stacks.AlgebraicGeometry.Space.transitionTwist M.F.obj M.alpha r hs ht) (𝟙 _)

end AlgebraicGeometry.Space

namespace AlgebraicGeometry.Stack

variable {C : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
  {B : Stacks.AlgebraicGeometry.AlgebraicSpaces C S hS} (G : Stacks.AlgebraicGeometry.GroupoidInAlgebraicSpaces C S hS B)

/-- The morphism `T ⟶ U` of algebraic spaces classifying the point `a ∈ U(T)` of an object
`(T, a)` of the pointwise fibration. -/
def _root_.Stacks.AlgebraicGeometry.Stack.pointMap (X : Stacks.AlgebraicGeometry.Stack.PointwiseFibration G) :
    Stacks.AlgebraicGeometry.Space.yonedaSpace C S hS X.base ⟶ G.objects :=
  ObjectProperty.homMk (yonedaEquiv.symm X.fiber)

/-- The morphism `T' ⟶ R` of algebraic spaces classifying the point `r ∈ R(T')` of an arrow
`(h, r) : (T', a') ⟶ (T, a)` of the pointwise fibration. -/
def _root_.Stacks.AlgebraicGeometry.Stack.arrowMap {X Y : Stacks.AlgebraicGeometry.Stack.PointwiseFibration G} (m : X ⟶ Y) :
    Stacks.AlgebraicGeometry.Space.yonedaSpace C S hS X.base ⟶ G.arrows :=
  ObjectProperty.homMk (yonedaEquiv.symm (Stacks.AlgebraicGeometry.Stack.pointwiseArrow G m))

/-- The morphism of represented algebraic spaces induced by a morphism `h : T' ⟶ T` of the site. -/
def _root_.Stacks.AlgebraicGeometry.Stack.baseMap {T T' : Stacks.AlgebraicGeometry.BigFppfOver C S hS} (h : T' ⟶ T) :
    Stacks.AlgebraicGeometry.Space.yonedaSpace C S hS T' ⟶ Stacks.AlgebraicGeometry.Space.yonedaSpace C S hS T :=
  ObjectProperty.homMk (yoneda.map h)

/-- The source of the arrow `r` of `(h, r) : (T', a') ⟶ (T, a)` is `a'`. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.arrowMap_source {X Y : Stacks.AlgebraicGeometry.Stack.PointwiseFibration G} (m : X ⟶ Y) :
    Stacks.AlgebraicGeometry.Stack.arrowMap G m ≫ G.source = Stacks.AlgebraicGeometry.Stack.pointMap G X := by
  refine ObjectProperty.hom_ext _ (yonedaEquiv.injective ?_)
  change yonedaEquiv (yonedaEquiv.symm (Stacks.AlgebraicGeometry.Stack.pointwiseArrow G m) ≫ G.source.hom) =
    yonedaEquiv (yonedaEquiv.symm X.fiber)
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact (G.toGroupoidInFunctors.evaluationArrowEquiv (op X.base) _ _ m.fiber).property.1.trans
    (Equiv.apply_symm_apply yonedaEquiv _).symm

/-- The target of the arrow `r` of `(h, r) : (T', a') ⟶ (T, a)` is `h^*a`. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.arrowMap_target {X Y : Stacks.AlgebraicGeometry.Stack.PointwiseFibration G} (m : X ⟶ Y) :
    Stacks.AlgebraicGeometry.Stack.arrowMap G m ≫ G.target = Stacks.AlgebraicGeometry.Stack.baseMap m.base ≫ Stacks.AlgebraicGeometry.Stack.pointMap G Y := by
  refine ObjectProperty.hom_ext _ (yonedaEquiv.injective ?_)
  change yonedaEquiv (yonedaEquiv.symm (Stacks.AlgebraicGeometry.Stack.pointwiseArrow G m) ≫ G.target.hom) =
    yonedaEquiv (yoneda.map m.base ≫ yonedaEquiv.symm Y.fiber)
  rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_yoneda_map]
  exact (G.toGroupoidInFunctors.evaluationArrowEquiv (op X.base) _ _ m.fiber).property.2

/-- `baseMap` preserves composition. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.baseMap_comp {T T' T'' : Stacks.AlgebraicGeometry.BigFppfOver C S hS} (h₁ : T'' ⟶ T') (h₂ : T' ⟶ T) :
    Stacks.AlgebraicGeometry.Stack.baseMap h₁ ≫ Stacks.AlgebraicGeometry.Stack.baseMap h₂ = Stacks.AlgebraicGeometry.Stack.baseMap (h₁ ≫ h₂) :=
  ObjectProperty.hom_ext _ (yoneda.map_comp h₁ h₂).symm

/-- The pair of arrows `(h₁^*r₂, r₁)` of a composite `m₁ ≫ m₂` of the pointwise fibration, as a
point of the space of composable pairs. -/
def _root_.Stacks.AlgebraicGeometry.Stack.pointwisePair {X Y Z : Stacks.AlgebraicGeometry.Stack.PointwiseFibration G} (m₁ : X ⟶ Y) (m₂ : Y ⟶ Z) :
    (Stacks.Deformation.composableArrows G.objects.obj G.arrows.obj G.source.hom G.target.hom).obj
      (op X.base) :=
  ⟨(G.arrows.obj.map m₁.base.op (Stacks.AlgebraicGeometry.Stack.pointwiseArrow G m₂), Stacks.AlgebraicGeometry.Stack.pointwiseArrow G m₁), by
    refine (NatTrans.naturality_apply G.source.hom m₁.base.op (Stacks.AlgebraicGeometry.Stack.pointwiseArrow G m₂)).trans ?_
    refine (congrArg (G.objects.obj.map m₁.base.op)
      (G.toGroupoidInFunctors.evaluationArrowEquiv (op Y.base) _ _ m₂.fiber).property.1).trans ?_
    exact (G.toGroupoidInFunctors.evaluationArrowEquiv (op X.base) _ _ m₁.fiber).property.2.symm⟩

/-- The arrow of a composite `m₁ ≫ m₂` is the groupoid composition of the pair
`pointwisePair G m₁ m₂`. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.pointwiseArrow_comp {X Y Z : Stacks.AlgebraicGeometry.Stack.PointwiseFibration G} (m₁ : X ⟶ Y) (m₂ : Y ⟶ Z) :
    Stacks.AlgebraicGeometry.Stack.pointwiseArrow G (m₁ ≫ m₂) = G.toGroupoidInFunctors.comp.app _ (Stacks.AlgebraicGeometry.Stack.pointwisePair G m₁ m₂) := by
  refine (Stacks.AlgebraicGeometry.Stack.pointwiseComp_arrow G.toGroupoidInFunctors m₁ m₂).trans ?_
  refine (Stacks.Deformation.GroupoidInFunctors.evaluationArrowEquiv_comp _ _ _ _).trans ?_
  exact congrArg (G.toGroupoidInFunctors.comp.app _) (Subtype.ext (Prod.ext
    (Stacks.Deformation.evaluationMap_map_arrow G.toGroupoidInFunctors m₁.base.op m₂.fiber) rfl))

omit G in
/-- Composing the morphism from a representable classifying `x` with `φ` classifies `φ x`. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.yonedaEquiv_symm_comp' {T : Stacks.AlgebraicGeometry.BigFppfOver C S hS} {F F' : (Stacks.AlgebraicGeometry.BigFppfOver C S hS)ᵒᵖ ⥤ Type u}
    (x : F.obj (op T)) (φ : F ⟶ F') :
    yonedaEquiv.symm x ≫ φ = yonedaEquiv.symm (φ.app _ x) :=
  yonedaEquiv.injective (by rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply])

omit G in
/-- Precomposing the morphism classifying `x` with `yoneda.map h` classifies the restriction of
`x` along `h`. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.yoneda_map_comp_yonedaEquiv_symm {T T' : Stacks.AlgebraicGeometry.BigFppfOver C S hS}
    {F : (Stacks.AlgebraicGeometry.BigFppfOver C S hS)ᵒᵖ ⥤ Type u} (h : T' ⟶ T) (x : F.obj (op T)) :
    yoneda.map h ≫ yonedaEquiv.symm x = yonedaEquiv.symm (F.map h.op x) :=
  yonedaEquiv.injective (by
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_yoneda_map]; rfl)

/-- Pullbacks of presheaves on the big fppf site (instance search times out without this
shortcut). -/
local instance _root_.Stacks.AlgebraicGeometry.Stack.hasPullbacks_presheaf_QuotientStackPointSections :
    HasPullbacks ((Stacks.AlgebraicGeometry.BigFppfOver C S hS)ᵒᵖ ⥤ Type u) := inferInstance

/-- Pullbacks of presheaves on the big fppf site, found directly from `HasLimitsOfShape`. -/
local instance (priority := high) _root_.Stacks.AlgebraicGeometry.Stack.hasPullback_presheaf_QuotientStackPointSections
    {X Y Z : (Stacks.AlgebraicGeometry.BigFppfOver C S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

/-- The map into the space of composable pairs classifying `(h₁^*r₂, r₁)`. -/
def _root_.Stacks.AlgebraicGeometry.Stack.pairMap {X Y Z : Stacks.AlgebraicGeometry.Stack.PointwiseFibration G} (m₁ : X ⟶ Y) (m₂ : Y ⟶ Z) :
    Stacks.AlgebraicGeometry.Space.yonedaSpace C S hS X.base ⟶ Stacks.AlgebraicGeometry.AlgebraicSpaces.fiberProduct C S hS G.source G.target :=
  ObjectProperty.homMk (yonedaEquiv.symm
    ((Stacks.AlgebraicGeometry.composableToPullback G.source.hom G.target.hom).app _ (Stacks.AlgebraicGeometry.Stack.pointwisePair G m₁ m₂)))

/-- The first arrow of the pair classified by `pairMap G m₁ m₂` is `h₁^*r₂`. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.pairMap_firstArrow {X Y Z : Stacks.AlgebraicGeometry.Stack.PointwiseFibration G} (m₁ : X ⟶ Y) (m₂ : Y ⟶ Z) :
    Stacks.AlgebraicGeometry.Stack.pairMap G m₁ m₂ ≫ Stacks.AlgebraicGeometry.GroupoidInAlgebraicSpaces.firstArrow G = Stacks.AlgebraicGeometry.Stack.baseMap m₁.base ≫ Stacks.AlgebraicGeometry.Stack.arrowMap G m₂ := by
  refine ObjectProperty.hom_ext _ ?_
  change yonedaEquiv.symm _ ≫ pullback.fst G.source.hom G.target.hom =
    yoneda.map m₁.base ≫ yonedaEquiv.symm (Stacks.AlgebraicGeometry.Stack.pointwiseArrow G m₂)
  rw [Stacks.AlgebraicGeometry.Stack.yonedaEquiv_symm_comp', Stacks.AlgebraicGeometry.Stack.yoneda_map_comp_yonedaEquiv_symm,
    Stacks.AlgebraicGeometry.pullbackFst_app_composableToPullback]
  rfl

/-- The second arrow of the pair classified by `pairMap G m₁ m₂` is `r₁`. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.pairMap_secondArrow {X Y Z : Stacks.AlgebraicGeometry.Stack.PointwiseFibration G} (m₁ : X ⟶ Y) (m₂ : Y ⟶ Z) :
    Stacks.AlgebraicGeometry.Stack.pairMap G m₁ m₂ ≫ Stacks.AlgebraicGeometry.GroupoidInAlgebraicSpaces.secondArrow G = Stacks.AlgebraicGeometry.Stack.arrowMap G m₁ := by
  refine ObjectProperty.hom_ext _ ?_
  change yonedaEquiv.symm _ ≫ pullback.snd G.source.hom G.target.hom =
    yonedaEquiv.symm (Stacks.AlgebraicGeometry.Stack.pointwiseArrow G m₁)
  rw [Stacks.AlgebraicGeometry.Stack.yonedaEquiv_symm_comp', Stacks.AlgebraicGeometry.pullbackSnd_app_composableToPullback]
  rfl

/-- The groupoid composition of the pair classified by `pairMap G m₁ m₂` is the arrow of
`m₁ ≫ m₂`. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.pairMap_comp {X Y Z : Stacks.AlgebraicGeometry.Stack.PointwiseFibration G} (m₁ : X ⟶ Y) (m₂ : Y ⟶ Z) :
    Stacks.AlgebraicGeometry.Stack.pairMap G m₁ m₂ ≫ G.comp = Stacks.AlgebraicGeometry.Stack.arrowMap G (m₁ ≫ m₂) := by
  refine ObjectProperty.hom_ext _ ?_
  change yonedaEquiv.symm _ ≫ G.comp.hom = yonedaEquiv.symm (Stacks.AlgebraicGeometry.Stack.pointwiseArrow G (m₁ ≫ m₂))
  exact (Stacks.AlgebraicGeometry.Stack.yonedaEquiv_symm_comp' _ _).trans
    (congrArg yonedaEquiv.symm (Stacks.AlgebraicGeometry.Stack.pointwiseArrow_comp G m₁ m₂).symm)

variable (M : Stacks.AlgebraicGeometry.Space.QuasicoherentModule C S hS G)

/-- A morphism `φ : f^*𝒩 ⟶ 𝒫` read on sections over a chart diagram `d` over `f`: a section
of `𝒩` over the chart of the target goes to its chart section, then through `φ`. -/
def _root_.Stacks.AlgebraicGeometry.Stack.chartRestrict {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces C S hS} (f : X ⟶ Y)
    (N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} C S hS Y.obj Y.property) (P : Stacks.AlgebraicGeometry.Space.Modules.{u, u} C S hS X.obj
        X.property)
    (φ : (Stacks.AlgebraicGeometry.Space.modulePullback C S hS f).obj N ⟶
        P) (d : Stacks.AlgebraicGeometry.Space.ChartDiagram C S hS X.obj Y.obj f.hom)
    (s : N.val.obj (op d.V)) : P.val.obj (op d.U) :=
  φ.val.app (op d.U) (Stacks.AlgebraicGeometry.Space.modulePullbackChartSection C S hS f N d s)

/-- `chartRestrict` is additive. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.chartRestrict_add {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces C S hS} (f : X ⟶ Y)
    (N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} C S hS Y.obj Y.property) (P : Stacks.AlgebraicGeometry.Space.Modules.{u, u} C S hS X.obj
        X.property)
    (φ : (Stacks.AlgebraicGeometry.Space.modulePullback C S hS f).obj N ⟶
        P) (d : Stacks.AlgebraicGeometry.Space.ChartDiagram C S hS X.obj Y.obj f.hom)
    (s t : N.val.obj (op d.V)) :
    Stacks.AlgebraicGeometry.Stack.chartRestrict f N P φ d (s + t) = Stacks.AlgebraicGeometry.Stack.chartRestrict f N P φ d s + Stacks.AlgebraicGeometry.Stack.chartRestrict f N P φ d t := by
  rw [Stacks.AlgebraicGeometry.Stack.chartRestrict, Stacks.AlgebraicGeometry.Stack.chartRestrict, Stacks.AlgebraicGeometry.Stack.chartRestrict, Stacks.AlgebraicGeometry.Space.modulePullbackChartSection_add]
  exact map_add _ _ _

/-- `chartRestrict` is semilinear along the restriction map of the chart diagram. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.chartRestrict_smul {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces C S hS} (f : X ⟶ Y)
    (N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} C S hS Y.obj Y.property) (P : Stacks.AlgebraicGeometry.Space.Modules.{u, u} C S hS X.obj
        X.property)
    (φ : (Stacks.AlgebraicGeometry.Space.modulePullback C S hS f).obj N ⟶
        P) (d : Stacks.AlgebraicGeometry.Space.ChartDiagram C S hS X.obj Y.obj f.hom)
    (c : Stacks.AlgebraicGeometry.Space.chartRing C S hS Y.obj Y.property d.V) (s : N.val.obj (op d.V)) :
    Stacks.AlgebraicGeometry.Stack.chartRestrict f N P φ d (c • s) =
      Stacks.AlgebraicGeometry.Space.chartDiagramRestrict C S hS f d c • Stacks.AlgebraicGeometry.Stack.chartRestrict f N P φ d s := by
  rw [Stacks.AlgebraicGeometry.Stack.chartRestrict, Stacks.AlgebraicGeometry.Stack.chartRestrict, Stacks.AlgebraicGeometry.Space.modulePullbackChartSection_smul]
  exact map_smul _ _ _

/-- **Restrictions along chart diagrams compose**, for any morphisms `φ₂ : f₂^*𝒩 ⟶ 𝒫'` and
`φ₁ : f₁^*𝒫' ⟶ 𝒫''` whose composite through the comparison of Stacks 03LU is `φ`. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.chartRestrict_comp {X X' X'' : Stacks.AlgebraicGeometry.AlgebraicSpaces C S hS} (f₁ : X'' ⟶ X') (f₂ : X' ⟶ X)
    (N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} C S hS X.obj X.property) (P' : Stacks.AlgebraicGeometry.Space.Modules.{u, u} C S hS X'.obj
        X'.property)
    (P'' : Stacks.AlgebraicGeometry.Space.Modules.{u, u} C S hS X''.obj X''.property)
    (φ₂ : (Stacks.AlgebraicGeometry.Space.modulePullback C S hS f₂).obj N ⟶ P')
    (φ₁ : (Stacks.AlgebraicGeometry.Space.modulePullback C S hS f₁).obj P' ⟶ P'')
    (φ : (Stacks.AlgebraicGeometry.Space.modulePullback C S hS (f₁ ≫ f₂)).obj N ⟶ P'')
    (h : (Stacks.AlgebraicGeometry.Space.modulePullbackCompIso C S hS f₁ f₂).inv.app N ≫
      (Stacks.AlgebraicGeometry.Space.modulePullback C S hS f₁).map φ₂ ≫ φ₁ = φ)
    {U : Stacks.AlgebraicGeometry.Space.SmallEtale C S hS X''.obj} {V : Stacks.AlgebraicGeometry.Space.SmallEtale C S hS X'.obj}
    {W : Stacks.AlgebraicGeometry.Space.SmallEtale C S hS X.obj}
    (a : (Stacks.AlgebraicGeometry.Space.SmallEtale.toOver C S hS X''.obj).obj U ⟶
        (Stacks.AlgebraicGeometry.Space.SmallEtale.toOver C S hS X'.obj).obj V)
    (b : (Stacks.AlgebraicGeometry.Space.SmallEtale.toOver C S hS X'.obj).obj V ⟶
        (Stacks.AlgebraicGeometry.Space.SmallEtale.toOver C S hS X.obj).obj W)
    (ha : U.obj.hom ≫ f₁.hom = yoneda.map a ≫ V.obj.hom)
    (hb : V.obj.hom ≫ f₂.hom = yoneda.map b ≫ W.obj.hom) (s : N.val.obj (op W)) :
    Stacks.AlgebraicGeometry.Stack.chartRestrict f₁ P' P'' φ₁ ⟨U, V, a, ha⟩ (Stacks.AlgebraicGeometry.Stack.chartRestrict f₂ N P' φ₂ ⟨V, W, b, hb⟩ s) =
      Stacks.AlgebraicGeometry.Stack.chartRestrict (f₁ ≫ f₂) N P'' φ (Stacks.AlgebraicGeometry.Space.ChartDiagram.comp C S hS f₁ f₂ a b ha hb) s := by
  have e₁ := Stacks.AlgebraicGeometry.Space.modulePullbackChartSection_map C S hS f₁ ((Stacks.AlgebraicGeometry.Space.modulePullback C S hS f₂).obj N)
    φ₂ ⟨U, V, a, ha⟩ (Stacks.AlgebraicGeometry.Space.modulePullbackChartSection C S hS f₂ N ⟨V, W, b, hb⟩ s)
  have e₂ := Stacks.AlgebraicGeometry.Space.modulePullbackCompIso_inv_chartSection C S hS f₁ f₂ N a b ha hb s
  unfold Stacks.AlgebraicGeometry.Stack.chartRestrict
  rw [← h]
  exact (congrArg (φ₁.val.app (op U)) e₁.symm).trans
    (congrArg (fun x => φ₁.val.app (op U) (((Stacks.AlgebraicGeometry.Space.modulePullback C S hS f₁).map φ₂).val.app
      (op U) x)) e₂.symm)

/-- **Restriction along equal morphisms.** -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.chartRestrict_transport {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces C S hS} {f f' : X ⟶ Y} (e : f = f')
    (N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} C S hS Y.obj Y.property) (P : Stacks.AlgebraicGeometry.Space.Modules.{u, u} C S hS X.obj
        X.property)
    (φ : (Stacks.AlgebraicGeometry.Space.modulePullback C S hS f).obj N ⟶ P)
    (φ' : (Stacks.AlgebraicGeometry.Space.modulePullback C S hS f').obj N ⟶ P)
    (hφ : φ = Stacks.AlgebraicGeometry.Space.pullbackTransport N e ≫ φ') (d : Stacks.AlgebraicGeometry.Space.ChartDiagram C S hS X.obj Y.obj f.hom)
    (s : N.val.obj (op d.V)) :
    Stacks.AlgebraicGeometry.Stack.chartRestrict f N P φ d s = Stacks.AlgebraicGeometry.Stack.chartRestrict f' N P φ' (d.transport C S hS e) s := by
  subst e
  subst hφ
  simp only [Stacks.AlgebraicGeometry.Space.pullbackTransport, eqToIso.hom, eqToHom_refl, Category.id_comp]
  rfl

/-- A family of morphisms out of inverse images along varying morphisms, at two equal morphisms,
differs by the transport. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.family_eq_pullbackTransport_comp {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces C S hS}
    {N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} C S hS Y.obj Y.property}
    {P : Stacks.AlgebraicGeometry.Space.Modules.{u, u} C S hS X.obj X.property}
    {p : (X ⟶ Y) → Prop} (Φ : ∀ f, p f → ((Stacks.AlgebraicGeometry.Space.modulePullback C S hS f).obj N ⟶ P))
    {f f' : X ⟶ Y} (e : f = f') (h : p f) (h' : p f') :
    Φ f h = Stacks.AlgebraicGeometry.Space.pullbackTransport N e ≫ Φ f' h' := by
  subst e
  simp [Stacks.AlgebraicGeometry.Space.pullbackTransport]

/-- Restriction along a chart diagram of affine charts, along a bijective change of rings and
through an isomorphism, is injective. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.injective_chartRestrict {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces C S hS} (f : X ⟶ Y)
    (N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} C S hS Y.obj Y.property) (P : Stacks.AlgebraicGeometry.Space.Modules.{u, u} C S hS X.obj
        X.property)
    (φ : (Stacks.AlgebraicGeometry.Space.modulePullback C S hS f).obj N ⟶ P) (hφ : IsIso φ)
    (d : Stacks.AlgebraicGeometry.Space.ChartDiagram C S hS X.obj Y.obj f.hom) (hN : (Stacks.SheafOfModules.IsQuasicoherentOnSite N))
    (haU : IsAffine ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver C S hS X.obj ⋙ Stacks.AlgebraicGeometry.BigFppfOver.toScheme C S hS).obj d.U))
    (haV : IsAffine ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver C S hS Y.obj ⋙ Stacks.AlgebraicGeometry.BigFppfOver.toScheme C S hS).obj d.V))
    (hb : Function.Bijective (Stacks.AlgebraicGeometry.Space.chartDiagramRestrict C S hS f d)) :
    Function.Injective (Stacks.AlgebraicGeometry.Stack.chartRestrict f N P φ d) := fun _ _ h =>
  Stacks.AlgebraicGeometry.Space.injective_modulePullbackChartSection f N hN d haU haV hb
    (Stacks.AlgebraicGeometry.Space.injective_val_app_of_isIso φ hφ (op d.U) h)

/-- The sections `Γ(T, a^*𝒢)` at a point `(T, a)`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Stack.pointSections (X : Stacks.AlgebraicGeometry.Stack.PointwiseFibration G) :=
  ((Stacks.AlgebraicGeometry.Space.modulePullback C S hS (Stacks.AlgebraicGeometry.Stack.pointMap G X)).obj M.F.obj).val.obj
    (op (Stacks.AlgebraicGeometry.Space.selfChart C S hS X.base))

/-- The transition `h^*(a^*𝒢) ⟶ a'^*𝒢` along an arrow `m : (T', a') ⟶ (T, a)`. -/
def _root_.Stacks.AlgebraicGeometry.Stack.pointwiseTransition {X Y : Stacks.AlgebraicGeometry.Stack.PointwiseFibration G} (m : X ⟶ Y) :
    (Stacks.AlgebraicGeometry.Space.modulePullback C S hS (Stacks.AlgebraicGeometry.Stack.baseMap m.base)).obj
        ((Stacks.AlgebraicGeometry.Space.modulePullback C S hS (Stacks.AlgebraicGeometry.Stack.pointMap G Y)).obj M.F.obj) ⟶
      (Stacks.AlgebraicGeometry.Space.modulePullback C S hS (Stacks.AlgebraicGeometry.Stack.pointMap G X)).obj M.F.obj :=
  Stacks.AlgebraicGeometry.Space.pointTransition M (Stacks.AlgebraicGeometry.Stack.baseMap m.base) (Stacks.AlgebraicGeometry.Stack.pointMap G Y) (Stacks.AlgebraicGeometry.Stack.arrowMap G m) (Stacks.AlgebraicGeometry.Stack.arrowMap_source G m)
    (Stacks.AlgebraicGeometry.Stack.arrowMap_target G m)

/-- The restriction map `Γ(T, a^*𝒢) ⟶ Γ(T', a'^*𝒢)` along an arrow `m : (T', a') ⟶ (T, a)`. -/
def _root_.Stacks.AlgebraicGeometry.Stack.pointSectionRestrict {X Y : Stacks.AlgebraicGeometry.Stack.PointwiseFibration G} (m : X ⟶ Y) :
    Stacks.AlgebraicGeometry.Stack.pointSections G M Y → Stacks.AlgebraicGeometry.Stack.pointSections G M X :=
  Stacks.AlgebraicGeometry.Stack.chartRestrict (Stacks.AlgebraicGeometry.Stack.baseMap m.base) ((Stacks.AlgebraicGeometry.Space.modulePullback C S hS (Stacks.AlgebraicGeometry.Stack.pointMap G Y)).obj M.F.obj)
    ((Stacks.AlgebraicGeometry.Space.modulePullback C S hS (Stacks.AlgebraicGeometry.Stack.pointMap G X)).obj M.F.obj) (Stacks.AlgebraicGeometry.Stack.pointwiseTransition G M m)
    (Stacks.AlgebraicGeometry.Space.selfChartDiagram C S hS m.base)

/-- `pointSectionRestrict` is additive. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.pointSectionRestrict_add {X Y : Stacks.AlgebraicGeometry.Stack.PointwiseFibration G} (m : X ⟶ Y)
    (s t : Stacks.AlgebraicGeometry.Stack.pointSections G M Y) :
    Stacks.AlgebraicGeometry.Stack.pointSectionRestrict G M m (s + t) =
      Stacks.AlgebraicGeometry.Stack.pointSectionRestrict G M m s + Stacks.AlgebraicGeometry.Stack.pointSectionRestrict G M m t :=
  Stacks.AlgebraicGeometry.Stack.chartRestrict_add (Stacks.AlgebraicGeometry.Stack.baseMap m.base) ((Stacks.AlgebraicGeometry.Space.modulePullback C S hS (Stacks.AlgebraicGeometry.Stack.pointMap G Y)).obj M.F.obj)
    ((Stacks.AlgebraicGeometry.Space.modulePullback C S hS (Stacks.AlgebraicGeometry.Stack.pointMap G X)).obj M.F.obj) (Stacks.AlgebraicGeometry.Stack.pointwiseTransition G M m)
    (Stacks.AlgebraicGeometry.Space.selfChartDiagram C S hS m.base) s t

/-- The module `Γ(T, a^*𝒢)` over `Γ(T, 𝒪_T)` at an affine object `(T, a)`. -/
def _root_.Stacks.AlgebraicGeometry.Stack.pointModule (x : Stacks.AlgebraicGeometry.Stack.AffineCategory C S hS (Stacks.CategoryTheory.presheafOfGroupoids
      (Stacks.AlgebraicGeometry.Stack.evaluationGroupoidFunctor G.toGroupoidInFunctors)).p) :
    ModuleCat.{u} ((Stacks.AlgebraicGeometry.Stack.affineStructurePresheaf C S hS (Stacks.CategoryTheory.presheafOfGroupoids
      (Stacks.AlgebraicGeometry.Stack.evaluationGroupoidFunctor G.toGroupoidInFunctors)).p).obj (op x)) :=
  ((Stacks.AlgebraicGeometry.Space.modulePullback C S hS (Stacks.AlgebraicGeometry.Stack.pointMap G x.obj)).obj M.F.obj).val.obj
    (op (Stacks.AlgebraicGeometry.Space.selfChart C S hS x.obj.base))

/-- The restriction map between the modules at two affine objects. -/
def _root_.Stacks.AlgebraicGeometry.Stack.affinePointRestrict {x y : Stacks.AlgebraicGeometry.Stack.AffineCategory C S hS (Stacks.CategoryTheory.presheafOfGroupoids
      (Stacks.AlgebraicGeometry.Stack.evaluationGroupoidFunctor G.toGroupoidInFunctors)).p} (m : x ⟶ y) :
    Stacks.AlgebraicGeometry.Stack.pointModule G M y → Stacks.AlgebraicGeometry.Stack.pointModule G M x :=
  Stacks.AlgebraicGeometry.Stack.pointSectionRestrict G M m.hom

/-- `affinePointRestrict` is semilinear along the restriction map of the structure presheaf. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.affinePointRestrict_smul {x y : Stacks.AlgebraicGeometry.Stack.AffineCategory C S hS (Stacks.CategoryTheory.presheafOfGroupoids
      (Stacks.AlgebraicGeometry.Stack.evaluationGroupoidFunctor G.toGroupoidInFunctors)).p} (m : x ⟶ y)
    (c : (Stacks.AlgebraicGeometry.Stack.affineStructurePresheaf C S hS (Stacks.CategoryTheory.presheafOfGroupoids
      (Stacks.AlgebraicGeometry.Stack.evaluationGroupoidFunctor G.toGroupoidInFunctors)).p).obj (op y))
    (s : Stacks.AlgebraicGeometry.Stack.pointModule G M y) :
    Stacks.AlgebraicGeometry.Stack.affinePointRestrict G M m (c • s) =
      ((Stacks.AlgebraicGeometry.Stack.affineStructurePresheaf C S hS _).map m.op).hom c • Stacks.AlgebraicGeometry.Stack.affinePointRestrict G M m s :=
  Stacks.AlgebraicGeometry.Stack.chartRestrict_smul (Stacks.AlgebraicGeometry.Stack.baseMap m.hom.base)
    ((Stacks.AlgebraicGeometry.Space.modulePullback C S hS (Stacks.AlgebraicGeometry.Stack.pointMap G y.obj)).obj M.F.obj)
    ((Stacks.AlgebraicGeometry.Space.modulePullback C S hS (Stacks.AlgebraicGeometry.Stack.pointMap G x.obj)).obj M.F.obj) (Stacks.AlgebraicGeometry.Stack.pointwiseTransition G M m.hom)
    (Stacks.AlgebraicGeometry.Space.selfChartDiagram C S hS m.hom.base) c s

/-- **Functoriality of the restriction maps.** -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.pointSectionRestrict_comp {X Y Z : Stacks.AlgebraicGeometry.Stack.PointwiseFibration G} (m₁ : X ⟶ Y) (m₂ : Y ⟶ Z)
    (s : Stacks.AlgebraicGeometry.Stack.pointSections G M Z) :
    Stacks.AlgebraicGeometry.Stack.pointSectionRestrict G M m₁ (Stacks.AlgebraicGeometry.Stack.pointSectionRestrict G M m₂ s) =
      Stacks.AlgebraicGeometry.Stack.pointSectionRestrict G M (m₁ ≫ m₂) s := by
  have ht : Stacks.AlgebraicGeometry.Stack.arrowMap G (m₁ ≫ m₂) ≫ G.target = (Stacks.AlgebraicGeometry.Stack.baseMap m₁.base ≫ Stacks.AlgebraicGeometry.Stack.baseMap m₂.base) ≫ Stacks.AlgebraicGeometry.Stack.pointMap G Z :=
    (Stacks.AlgebraicGeometry.Stack.arrowMap_target G (m₁ ≫ m₂)).trans
      (congrArg (· ≫ Stacks.AlgebraicGeometry.Stack.pointMap G Z) (Stacks.AlgebraicGeometry.Stack.baseMap_comp m₁.base m₂.base).symm)
  have hcomp := Stacks.AlgebraicGeometry.Space.pointTransition_comp M (Stacks.AlgebraicGeometry.Stack.baseMap m₁.base) (Stacks.AlgebraicGeometry.Stack.baseMap m₂.base) (Stacks.AlgebraicGeometry.Stack.pointMap G Z)
    (Stacks.AlgebraicGeometry.Stack.arrowMap G m₂) (Stacks.AlgebraicGeometry.Stack.arrowMap_source G m₂) (Stacks.AlgebraicGeometry.Stack.arrowMap_target G m₂)
    (Stacks.AlgebraicGeometry.Stack.arrowMap G m₁) (Stacks.AlgebraicGeometry.Stack.arrowMap_source G m₁) (Stacks.AlgebraicGeometry.Stack.arrowMap_target G m₁)
    (Stacks.AlgebraicGeometry.Stack.arrowMap G (m₁ ≫ m₂)) (Stacks.AlgebraicGeometry.Stack.arrowMap_source G (m₁ ≫ m₂)) ht (Stacks.AlgebraicGeometry.Stack.pairMap G m₁ m₂)
    (Stacks.AlgebraicGeometry.Stack.pairMap_firstArrow G m₁ m₂) (Stacks.AlgebraicGeometry.Stack.pairMap_secondArrow G m₁ m₂) (Stacks.AlgebraicGeometry.Stack.pairMap_comp G m₁ m₂)
  have h₁ := Stacks.AlgebraicGeometry.Stack.chartRestrict_comp (Stacks.AlgebraicGeometry.Stack.baseMap m₁.base) (Stacks.AlgebraicGeometry.Stack.baseMap m₂.base)
    ((Stacks.AlgebraicGeometry.Space.modulePullback C S hS (Stacks.AlgebraicGeometry.Stack.pointMap G Z)).obj M.F.obj)
    ((Stacks.AlgebraicGeometry.Space.modulePullback C S hS (Stacks.AlgebraicGeometry.Stack.pointMap G Y)).obj M.F.obj)
    ((Stacks.AlgebraicGeometry.Space.modulePullback C S hS (Stacks.AlgebraicGeometry.Stack.pointMap G X)).obj M.F.obj)
    (Stacks.AlgebraicGeometry.Stack.pointwiseTransition G M m₂) (Stacks.AlgebraicGeometry.Stack.pointwiseTransition G M m₁) _ hcomp
    (U := Stacks.AlgebraicGeometry.Space.selfChart C S hS X.base) (V := Stacks.AlgebraicGeometry.Space.selfChart C S hS Y.base)
    (W := Stacks.AlgebraicGeometry.Space.selfChart C S hS Z.base) m₁.base m₂.base
    (Stacks.AlgebraicGeometry.Space.selfChartDiagram C S hS m₁.base).comm (Stacks.AlgebraicGeometry.Space.selfChartDiagram C S hS m₂.base).comm s
  have hφ := Stacks.AlgebraicGeometry.Stack.family_eq_pullbackTransport_comp
    (p := fun f => Stacks.AlgebraicGeometry.Stack.arrowMap G (m₁ ≫ m₂) ≫ G.target = f ≫ Stacks.AlgebraicGeometry.Stack.pointMap G Z)
    (fun f h => Stacks.AlgebraicGeometry.Space.pointTransition M f (Stacks.AlgebraicGeometry.Stack.pointMap G Z) (Stacks.AlgebraicGeometry.Stack.arrowMap G (m₁ ≫ m₂))
      (Stacks.AlgebraicGeometry.Stack.arrowMap_source G (m₁ ≫ m₂)) h) (Stacks.AlgebraicGeometry.Stack.baseMap_comp m₁.base m₂.base) ht
    (Stacks.AlgebraicGeometry.Stack.arrowMap_target G (m₁ ≫ m₂))
  have h₂ := Stacks.AlgebraicGeometry.Stack.chartRestrict_transport (Stacks.AlgebraicGeometry.Stack.baseMap_comp m₁.base m₂.base)
    ((Stacks.AlgebraicGeometry.Space.modulePullback C S hS (Stacks.AlgebraicGeometry.Stack.pointMap G Z)).obj M.F.obj)
    ((Stacks.AlgebraicGeometry.Space.modulePullback C S hS (Stacks.AlgebraicGeometry.Stack.pointMap G X)).obj M.F.obj) _ _ hφ
    (Stacks.AlgebraicGeometry.Space.ChartDiagram.comp C S hS (Stacks.AlgebraicGeometry.Stack.baseMap m₁.base) (Stacks.AlgebraicGeometry.Stack.baseMap m₂.base)
      (U := Stacks.AlgebraicGeometry.Space.selfChart C S hS X.base) (V := Stacks.AlgebraicGeometry.Space.selfChart C S hS Y.base)
      (W := Stacks.AlgebraicGeometry.Space.selfChart C S hS Z.base) m₁.base m₂.base
      (Stacks.AlgebraicGeometry.Space.selfChartDiagram C S hS m₁.base).comm (Stacks.AlgebraicGeometry.Space.selfChartDiagram C S hS m₂.base).comm) s
  exact h₁.trans h₂

omit G in
/-- The map on global sections induced by the identity of `T` is bijective. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.bijective_toScheme_map_id_appTop (T : Stacks.AlgebraicGeometry.BigFppfOver C S hS) :
    Function.Bijective ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme C S hS).map (𝟙 T)).appTop.hom := by
  rw [CategoryTheory.Functor.map_id]
  simpa using Function.bijective_id

/-- The restriction map along an endomorphism equal to the identity is injective at an affine
point: the transition is an isomorphism and chart sections along an isomorphism of affine schemes
are injective. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.injective_pointSectionRestrict_of_eq_id {X : Stacks.AlgebraicGeometry.Stack.PointwiseFibration G} (m : X ⟶ X)
    (hm : m = 𝟙 X)
    (hX : IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme C S hS).obj X.base)) :
    Function.Injective (Stacks.AlgebraicGeometry.Stack.pointSectionRestrict G M m) := by
  have hiso : IsIso (Stacks.AlgebraicGeometry.Stack.pointwiseTransition G M m) :=
    Stacks.AlgebraicGeometry.Space.isIso_pointTransition M (Stacks.AlgebraicGeometry.Stack.baseMap m.base) (Stacks.AlgebraicGeometry.Stack.pointMap G X)
      (Stacks.AlgebraicGeometry.Stack.arrowMap G m) (Stacks.AlgebraicGeometry.Stack.arrowMap_source G m) (Stacks.AlgebraicGeometry.Stack.arrowMap_target G m)
  have hN := Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite C S hS
    (Stacks.AlgebraicGeometry.Stack.pointMap G X) M.F.obj M.F.property
  have ha : IsAffine ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver C S hS (Stacks.AlgebraicGeometry.Space.yonedaSpace C S hS X.base).obj ⋙
      Stacks.AlgebraicGeometry.BigFppfOver.toScheme C S hS).obj (Stacks.AlgebraicGeometry.Space.selfChart C S hS X.base)) := hX
  have hbase : m.base = 𝟙 X.base := by subst hm; rfl
  have hφ : Function.Bijective (Stacks.AlgebraicGeometry.Space.chartDiagramRestrict C S hS (Stacks.AlgebraicGeometry.Stack.baseMap m.base)
      (Stacks.AlgebraicGeometry.Space.selfChartDiagram C S hS m.base)) := by
    change Function.Bijective ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme C S hS).map m.base).appTop.hom
    rw [hbase]
    exact Stacks.AlgebraicGeometry.Stack.bijective_toScheme_map_id_appTop _
  exact Stacks.AlgebraicGeometry.Stack.injective_chartRestrict _ _ _ _ hiso _ hN ha ha hφ

/-- **The restriction map along an identity is the identity**, at an affine point: it is
idempotent by functoriality and injective. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.pointSectionRestrict_id {X : Stacks.AlgebraicGeometry.Stack.PointwiseFibration G}
    (hX : IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme C S hS).obj X.base)) (s : Stacks.AlgebraicGeometry.Stack.pointSections G M X) :
    Stacks.AlgebraicGeometry.Stack.pointSectionRestrict G M (𝟙 X) s = s :=
  Stacks.AlgebraicGeometry.Stack.injective_pointSectionRestrict_of_eq_id G M (𝟙 X) rfl hX
    ((Stacks.AlgebraicGeometry.Stack.pointSectionRestrict_comp G M (𝟙 X) (𝟙 X) s).trans
      (congrArg (fun m => Stacks.AlgebraicGeometry.Stack.pointSectionRestrict G M m s) (Category.comp_id (𝟙 X))))

/-- The restriction map between affine points along an identity is the identity. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.affinePointRestrict_id (x : Stacks.AlgebraicGeometry.Stack.AffineCategory C S hS (Stacks.CategoryTheory.presheafOfGroupoids
      (Stacks.AlgebraicGeometry.Stack.evaluationGroupoidFunctor G.toGroupoidInFunctors)).p) (s : Stacks.AlgebraicGeometry.Stack.pointModule G M x) :
    Stacks.AlgebraicGeometry.Stack.affinePointRestrict G M (𝟙 x) s = s :=
  Stacks.AlgebraicGeometry.Stack.pointSectionRestrict_id G M (X := x.obj) x.property s

/-- The restriction maps between affine points compose. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.affinePointRestrict_comp {x y z : (Stacks.AlgebraicGeometry.Stack.AffineCategory C S hS (Stacks.CategoryTheory.presheafOfGroupoids
      (Stacks.AlgebraicGeometry.Stack.evaluationGroupoidFunctor G.toGroupoidInFunctors)).p)ᵒᵖ} (f : x ⟶ y) (g : y ⟶ z)
    (s : Stacks.AlgebraicGeometry.Stack.pointModule G M x.unop) :
    Stacks.AlgebraicGeometry.Stack.affinePointRestrict G M (f ≫ g).unop s =
      Stacks.AlgebraicGeometry.Stack.affinePointRestrict G M g.unop (Stacks.AlgebraicGeometry.Stack.affinePointRestrict G M f.unop s) :=
  (Stacks.AlgebraicGeometry.Stack.pointSectionRestrict_comp G M g.unop.hom f.unop.hom s).symm

/-- The restriction map as a semilinear map. -/
def _root_.Stacks.AlgebraicGeometry.Stack.affinePointSemilinear {x y : (Stacks.AlgebraicGeometry.Stack.AffineCategory C S hS (Stacks.CategoryTheory.presheafOfGroupoids
      (Stacks.AlgebraicGeometry.Stack.evaluationGroupoidFunctor G.toGroupoidInFunctors)).p)ᵒᵖ} (f : x ⟶ y) :
    Stacks.AlgebraicGeometry.Stack.pointModule G M x.unop →ₛₗ[((Stacks.AlgebraicGeometry.Stack.affineStructurePresheaf C S hS _).map f).hom]
      Stacks.AlgebraicGeometry.Stack.pointModule G M y.unop where
  toFun := Stacks.AlgebraicGeometry.Stack.affinePointRestrict G M f.unop
  map_add' := Stacks.AlgebraicGeometry.Stack.pointSectionRestrict_add G M f.unop.hom
  map_smul' := Stacks.AlgebraicGeometry.Stack.affinePointRestrict_smul G M f.unop

/-- `affinePointSemilinear G M f` is `affinePointRestrict G M f.unop` on elements. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.affinePointSemilinear_apply {x y : (Stacks.AlgebraicGeometry.Stack.AffineCategory C S hS (Stacks.CategoryTheory.presheafOfGroupoids
      (Stacks.AlgebraicGeometry.Stack.evaluationGroupoidFunctor G.toGroupoidInFunctors)).p)ᵒᵖ} (f : x ⟶ y)
    (s : Stacks.AlgebraicGeometry.Stack.pointModule G M x.unop) :
    Stacks.AlgebraicGeometry.Stack.affinePointSemilinear G M f s = Stacks.AlgebraicGeometry.Stack.affinePointRestrict G M f.unop s :=
  rfl

/-- `affinePointSemilinear` along an identity is the identity. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.affinePointSemilinear_id (x : (Stacks.AlgebraicGeometry.Stack.AffineCategory C S hS (Stacks.CategoryTheory.presheafOfGroupoids
      (Stacks.AlgebraicGeometry.Stack.evaluationGroupoidFunctor G.toGroupoidInFunctors)).p)ᵒᵖ) (s : Stacks.AlgebraicGeometry.Stack.pointModule G M x.unop) :
    Stacks.AlgebraicGeometry.Stack.affinePointSemilinear G M (𝟙 x) s = s :=
  (Stacks.AlgebraicGeometry.Stack.affinePointSemilinear_apply G M (𝟙 x) s).trans (Stacks.AlgebraicGeometry.Stack.affinePointRestrict_id G M x.unop s)

/-- `affinePointSemilinear` preserves composition. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.affinePointSemilinear_comp {x y z : (Stacks.AlgebraicGeometry.Stack.AffineCategory C S hS (Stacks.CategoryTheory.presheafOfGroupoids
      (Stacks.AlgebraicGeometry.Stack.evaluationGroupoidFunctor G.toGroupoidInFunctors)).p)ᵒᵖ} (f : x ⟶ y) (g : y ⟶ z)
    (s : Stacks.AlgebraicGeometry.Stack.pointModule G M x.unop) :
    Stacks.AlgebraicGeometry.Stack.affinePointSemilinear G M (f ≫ g) s =
      Stacks.AlgebraicGeometry.Stack.affinePointSemilinear G M g (Stacks.AlgebraicGeometry.Stack.affinePointSemilinear G M f s) := by
  rw [Stacks.AlgebraicGeometry.Stack.affinePointSemilinear_apply G M (f ≫ g), Stacks.AlgebraicGeometry.Stack.affinePointSemilinear_apply G M g,
    Stacks.AlgebraicGeometry.Stack.affinePointSemilinear_apply G M f]
  exact Stacks.AlgebraicGeometry.Stack.affinePointRestrict_comp G M f g s

/-- **The presheaf of modules `(T, a) ↦ Γ(T, a^*𝒢)` on the affine points** of the pointwise
quotient `[U/_pR]`, with the restriction maps of the proof of Stacks 06WT. -/
def _root_.Stacks.AlgebraicGeometry.Stack.pointPresheaf : PresheafOfModules.{u} (Stacks.AlgebraicGeometry.Stack.affineStructurePresheaf C S hS (Stacks.CategoryTheory.presheafOfGroupoids
    (Stacks.AlgebraicGeometry.Stack.evaluationGroupoidFunctor G.toGroupoidInFunctors)).p) :=
  Stacks.PresheafOfModules.mkOfSemilinear (fun x => Stacks.AlgebraicGeometry.Stack.pointModule G M x.unop)
    (fun f => Stacks.AlgebraicGeometry.Stack.affinePointSemilinear G M f) (Stacks.AlgebraicGeometry.Stack.affinePointSemilinear_id G M)
    (fun f g s => Stacks.AlgebraicGeometry.Stack.affinePointSemilinear_comp G M f g s)

/-- The presheaf of modules `(T, a) ↦ Γ(T, a^*𝒢)` as a module on the chaotic affine ringed site of
`[U/_pR]` of Stacks 0H0E: on the chaotic site every presheaf is a sheaf. -/
def _root_.Stacks.AlgebraicGeometry.Stack.pointModuleSheaf : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf
    (Stacks.AlgebraicGeometry.Stack.AffineCategory.siteKindRingedSite C S hS (Stacks.CategoryTheory.presheafOfGroupoids
      (Stacks.AlgebraicGeometry.Stack.evaluationGroupoidFunctor G.toGroupoidInFunctors)).p
      (Stacks.CategoryTheory.isFiberedInGroupoids_presheafOfGroupoids _) .fppf).chaotic.O) :=
  ⟨Stacks.AlgebraicGeometry.Stack.pointPresheaf G M, Presheaf.isSheaf_bot _⟩

end AlgebraicGeometry.Stack

end
