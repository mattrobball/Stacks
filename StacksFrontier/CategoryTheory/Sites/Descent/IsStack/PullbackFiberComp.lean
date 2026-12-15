module

public import StacksFrontier.CategoryTheory.Sites.Descent.IsStack.PullbackFiberHom

/-!
# The chosen pullback of a chosen pullback

The chosen pullback of `f^* y` along `ε` is a cartesian lift of `ε ≫ f` at `y`, hence canonically
isomorphic to the chosen pullback along the composite. The comparison is taken along a *named*
morphism equal to `ε ≫ f` (`CategoryTheory.Functor.pullbackFiberCompIso'`) so that its target can
be the chosen pullback along a morphism given by other means, with
`CategoryTheory.Functor.pullbackFiberCompIso` the case of the composite itself.

## Main definitions

* `CategoryTheory.Functor.pullbackFiberIdIso`, the chosen pullback along an identity;
* `CategoryTheory.Functor.pullbackFiberCompIso'` and
  `CategoryTheory.Functor.pullbackFiberCompIso`, the contraction of an iterated chosen pullback;
* `CategoryTheory.Functor.pullbackFiberComparison`, the comparison of the chosen pullbacks along
  two morphisms with a common further pullback.

## Main results

* `CategoryTheory.Functor.pullbackFiberCompIso'_pentagon` and
  `CategoryTheory.Functor.pullbackFiberCompIso_pentagon`, that contracting a threefold iterated
  chosen pullback in either order agrees.
-/

@[expose] public section

namespace Stacks
set_option backward.isDefEq.respectTransparency false
namespace CategoryTheory
open scoped _root_.CategoryTheory

open _root_.CategoryTheory.Limits Opposite

universe v₁ v₂ u₁ u₂

namespace Functor
open scoped _root_.CategoryTheory.Functor

variable {𝒮 : Type u₁} [CategoryTheory.Category.{v₁} 𝒮] {𝒳 : Type u₂} [CategoryTheory.Category.{v₂} 𝒳]

variable {p : 𝒳 ⥤ 𝒮} [p.IsFibered] {W : 𝒮} {y y' : p.Fiber W} {Z : 𝒮}

/-- Pulling back along an isomorphism of the base is injective on morphisms of the fibre. -/
lemma eq_of_pullbackFiberHom_eq (α β : y ⟶ y') (b : Z ⟶ W) [CategoryTheory.IsIso b]
    (h : pullbackFiberHom α b = pullbackFiberHom β b) : α = β := by
  have : p.IsCartesian b (CategoryTheory.Functor.IsPreFibered.pullbackMap y.property b) :=
    CategoryTheory.Functor.IsPreFibered.pullbackMap.IsCartesian y.property b
  have : p.IsStronglyCartesian b (CategoryTheory.Functor.IsPreFibered.pullbackMap y.property b) := inferInstance
  have : CategoryTheory.IsIso (CategoryTheory.Functor.IsPreFibered.pullbackMap y.property b) :=
    CategoryTheory.Functor.IsStronglyCartesian.isIso_of_base_isIso p b _
  refine CategoryTheory.Functor.Fiber.hom_ext ?_
  rw [← CategoryTheory.cancel_epi (CategoryTheory.Functor.IsPreFibered.pullbackMap y.property b), ← pullbackFiberHom_fac α b,
    ← pullbackFiberHom_fac β b, h]

/-- The chosen pullback along an identity is canonically isomorphic, in the fibre, to the object
itself. -/
noncomputable def pullbackFiberIdIso {T : 𝒮} (y : p.Fiber T) :
    pullbackFiber p y (𝟙 T) ≅ y :=
  have : p.IsHomLift (𝟙 T) (𝟙 y.val) := CategoryTheory.IsHomLift.id y.property
  fiberIsoOfCartesian (𝟙 T) (CategoryTheory.Functor.IsPreFibered.pullbackMap y.property (𝟙 T)) (𝟙 y.val)
    (CategoryTheory.Functor.IsPreFibered.pullbackMap.IsCartesian _ _) inferInstance

/-- The chosen cartesian lift of a chosen pullback of a chosen pullback, over a named morphism that
the composite equals. -/
lemma isCartesian_pullbackMap_comp_pullbackMap {T V Z : 𝒮} (y : p.Fiber T) (f : V ⟶ T) (ε : Z ⟶ V)
    (b : Z ⟶ T) (h : ε ≫ f = b) :
    p.IsCartesian b
      (CategoryTheory.Functor.IsPreFibered.pullbackMap (pullbackFiber p y f).property ε ≫
          CategoryTheory.Functor.IsPreFibered.pullbackMap y.property f) := by
  subst h
  infer_instance

/-- The chosen pullback of a chosen pullback is canonically isomorphic, in the fibre, to the
chosen pullback along a *named* morphism that the composite equals. -/
noncomputable def pullbackFiberCompIso' {T V Z : 𝒮} (y : p.Fiber T) (f : V ⟶ T) (ε : Z ⟶ V)
    (b : Z ⟶ T) (h : ε ≫ f = b) :
    pullbackFiber p (pullbackFiber p y f) ε ≅ pullbackFiber p y b :=
  fiberIsoOfCartesian b
    (CategoryTheory.Functor.IsPreFibered.pullbackMap (pullbackFiber p y f).property ε ≫
        CategoryTheory.Functor.IsPreFibered.pullbackMap y.property f)
    (CategoryTheory.Functor.IsPreFibered.pullbackMap y.property b) (isCartesian_pullbackMap_comp_pullbackMap y f ε b h)
    (CategoryTheory.Functor.IsPreFibered.pullbackMap.IsCartesian _ _)

-- for the statement of the `_assoc` lemma that `@[reassoc]` generates
/-- `pullbackFiberCompIso'` is compatible with the lifts it compares: followed by the chosen
cartesian lift of `b` it is the composite of the two chosen lifts of `ε` and `f`. -/
@[reassoc (attr := simp)]
lemma pullbackFiberCompIso'_hom_fac {T V Z : 𝒮} (y : p.Fiber T) (f : V ⟶ T) (ε : Z ⟶ V)
    (b : Z ⟶ T) (h : ε ≫ f = b) :
    CategoryTheory.Functor.Fiber.fiberInclusion.map (pullbackFiberCompIso' y f ε b h).hom ≫
        CategoryTheory.Functor.IsPreFibered.pullbackMap y.property b =
      CategoryTheory.Functor.IsPreFibered.pullbackMap (pullbackFiber p y
          f).property ε ≫ CategoryTheory.Functor.IsPreFibered.pullbackMap y.property f :=
  fiberIsoOfCartesian_hom_fac _ _ _ _ _

-- for the statement of the `_assoc` lemma that `@[reassoc]` generates
/-- The inverse of `pullbackFiberCompIso'`, followed by the composite of the chosen cartesian
lifts of `ε` and `f`, is the chosen cartesian lift of `b`. -/
@[reassoc (attr := simp)]
lemma pullbackFiberCompIso'_inv_fac {T V Z : 𝒮} (y : p.Fiber T) (f : V ⟶ T) (ε : Z ⟶ V)
    (b : Z ⟶ T) (h : ε ≫ f = b) :
    CategoryTheory.Functor.Fiber.fiberInclusion.map (pullbackFiberCompIso' y f ε b h).inv ≫
        CategoryTheory.Functor.IsPreFibered.pullbackMap (pullbackFiber p y
            f).property ε ≫ CategoryTheory.Functor.IsPreFibered.pullbackMap y.property f =
      CategoryTheory.Functor.IsPreFibered.pullbackMap y.property b :=
  fiberIsoOfCartesian_inv_fac _ _ _ _ _

/-- Contracting a threefold chosen pullback from the inside and from the outside agree. -/
lemma pullbackFiberCompIso'_pentagon {T V W Z : 𝒮} (y : p.Fiber T) (f : V ⟶ T) (ε : W ⟶ V)
    (γ : Z ⟶ W) (b : W ⟶ T) (hb : ε ≫ f = b) (m : Z ⟶ V) (hm : γ ≫ ε = m) (c : Z ⟶ T)
    (hc : m ≫ f = c) :
    pullbackFiberHom (pullbackFiberCompIso' y f ε b hb).hom γ ≫
        (pullbackFiberCompIso' y b γ c (by rw [← hb, ← hc, ← hm, CategoryTheory.Category.assoc])).hom =
      (pullbackFiberCompIso' (pullbackFiber p y f) ε γ m hm).hom ≫
        (pullbackFiberCompIso' y f m c hc).hom := by
  refine fiber_hom_ext_of_cartesian c (CategoryTheory.Functor.IsPreFibered.pullbackMap y.property c)
    (CategoryTheory.Functor.IsPreFibered.pullbackMap.IsCartesian _ _) _ _ ?_
  simp [CategoryTheory.Functor.map_comp, CategoryTheory.Category.assoc, pullbackFiberCompIso'_hom_fac,
    pullbackFiberCompIso'_hom_fac_assoc, pullbackFiberHom_fac_assoc]

/-- The chosen pullback of a chosen pullback is canonically isomorphic, in the fibre, to the chosen
pullback along the composite. -/
noncomputable def pullbackFiberCompIso {T V Z : 𝒮} (y : p.Fiber T) (f : V ⟶ T)
    (ε : Z ⟶ V) : pullbackFiber p (pullbackFiber p y f) ε ≅ pullbackFiber p y (ε ≫ f) :=
  pullbackFiberCompIso' y f ε (ε ≫ f) rfl

/-- `pullbackFiberCompIso'` at the composite itself is `pullbackFiberCompIso`. -/
@[simp]
lemma pullbackFiberCompIso'_rfl {T V Z : 𝒮} (y : p.Fiber T) (f : V ⟶ T) (ε : Z ⟶ V) :
    pullbackFiberCompIso' y f ε (ε ≫ f) rfl = pullbackFiberCompIso y f ε := rfl

/-- The forward direction of `pullbackFiberIdIso`, seen in `𝒳`, is the chosen cartesian lift of
the identity. -/
@[simp]
lemma pullbackFiberIdIso_hom_fac {T : 𝒮} (y : p.Fiber T) :
    CategoryTheory.Functor.Fiber.fiberInclusion.map (pullbackFiberIdIso
        y).hom = CategoryTheory.Functor.IsPreFibered.pullbackMap y.property (𝟙 T) := by
  have hid : p.IsHomLift (𝟙 T) (𝟙 y.val) := CategoryTheory.IsHomLift.id y.property
  have := hid
  exact (CategoryTheory.Category.comp_id _).symm.trans (fiberIsoOfCartesian_hom_fac (p := p) (b := 𝟙 T)
    (z := pullbackFiber p y (𝟙 T)) (z' := y) (a := y.val)
    (CategoryTheory.Functor.IsPreFibered.pullbackMap y.property (𝟙 T)) (𝟙 y.val)
    (CategoryTheory.Functor.IsPreFibered.pullbackMap.IsCartesian y.property (𝟙 T)) inferInstance)

-- for the statement of the `_assoc` lemma that `@[reassoc]` generates
/-- The inverse of `pullbackFiberIdIso`, followed by the chosen cartesian lift of the identity, is
the identity. -/
@[reassoc (attr := simp)]
lemma pullbackFiberIdIso_inv_fac {T : 𝒮} (y : p.Fiber T) :
    CategoryTheory.Functor.Fiber.fiberInclusion.map (pullbackFiberIdIso
        y).inv ≫ CategoryTheory.Functor.IsPreFibered.pullbackMap y.property (𝟙 T) =
      𝟙 y.val :=
  fiberIsoOfCartesian_inv_fac _ _ _ _ _

/-- Base changing the inverse of `pullbackFiberIdIso` along `b` is inverse to contracting the
chosen pullback along the identity. -/
lemma pullbackFiberHom_pullbackFiberIdIso_inv {T Z : 𝒮} (y : p.Fiber T) (b : Z ⟶ T) :
    pullbackFiberHom (pullbackFiberIdIso y).inv b ≫
        (pullbackFiberCompIso' y (𝟙 T) b b (CategoryTheory.Category.comp_id b)).hom = 𝟙 _ := by
  refine fiber_hom_ext_of_cartesian b (CategoryTheory.Functor.IsPreFibered.pullbackMap y.property b)
    (CategoryTheory.Functor.IsPreFibered.pullbackMap.IsCartesian _ _) _ _ ?_
  simp [CategoryTheory.Functor.map_comp, CategoryTheory.Category.assoc, pullbackFiberCompIso'_hom_fac,
    pullbackFiberHom_fac_assoc, pullbackFiberIdIso_inv_fac, CategoryTheory.Category.comp_id, CategoryTheory.Functor.map_id,
    CategoryTheory.Category.id_comp]

/-- `pullbackFiberHom_pullbackFiberIdIso_inv` solved for the base change: base changing the inverse
of `pullbackFiberIdIso` along `b` is inverse to contracting the chosen pullback along the
identity. -/
lemma pullbackFiberHom_pullbackFiberIdIso_inv_eq {T Z : 𝒮} (y : p.Fiber T) (b : Z ⟶ T) :
    pullbackFiberHom (pullbackFiberIdIso y).inv b =
      (pullbackFiberCompIso' y (𝟙 T) b b (CategoryTheory.Category.comp_id b)).inv := by
  rw [← CategoryTheory.cancel_mono (pullbackFiberCompIso' y (𝟙 T) b b (CategoryTheory.Category.comp_id b)).hom,
    pullbackFiberHom_pullbackFiberIdIso_inv, CategoryTheory.Iso.inv_hom_id]

/-- `pullbackFiberCompIso'_pentagon` in the spelling in which the two contractions of a threefold
chosen pullback that land over `(γ ≫ ε) ≫ f` are written with the composite, and only the one
landing over `γ ≫ (ε ≫ f)` needs its base morphism named. -/
lemma pullbackFiberCompIso_pentagon {T V W Z : 𝒮} (y : p.Fiber T) (f : V ⟶ T) (ε : W ⟶ V)
    (γ : Z ⟶ W) :
    pullbackFiberHom (pullbackFiberCompIso y f ε).hom γ ≫
        (pullbackFiberCompIso' y (ε ≫ f) γ ((γ ≫ ε) ≫ f) (CategoryTheory.Category.assoc _ _ _).symm).hom =
      (pullbackFiberCompIso (pullbackFiber p y f) ε γ).hom ≫
        (pullbackFiberCompIso y f (γ ≫ ε)).hom :=
  pullbackFiberCompIso'_pentagon y f ε γ _ rfl _ rfl _ rfl

/-- The canonical isomorphism, in the fibre over `Z`, between the chosen pullbacks along `ε` and
`ε'` of the chosen pullbacks of one object `y` along `f` and `g`, for `ε ≫ f = ε' ≫ g`: both carry
a cartesian morphism to `y` over that common composite. -/
noncomputable def pullbackFiberComparison {T : 𝒮} (y : p.Fiber T) {V W Z : 𝒮} {f : V ⟶ T}
    {g : W ⟶ T} (ε : Z ⟶ V) (ε' : Z ⟶ W) (heq : ε ≫ f = ε' ≫ g) :
    pullbackFiber p (pullbackFiber p y f) ε ≅ pullbackFiber p (pullbackFiber p y g) ε' :=
  have : p.IsCartesian ε (CategoryTheory.Functor.IsPreFibered.pullbackMap (pullbackFiber p y f).property ε) :=
    CategoryTheory.Functor.IsPreFibered.pullbackMap.IsCartesian _ _
  have : p.IsCartesian f (CategoryTheory.Functor.IsPreFibered.pullbackMap y.property f) :=
    CategoryTheory.Functor.IsPreFibered.pullbackMap.IsCartesian _ _
  have : p.IsCartesian ε' (CategoryTheory.Functor.IsPreFibered.pullbackMap (pullbackFiber p y g).property ε') :=
    CategoryTheory.Functor.IsPreFibered.pullbackMap.IsCartesian _ _
  have : p.IsCartesian g (CategoryTheory.Functor.IsPreFibered.pullbackMap y.property g) :=
    CategoryTheory.Functor.IsPreFibered.pullbackMap.IsCartesian _ _
  fiberIsoOfCartesian (ε ≫ f)
    (CategoryTheory.Functor.IsPreFibered.pullbackMap (pullbackFiber p y f).property ε ≫
        CategoryTheory.Functor.IsPreFibered.pullbackMap y.property f)
    (CategoryTheory.Functor.IsPreFibered.pullbackMap (pullbackFiber p y g).property ε' ≫
        CategoryTheory.Functor.IsPreFibered.pullbackMap y.property g)
    inferInstance (by rw [heq]; infer_instance)

/-- The comparison of a chosen pullback with itself is the identity. -/
@[simp]
lemma pullbackFiberComparison_self {T : 𝒮} (y : p.Fiber T) {V Z : 𝒮} {f : V ⟶ T} (ε : Z ⟶ V)
    (heq : ε ≫ f = ε ≫ f) : (pullbackFiberComparison y ε ε heq).hom = 𝟙 _ :=
  fiberIsoOfCartesian_self _ _ _

-- for the statement of the `_assoc` lemma that `@[reassoc]` generates
/-- `pullbackFiberCompIso` is compatible with the lifts it compares: followed by the chosen
cartesian lift of `ε ≫ f` it is the composite of the two chosen lifts of `ε` and `f`. -/
@[reassoc (attr := simp)]
lemma pullbackFiberCompIso_hom_fac {T V Z : 𝒮} (y : p.Fiber T) (f : V ⟶ T) (ε : Z ⟶ V) :
    CategoryTheory.Functor.Fiber.fiberInclusion.map (pullbackFiberCompIso y f ε).hom ≫
        CategoryTheory.Functor.IsPreFibered.pullbackMap y.property (ε ≫ f) =
      CategoryTheory.Functor.IsPreFibered.pullbackMap (pullbackFiber p y
          f).property ε ≫ CategoryTheory.Functor.IsPreFibered.pullbackMap y.property f :=
  pullbackFiberCompIso'_hom_fac _ _ _ _ _

-- for the statement of the `_assoc` lemma that `@[reassoc]` generates
/-- The inverse of `pullbackFiberCompIso`, followed by the composite of the chosen cartesian lifts
of `ε` and `f`, is the chosen cartesian lift of `ε ≫ f`. -/
@[reassoc (attr := simp)]
lemma pullbackFiberCompIso_inv_fac {T V Z : 𝒮} (y : p.Fiber T) (f : V ⟶ T) (ε : Z ⟶ V) :
    CategoryTheory.Functor.Fiber.fiberInclusion.map (pullbackFiberCompIso y f ε).inv ≫
        CategoryTheory.Functor.IsPreFibered.pullbackMap (pullbackFiber p y
            f).property ε ≫ CategoryTheory.Functor.IsPreFibered.pullbackMap y.property f =
      CategoryTheory.Functor.IsPreFibered.pullbackMap y.property (ε ≫ f) :=
  pullbackFiberCompIso'_inv_fac _ _ _ _ _

/-- Base change along a composite is base change along the two factors in turn, after contracting
the iterated chosen pullbacks. -/
lemma pullbackFiberHom_comp_base {T : 𝒮} {y y' : p.Fiber T} (α : y ⟶ y') {V Z : 𝒮} (f : V ⟶ T)
    (γ : Z ⟶ V) :
    pullbackFiberHom α (γ ≫ f) =
      (pullbackFiberCompIso y f γ).inv ≫ pullbackFiberHom (pullbackFiberHom α f) γ ≫
        (pullbackFiberCompIso y' f γ).hom :=
  (pullbackFiberHom_uniq α (γ ≫ f) _ (by
    simp only [CategoryTheory.Functor.map_comp, CategoryTheory.Category.assoc, pullbackFiberCompIso_hom_fac,
      pullbackFiberHom_fac_assoc]
    rw [pullbackFiberHom_fac, pullbackFiberCompIso_inv_fac_assoc])).symm

-- for the statement of the `_assoc` lemma that `@[reassoc]` generates
/-- `pullbackFiberComparison` is compatible with the two composites of chosen cartesian lifts it
compares. -/
@[reassoc (attr := simp)]
lemma pullbackFiberComparison_hom_fac {T : 𝒮} (y : p.Fiber T) {V W Z : 𝒮} {f : V ⟶ T} {g : W ⟶ T}
    (ε : Z ⟶ V) (ε' : Z ⟶ W) (heq : ε ≫ f = ε' ≫ g) :
    CategoryTheory.Functor.Fiber.fiberInclusion.map (pullbackFiberComparison y ε ε' heq).hom ≫
        CategoryTheory.Functor.IsPreFibered.pullbackMap (pullbackFiber p y
            g).property ε' ≫ CategoryTheory.Functor.IsPreFibered.pullbackMap y.property g =
      CategoryTheory.Functor.IsPreFibered.pullbackMap (pullbackFiber p y
          f).property ε ≫ CategoryTheory.Functor.IsPreFibered.pullbackMap y.property f :=
  fiberIsoOfCartesian_hom_fac _ _ _ _ _

end Functor

end CategoryTheory
end Stacks
