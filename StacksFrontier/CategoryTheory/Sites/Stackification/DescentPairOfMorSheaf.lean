module

public import StacksFrontier.CategoryTheory.Sites.Stackification.GroupoidStackification
public import StacksFrontier.CategoryTheory.Sites.Stackification.StageThreeEffectiveDescent
public import StacksFrontier.CategoryTheory.Sites.Stackification.StageThreeGluing
public import StacksFrontier.CategoryTheory.Sites.Stackification.StageThreeStack
public import StacksFrontier.CategoryTheory.Sites.Stack.MorSeparated
public import StacksFrontier.CategoryTheory.FiberedInGroupoids.Fibrewise

/-!
# The third stage of the stackification of a fibred category with `Mor`-sheaves

Let `p : 𝒳 ⥤ 𝒞` be a fibred category over a site `(𝒞, J)` whose presheaves `Mor(x, y)` are
sheaves — condition (2) of Stacks 026F. Then the first two stages of the construction of the
stackification of Stacks 02ZN change nothing, and the third stage alone,
`CategoryTheory.Functor.DescentPair`, is a stackification of `p`: it is a stack, the 1-morphism
`CategoryTheory.Functor.toDescentPair` into it is fully faithful, and every object of it is locally
in the image. This file records those facts in the form a consumer applies them, including that
the third stage is fibred in groupoids when `p` is.

The one input not already in the construction is that `Mor`-sheaves make locally equal morphisms
equal (`CategoryTheory.Functor.eq_of_locallyEqual_of_isMorSheaf`): a morphism of `𝒳` factors
through the chosen cartesian lift of its base morphism by a morphism of a fibre, and two such
factorizations agreeing locally agree by separatedness of the morphism presheaf.

## Main results

* `CategoryTheory.Functor.eq_of_locallyEqual_of_isMorSheaf`: locally equal morphisms are equal.
* `CategoryTheory.Functor.isStack_descentPairProj_of_isMorSheaf`: the third stage is a stack.
* `CategoryTheory.Functor.essImage_pullbackFiber_toDescentPair`: its objects are locally in the
  image of `CategoryTheory.Functor.toDescentPair`.
* `CategoryTheory.Functor.isFiberedInGroupoids_descentPairProj`: it is fibred in groupoids when
  `p` is.
* `CategoryTheory.Functor.full_toDescentPair` and `CategoryTheory.Functor.faithful_toDescentPair`:
  `CategoryTheory.Functor.toDescentPair` is fully faithful when `p` is fibred in groupoids.

## References

* [Stacks Project, Tag 026F](https://stacks.math.columbia.edu/tag/026F)
* [Stacks Project, Tag 02ZN](https://stacks.math.columbia.edu/tag/02ZN)
* [Stacks Project, Tag 02ZP](https://stacks.math.columbia.edu/tag/02ZP)
-/

namespace Stacks
@[expose] public section

namespace CategoryTheory.Functor
open scoped _root_.CategoryTheory _root_.CategoryTheory.Functor

open _root_.CategoryTheory.Limits

universe vb w t₁ t₂

attribute [local implicit_reducible] CategoryTheory.Functor.Fiber CategoryTheory.Functor.Fiber.fiberInclusion

section Separated

variable {𝒞 : Type t₁} [CategoryTheory.Category.{vb} 𝒞] {𝒳 : Type t₂} [CategoryTheory.Category.{w} 𝒳]
  {p : 𝒳 ⥤ 𝒞} [p.IsFibered] {J : CategoryTheory.GrothendieckTopology 𝒞}

/-- **`Mor`-sheaves make locally equal morphisms equal.** If the presheaves `Mor(x, y)` of a
fibred category are sheaves, two morphisms of the total category which are locally equal — they
lie over one morphism of the base and agree after precomposition with every morphism lying over a
member of a covering sieve — are equal. -/
theorem eq_of_locallyEqual_of_isMorSheaf
    (hmor : ∀ (U : 𝒞) (x y : p.Fiber U), IsMorSheaf p J U x y)
    {x y : 𝒳} {a b : x ⟶ y} (h : (LocallyEqual p J a b)) : a = b := by
  obtain ⟨hab, R, hR, hloc⟩ := h
  let U := p.obj x
  let V := p.obj y
  let s : U ⟶ V := p.map a
  let y₀ : p.Fiber V := CategoryTheory.Functor.Fiber.mk (rfl : p.obj y = V)
  let x₀ : p.Fiber U := CategoryTheory.Functor.Fiber.mk (rfl : p.obj x = U)
  let y' := pullbackFiber p y₀ s
  let π : y'.val ⟶ y := CategoryTheory.Functor.IsPreFibered.pullbackMap y₀.property s
  have : p.IsCartesian s π := CategoryTheory.Functor.IsPreFibered.pullbackMap.IsCartesian y₀.property s
  have key : ∀ c : x ⟶ y, p.map a = p.map c →
      ∃ (c' : x ⟶ y'.val) (_ : p.IsHomLift (𝟙 U) c'), c' ≫ π = c := fun c hc ↦ by
    have : p.IsHomLift s c := by
      change p.IsHomLift (p.map a) c
      rw [hc]
      infer_instance
    exact ⟨_, CategoryTheory.Functor.IsCartesian.map_isHomLift p s π c, CategoryTheory.Functor.IsCartesian.fac p s π c⟩
  obtain ⟨a', ha'l, ha'⟩ := key a rfl
  obtain ⟨b', hb'l, hb'⟩ := key b hab
  have hmn : (⟨a', ha'l⟩ : x₀ ⟶ y') = ⟨b', hb'l⟩ := by
    refine eq_of_pullbackFiberHom_locally_eq (p := p) (hmor U x₀ y') hR fun W f hf ↦ ?_
    let φf : (pullbackFiber p x₀ f).val ⟶ x := CategoryTheory.Functor.IsPreFibered.pullbackMap x₀.property f
    have : p.IsCartesian f φf := CategoryTheory.Functor.IsPreFibered.pullbackMap.IsCartesian x₀.property f
    have hφ : R.arrows (p.map φf) := by
      rw [CategoryTheory.IsHomLift.fac' p f φf, CategoryTheory.eqToHom_refl, CategoryTheory.Category.comp_id]
      exact R.downward_closed hf _
    have h₂ : φf ≫ a' = φf ≫ b' := by
      have : p.IsHomLift f (φf ≫ a') := CategoryTheory.IsHomLift.comp_lift_id_right' p f φf U a'
      have : p.IsHomLift f (φf ≫ b') := CategoryTheory.IsHomLift.comp_lift_id_right' p f φf U b'
      refine CategoryTheory.Functor.IsStronglyCartesian.ext p s π f ?_
      rw [CategoryTheory.Category.assoc, CategoryTheory.Category.assoc, ha', hb']
      exact hloc φf hφ
    apply CategoryTheory.Functor.Fiber.hom_ext
    have : p.IsCartesian f (CategoryTheory.Functor.IsPreFibered.pullbackMap y'.property f) :=
      CategoryTheory.Functor.IsPreFibered.pullbackMap.IsCartesian y'.property f
    refine CategoryTheory.Functor.IsCartesian.ext p f (CategoryTheory.Functor.IsPreFibered.pullbackMap y'.property f) _ _ ?_
    rw [pullbackFiberHom_fac, pullbackFiberHom_fac]
    exact h₂
  rw [← ha', ← hb', show a' = b' from congrArg CategoryTheory.Functor.Fiber.fiberInclusion.map hmn]

end Separated

section ThirdStage

variable {𝒞 : Type t₁} [CategoryTheory.Category.{vb} 𝒞] {𝒴 : Type t₂} [CategoryTheory.Category.{max t₁ t₂ w vb} 𝒴]
  {q : 𝒴 ⥤ 𝒞} [q.IsFibered] {J : CategoryTheory.GrothendieckTopology 𝒞}

/-- **The third stage of the stackification of a fibred category with `Mor`-sheaves is a stack.**
This is Stacks 026F for `CategoryTheory.Functor.descentPairProj`, whose two remaining conditions
are `CategoryTheory.Functor.isMorSheaf_descentPairProj` and
`CategoryTheory.Functor.hasEffectiveDescent_descentPairProj`. -/
theorem isStack_descentPairProj_of_isMorSheaf
    (hmor : ∀ (U : 𝒞) (x y : q.Fiber U), IsMorSheaf q J U x y) :
    (IsStack ((descentPairProj q J)) J) where
  isFibered := inferInstance
  isMorSheaf := isMorSheaf_descentPairProj hmor (eq_of_locallyEqual_of_isMorSheaf hmor)
  hasEffectiveDescent :=
    hasEffectiveDescent_descentPairProj hmor (eq_of_locallyEqual_of_isMorSheaf hmor)

variable (q J) in
/-- **Every object of the third stage is locally in the image**: along every arrow of the sieve of
a descent pair, its chosen pullback is isomorphic, in the fibre, to the image of an object of the
fibre of `𝒴` under `CategoryTheory.Functor.toDescentPair`. -/
theorem essImage_pullbackFiber_toDescentPair (U : 𝒞) (x' : ((descentPairProj q J)).Fiber U) :
    ∃ R ∈ J U, ∀ ⦃V : 𝒞⦄ ⦃f : V ⟶ U⦄, R.arrows f →
      (fiberFunctorOfCompEq (isFibredOneMorphism_toDescentPair q J).comp_eq V).essImage
        (pullbackFiber ((descentPairProj q J)) x' f) := by
  obtain ⟨A, rfl⟩ := x'
  refine ⟨A.sieve, A.sieve_mem, fun V f hf ↦ ?_⟩
  obtain ⟨x, e, he⟩ := exists_isHomLift_id_iso_toDescentPair_obj A f hf
  have hx : q.obj x = V := by
    have h0 := CategoryTheory.IsHomLift.domain_eq ((descentPairProj q J)) (𝟙 V) e.hom
    rwa [← CategoryTheory.Functor.comp_obj, toDescentPair_comp_descentPairProj] at h0
  have hcart : ((descentPairProj q J)).IsCartesian f
      (DescentMor.mk (DescentPairData.pullbackHom A f) : A.pullback f ⟶ A) :=
    have := isStronglyCartesian_pullbackHom A f
    inferInstance
  have hV : ((descentPairProj q J)).obj (A.pullback f) = V := rfl
  have hA : ((descentPairProj q J)).obj A = A.pt := rfl
  have hfib : ((fiberFunctorOfCompEq (isFibredOneMorphism_toDescentPair q J).comp_eq V).obj
        (CategoryTheory.Functor.Fiber.mk hx)) ≅ (CategoryTheory.Functor.Fiber.mk hV) := Fiber.isoMk e he
  have hcmp : (CategoryTheory.Functor.Fiber.mk hV : ((descentPairProj q J)).Fiber V) ≅
      pullbackFiber ((descentPairProj q J)) (CategoryTheory.Functor.Fiber.mk hA) f :=
    (fiberIsoOfCartesian f (CategoryTheory.Functor.IsPreFibered.pullbackMap (CategoryTheory.Functor.Fiber.mk hA).property f)
      (DescentMor.mk (DescentPairData.pullbackHom A f))
      (CategoryTheory.Functor.IsPreFibered.pullbackMap.IsCartesian _ _) hcart).symm
  exact ⟨CategoryTheory.Functor.Fiber.mk hx, ⟨hfib ≪≫ hcmp⟩⟩

/-- **The third stage of the stackification of a category fibred in groupoids with `Mor`-sheaves
is fibred in groupoids.** This is Stacks 02ZP for the third stage. -/
theorem isFiberedInGroupoids_descentPairProj (hq : (IsFiberedInGroupoids q))
    (hmor : ∀ (U : 𝒞) (x y : q.Fiber U), IsMorSheaf q J U x y) :
    (IsFiberedInGroupoids ((descentPairProj q J))) :=
  Stackification.isFiberedInGroupoids_of_isStackification hq
    (isStack_descentPairProj_of_isMorSheaf hmor) (isFibredOneMorphism_toDescentPair q J)
    (fun U x y ↦ isLocallyBijective_morPresheafMap_toDescentPair U x y)
    (essImage_pullbackFiber_toDescentPair q J)

/-- **The functors induced on fibres by the 1-morphism into the third stage are full and
faithful**, for a category fibred in groupoids with `Mor`-sheaves. Faithfulness and fullness on
isomorphisms are `CategoryTheory.Functor.isFibrewiseFullyFaithful_toDescentPair`; every morphism of
a fibre of `𝒴` is an isomorphism. -/
theorem full_faithful_fiber_toDescentPair (hq : (IsFiberedInGroupoids q))
    (hmor : ∀ (U : 𝒞) (x y : q.Fiber U), IsMorSheaf q J U x y) (U : 𝒞) :
    (Fiber.mapOfComp q ((descentPairProj q J)) (toDescentPair q J)
        (isFibredOneMorphism_toDescentPair q J).comp_eq U).Full ∧
      (Fiber.mapOfComp q ((descentPairProj q J)) (toDescentPair q J)
        (isFibredOneMorphism_toDescentPair q J).comp_eq U).Faithful := by
  have hff := isFibrewiseFullyFaithful_toDescentPair hmor (J := J)
    (eq_of_locallyEqual_of_isMorSheaf hmor)
  refine ⟨⟨fun {a b} m ↦ ?_⟩, ⟨fun {a b} m n h ↦ hff.faithful m n h⟩⟩
  have hm : CategoryTheory.IsIso m :=
    ((isFiberedInGroupoids_descentPairProj hq hmor).fiber_isGroupoid U).all_isIso m
  obtain ⟨ι, hι⟩ := hff.full_iso (a := a) (b := b) (@CategoryTheory.asIso _ _ _ _ m hm)
  exact ⟨ι.hom, hι⟩

/-- **The 1-morphism into the third stage is full and faithful**, for a category fibred in
groupoids with `Mor`-sheaves: Stacks 003Z turns fibrewise full faithfulness into full
faithfulness. -/
theorem full_and_faithful_toDescentPair (hq : (IsFiberedInGroupoids q))
    (hmor : ∀ (U : 𝒞) (x y : q.Fiber U), IsMorSheaf q J U x y) :
    (toDescentPair q J).Full ∧ (toDescentPair q J).Faithful :=
  (IsFiberedInGroupoids.full_and_faithful_iff_forall_fiber q ((descentPairProj q J)) hq
    (isFiberedInGroupoids_descentPairProj hq hmor) (toDescentPair q J)
    (isFibredOneMorphism_toDescentPair q J).comp_eq).2
    (full_faithful_fiber_toDescentPair hq hmor)

end ThirdStage

end CategoryTheory.Functor

end
end Stacks
