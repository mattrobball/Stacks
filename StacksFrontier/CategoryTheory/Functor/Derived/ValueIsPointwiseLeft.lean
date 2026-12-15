module

public import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
public import StacksFrontier.CategoryTheory.Functor.Derived.ValueIsPointwise

/-!
# A Deligne value of `LF` at `X` is a pointwise left derived functor at `X`

This is the dual of `StacksFrontier.CategoryTheory.Functor.Derived.ValueIsPointwise`. Let
`F : 𝒞 ⥤ ℋ` be a functor, let `W` be a class of morphisms of `𝒞` and let `X` be an object of
`𝒞`. If the pro-object `W/X ⟶ ℋ`, `(s : X' ⟶ X) ↦ F(X')` is essentially constant
(`CategoryTheory.Functor.IsLeftDerivedValueAt`, Stacks 05S9(2)) and `W` has a right calculus of
fractions, then `F` has a pointwise left derived functor at `X` in Mathlib's sense
(`CategoryTheory.Functor.HasPointwiseLeftDerivedFunctorAt`): a pointwise right Kan extension
along a localization functor `L` for `W` at `L(X)`.

## Main results

* `CategoryTheory.MorphismProperty.overToStructuredArrow`: the comparison functor
  `Ψ : W/X ⥤ StructuredArrow (L.obj X) L` sending `(s : X' ⟶ X)` in `W` to `X'` equipped with
  the inverse of `L(s)`.
* `CategoryTheory.MorphismProperty.initial_overToStructuredArrow`: `Ψ` is an initial functor,
  when `W` has a right calculus of fractions.
* `CategoryTheory.Functor.hasPointwiseLeftDerivedFunctorAt_of_isLeftDerivedValueAt` and
  `CategoryTheory.Functor.hasPointwiseLeftDerivedFunctor_of_isLeftDerivable`.

## Hypotheses used, and why

The right calculus of fractions is used, dually to the left calculus in the right-hand file, to
prove that `Ψ` is initial: every morphism `g : L(X) ⟶ L(Y)` is a right fraction `L(s)⁻¹ ∘ L(f)`
with `s : X' ⟶ X` in `W` (`CategoryTheory.Localization.exists_rightFraction`), and two right
fractions with the same image are related by `RightFractionRel`
(`CategoryTheory.MorphismProperty.RightFraction.map_eq_iff`). Nothing else is assumed. The
converse is not claimed.

## References

* [Stacks, Tag 05S9](https://stacks.math.columbia.edu/tag/05S9) (Deligne's condition)
* [Stacks, Tag 05Q4](https://stacks.math.columbia.edu/tag/05Q4) (the index category `W/X`)
-/

namespace Stacks
@[expose] public section

namespace CategoryTheory
open scoped _root_.CategoryTheory

open _root_.CategoryTheory.Category _root_.CategoryTheory.Limits

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace MorphismProperty
open scoped _root_.CategoryTheory.MorphismProperty

variable {C : Type u₁} [CategoryTheory.Category.{v₁} C] {D : Type u₂} [CategoryTheory.Category.{v₂} D]
  (W : CategoryTheory.MorphismProperty C) (L : C ⥤ D) [L.IsLocalization W] (X : C)

/-- The isomorphism `L(X') ≅ L(X)` attached to an object `(s : X' ⟶ X)` of the index category
`W/X` of Stacks 05S9, available because a localization functor inverts `W`.

This is `CategoryTheory.Localization.isoOfHom` at `s.hom`, with target `L.obj X`. -/
noncomputable def overIso (s : W.Over ⊤ X) : L.obj s.left ≅ L.obj X :=
  CategoryTheory.Localization.isoOfHom L W s.hom s.prop

/-- The forward map of `W.overIso L X s` is `L.map s.hom`. -/
@[simp]
lemma overIso_hom (s : W.Over ⊤ X) : ((CategoryTheory.MorphismProperty.overIso W L X s)).hom = L.map s.hom :=
  rfl

/-- The comparison functor `Ψ : W/X ⥤ StructuredArrow (L.obj X) L` between Deligne's index
category of Stacks 05S9 and the index category of the pointwise right Kan extension of a functor
along a localization functor `L` for `W` at `L(X)`.

An object `(s : X' ⟶ X)` of `W/X` is sent to `X'` equipped with the arrow
`L(s)⁻¹ : L(X) ⟶ L(X')`, and a morphism `u` of `W/X` to the underlying morphism `u.left` of
`𝒞`; the commutation condition in the comma category is `L(s)⁻¹ ≫ L(u.left) = L(t)⁻¹`, which
follows from `u.left ≫ t = s`. -/
noncomputable def overToStructuredArrow :
    W.Over ⊤ X ⥤ CategoryTheory.StructuredArrow (L.obj X) L where
  obj s := CategoryTheory.StructuredArrow.mk ((CategoryTheory.MorphismProperty.overIso W L X s)).inv
  map {s t} u := CategoryTheory.StructuredArrow.homMk u.left (by
    have hw : (u.left ≫ t.hom : s.left ⟶ X) = s.hom := CategoryTheory.MorphismProperty.Over.w u
    have hL : L.map u.left ≫ ((CategoryTheory.MorphismProperty.overIso W L X t)).hom = ((CategoryTheory.MorphismProperty.overIso W L X s)).hom := by
      simp only [overIso_hom, ← CategoryTheory.Functor.map_comp, hw]
    change ((CategoryTheory.MorphismProperty.overIso W L X s)).inv ≫ L.map u.left = ((CategoryTheory.MorphismProperty.overIso W L X t)).inv
    rw [CategoryTheory.Iso.inv_comp_eq, CategoryTheory.Iso.eq_comp_inv]
    exact hL)
  map_id s := by ext; simp
  map_comp u v := by ext; simp

/-- The underlying object of the image of `s` under `W.overToStructuredArrow L X` is
`s.left`. -/
@[simp]
lemma overToStructuredArrow_obj_right (s : W.Over ⊤ X) :
    (((CategoryTheory.MorphismProperty.overToStructuredArrow W L X)).obj s).right = s.left :=
  rfl

/-- The underlying morphism of the image of `u` under `W.overToStructuredArrow L X` is
`u.left`. -/
@[simp]
lemma overToStructuredArrow_map_right {s t : W.Over ⊤ X} (u : s ⟶ t) :
    (((CategoryTheory.MorphismProperty.overToStructuredArrow W L X)).map u).right = u.left :=
  rfl

/-- The image in the localization of the right fraction `s⁻¹ f`, computed by its defining
property: it is `g` as soon as `L(f) = L(s) ≫ g`. -/
lemma rightFraction_map_eq {Y A : C} (g : L.obj X ⟶ L.obj Y) (f : A ⟶ Y) (s : A ⟶ X) (hs : W s)
    (w : L.map f = L.map s ≫ g) :
    (CategoryTheory.MorphismProperty.RightFraction.mk s hs f).map L (CategoryTheory.Localization.inverts L W) = g := by
  have := CategoryTheory.Localization.inverts L W s hs
  rw [← CategoryTheory.cancel_epi (L.map s), ← w]
  exact CategoryTheory.MorphismProperty.RightFraction.map_s_comp_map (CategoryTheory.MorphismProperty.RightFraction.mk s hs f) L (CategoryTheory.Localization.inverts L W)

/-- An object of `CostructuredArrow Ψ d`, for `d` an object of `StructuredArrow (L.obj X) L`,
out of a right fraction: an arrow `s : A ⟶ X` in `W`, an arrow `f : A ⟶ d.right` and the identity
`L(f) = L(s) ≫ d.hom`, which says that `d.hom` is the fraction `s⁻¹ f`. -/
noncomputable def costructuredArrowMk (d : CategoryTheory.StructuredArrow (L.obj X) L) {A : C}
    (f : A ⟶ d.right) (s : A ⟶ X) (hs : W s) (w : L.map f = L.map s ≫ d.hom) :
    CategoryTheory.CostructuredArrow ((CategoryTheory.MorphismProperty.overToStructuredArrow W L X)) d :=
  CategoryTheory.CostructuredArrow.mk (Y := CategoryTheory.MorphismProperty.Over.mk ⊤ s hs)
    (CategoryTheory.StructuredArrow.homMk f
      ((CategoryTheory.Iso.inv_comp_eq ((CategoryTheory.MorphismProperty.overIso W L X (CategoryTheory.MorphismProperty.Over.mk ⊤ s hs)))).2 w))

/-- Every object of `CostructuredArrow Ψ d` is of the form
`CategoryTheory.MorphismProperty.costructuredArrowMk`: it is a factorization of `d.hom` as a
right fraction. -/
lemma exists_eq_costructuredArrowMk (d : CategoryTheory.StructuredArrow (L.obj X) L)
    (A : CategoryTheory.CostructuredArrow ((CategoryTheory.MorphismProperty.overToStructuredArrow W L X)) d) :
    ∃ (A' : C) (f : A' ⟶ d.right) (s : A' ⟶ X) (hs : W s) (w : L.map f = L.map s ≫ d.hom),
      A = (CategoryTheory.MorphismProperty.costructuredArrowMk W L X d f s hs w) :=
  ⟨A.left.left, A.hom.right, A.left.hom, A.left.prop,
    (CategoryTheory.Iso.inv_comp_eq ((CategoryTheory.MorphismProperty.overIso W L X A.left))).1 (CategoryTheory.StructuredArrow.w A.hom), rfl⟩

/-- **The dual comparison functor is initial.** For `W` with a right calculus of fractions, the
functor `Ψ : W/X ⥤ StructuredArrow (L.obj X) L` of
`CategoryTheory.MorphismProperty.overToStructuredArrow` is initial.

Fix `d = (Y, g : L(X) ⟶ L(Y))`. The category `CostructuredArrow Ψ d` is the category of
factorizations of `g` as a right fraction: an object is an arrow `s : X' ⟶ X` of `W` together
with `f : X' ⟶ Y` satisfying `L(f) = L(s) ≫ g`. It is nonempty because `g` is a right fraction
(`CategoryTheory.Localization.exists_rightFraction`), and connected because two right fractions
with the same image in the localization are related by `RightFractionRel`
(`CategoryTheory.MorphismProperty.RightFraction.map_eq_iff`), whose witnessing object maps to
both, giving a zigzag of length two. -/
theorem initial_overToStructuredArrow [W.HasRightCalculusOfFractions] :
    ((CategoryTheory.MorphismProperty.overToStructuredArrow W L X)).Initial where
  out d := by
    have hne : Nonempty (CategoryTheory.CostructuredArrow ((CategoryTheory.MorphismProperty.overToStructuredArrow W L X)) d) := by
      obtain ⟨φ, hφ⟩ := CategoryTheory.Localization.exists_rightFraction L W d.hom
      refine ⟨(CategoryTheory.MorphismProperty.costructuredArrowMk W L X d φ.f φ.s φ.hs) ?_⟩
      rw [hφ, CategoryTheory.MorphismProperty.RightFraction.map_s_comp_map]
    have hzz : ∀ A B : CategoryTheory.CostructuredArrow ((CategoryTheory.MorphismProperty.overToStructuredArrow W L X)) d,
        CategoryTheory.Zigzag A B := by
      intro A B
      obtain ⟨A', fA, sA, hsA, wA, rfl⟩ := (CategoryTheory.MorphismProperty.exists_eq_costructuredArrowMk W L X d A)
      obtain ⟨B', fB, sB, hsB, wB, rfl⟩ := (CategoryTheory.MorphismProperty.exists_eq_costructuredArrowMk W L X d B)
      have key : (CategoryTheory.MorphismProperty.RightFraction.mk sA hsA fA).map L (CategoryTheory.Localization.inverts L W)
          = (CategoryTheory.MorphismProperty.RightFraction.mk sB hsB fB).map L (CategoryTheory.Localization.inverts L W) := by
        rw [(CategoryTheory.MorphismProperty.rightFraction_map_eq W L X _ _ _ _ wA), (CategoryTheory.MorphismProperty.rightFraction_map_eq W L X _ _ _ _ wB)]
      obtain ⟨Z, t₁, t₂, hst, hft, ht⟩ := (CategoryTheory.MorphismProperty.RightFraction.map_eq_iff L W _ _).1 key
      have wT : L.map (t₁ ≫ fA) = L.map (t₁ ≫ sA) ≫ d.hom := by
        simp only [CategoryTheory.Functor.map_comp, wA, assoc]
      exact CategoryTheory.Zigzag.of_inv_hom
        (CategoryTheory.CostructuredArrow.homMk
          (f' := (CategoryTheory.MorphismProperty.costructuredArrowMk W L X d (t₁ ≫ fA) (t₁ ≫ sA) ht wT))
          (CategoryTheory.MorphismProperty.Over.homMk t₁ rfl)
          (CategoryTheory.StructuredArrow.hom_ext _ _ rfl))
        (CategoryTheory.CostructuredArrow.homMk
          (f' := (CategoryTheory.MorphismProperty.costructuredArrowMk W L X d (t₁ ≫ fA) (t₁ ≫ sA) ht wT))
          (CategoryTheory.MorphismProperty.Over.homMk t₂ hst.symm)
          (CategoryTheory.StructuredArrow.hom_ext _ _ hft.symm))
    exact @CategoryTheory.zigzag_isConnected _ _ hne hzz

end MorphismProperty

namespace Functor
open scoped _root_.CategoryTheory.Functor

variable {C : Type u₁} [CategoryTheory.Category.{v₁} C] {D : Type u₂} [CategoryTheory.Category.{v₂} D]
  {H : Type u₃} [CategoryTheory.Category.{v₃} H]

/-- Deligne's pro-object `W/X ⟶ ℋ`, `(s : X' ⟶ X) ↦ F(X')` of Stacks 05S9 is the comparison
functor `CategoryTheory.MorphismProperty.overToStructuredArrow` followed by the diagram whose
limit is the pointwise right Kan extension of `F` along `L` at `L(X)`. The two functors agree on
objects and on morphisms, so the isomorphism has identity components. -/
noncomputable def overToStructuredArrowCompProjCompIso (F : C ⥤ H) (W : CategoryTheory.MorphismProperty C)
    (L : C ⥤ D) [L.IsLocalization W] (X : C) :
    (CategoryTheory.MorphismProperty.overToStructuredArrow W L X) ⋙ CategoryTheory.StructuredArrow.proj (L.obj X) L ⋙ F ≅
      CategoryTheory.MorphismProperty.Over.forget W ⊤ X ⋙ CategoryTheory.Over.forget X ⋙ F :=
  CategoryTheory.NatIso.ofComponents (fun s => CategoryTheory.Iso.refl (F.obj s.left)) (fun u => by simp)

/-- If `W` has a right calculus of fractions and some cone on the pro-object
`W/X ⟶ ℋ`, `(s : X' ⟶ X) ↦ F(X')` is a value of the left derived functor of `F` at `X` in
Deligne's sense (Stacks 05S9, `CategoryTheory.Functor.IsLeftDerivedValueAt`), then `F` has a
pointwise left derived functor at `X` in Mathlib's sense, i.e. `F` has a pointwise right Kan
extension along any localization functor for `W` at the image of `X`.

A Deligne value is a limit cone (`IsLeftDerivedValueAt.isLimit`), and the pro-object is the
initial comparison functor `Ψ` (`MorphismProperty.initial_overToStructuredArrow`) followed by the
Kan-extension diagram, so the Kan-extension diagram has a limit too. -/
theorem hasPointwiseLeftDerivedFunctorAt_of_isLeftDerivedValueAt (F : C ⥤ H)
    (W : CategoryTheory.MorphismProperty C) [W.HasRightCalculusOfFractions] (X : C)
    {c : Cone (CategoryTheory.MorphismProperty.Over.forget W ⊤ X ⋙ CategoryTheory.Over.forget X ⋙ F)}
    (hc : (IsLeftDerivedValueAt F W X c)) :
    F.HasPointwiseLeftDerivedFunctorAt W X := by
  have : HasLimit
      (CategoryTheory.MorphismProperty.Over.forget W ⊤ X ⋙ CategoryTheory.Over.forget X ⋙ F) :=
    HasLimit.mk ⟨c, hc.isLimit⟩
  have : ((CategoryTheory.MorphismProperty.overToStructuredArrow W W.Q X)).Initial :=
    (CategoryTheory.MorphismProperty.initial_overToStructuredArrow W W.Q X)
  have : HasLimit ((CategoryTheory.MorphismProperty.overToStructuredArrow W W.Q X) ⋙
      CategoryTheory.StructuredArrow.proj (W.Q.obj X) W.Q ⋙ F) :=
    hasLimit_of_iso ((Functor.overToStructuredArrowCompProjCompIso F W W.Q X)).symm
  rw [F.hasPointwiseLeftDerivedFunctorAt_iff W.Q W X]
  exact CategoryTheory.Functor.Initial.hasLimit_of_comp ((CategoryTheory.MorphismProperty.overToStructuredArrow W W.Q X))

/-- A functor that is left derivable relative to a class of
morphisms with a right calculus of fractions has a pointwise left derived functor. -/
theorem hasPointwiseLeftDerivedFunctor_of_isLeftDerivable (F : C ⥤ H)
    (W : CategoryTheory.MorphismProperty C) [W.HasRightCalculusOfFractions] (hF : (IsLeftDerivable F W)) :
    F.HasPointwiseLeftDerivedFunctor W := fun X =>
  (hF X).elim fun _ hc =>
    (Functor.hasPointwiseLeftDerivedFunctorAt_of_isLeftDerivedValueAt F W X hc)

end Functor

end CategoryTheory

end
end Stacks
