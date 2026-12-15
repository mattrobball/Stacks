module

public import StacksFrontier.AlgebraicGeometry.Spaces.ModuleBaseChangeMate

/-!
# Scaffolding for the horizontal pasting law for sheaves of modules

The degree-zero horizontal pasting law of Stacks 0E47 for sheaves of modules on algebraic spaces
has as its geometric content `AlgebraicGeometry.Space.modulePullbackSquareComparison_horizontal`.
This file proves the five hypotheses that
`Stacks.Cohomology.DerivedBaseChangePasting.squareComparison_horizontal` asks for in that
setting, and applies it.

## Main definitions

* `AlgebraicGeometry.Space.modulePullbackEq`,
  `AlgebraicGeometry.Space.modulePullbackCompEqLeft` and
  `AlgebraicGeometry.Space.modulePullbackCompEqRight`: the three equalities of module inverse
  images induced by an equality of morphisms.
* `AlgebraicGeometry.Space.modulePullbackSplit`: the comparison of Stacks 03LU for inverse
  images, in the splitting direction.

## Main results

* `AlgebraicGeometry.Space.modulePullbackSquareComparison_eq_square`: the square comparison
  `AlgebraicGeometry.Space.modulePullbackSquareComparison` is
  `AlgebraicGeometry.Space.modulePullbackSquare` at the equalities `rfl` and `comm.symm`.
* `AlgebraicGeometry.Space.modulePullbackSquareComparison_hom_eq`: the square comparison
  written out as its three factors in the forward direction.
* `AlgebraicGeometry.Space.modulePullbackTriangle_hom_app_assoc`: the associativity pentagon of
  Stacks 03LU at a module in the splitting direction.
* `Stacks.CategoryTheory.congr_inv_app_of_whiskerLeft_eq` and
  `Stacks.CategoryTheory.map_congr_inv_app_of_whiskerRight_eq`: compatibility of a comparison
  with an equality of functors, with the hypothesis taken between natural transformations.
* `AlgebraicGeometry.Space.modulePullbackSplit_congr_left_natTrans` and
  `AlgebraicGeometry.Space.modulePullbackSplit_congr_right_natTrans`: their inputs here.
* `AlgebraicGeometry.Space.modulePasting_pentagon_bottom`,
  `AlgebraicGeometry.Space.modulePasting_pentagon_top`,
  `AlgebraicGeometry.Space.modulePasting_pentagon_middle`,
  `AlgebraicGeometry.Space.modulePasting_congr_rightSquare` and
  `AlgebraicGeometry.Space.modulePasting_congr_leftSquare`: the five hypotheses `h1`–`h5` of
  `Stacks.Cohomology.DerivedBaseChangePasting.squareComparison_horizontal`.
* `AlgebraicGeometry.Space.modulePasting_factors`: the application of
  `squareComparison_horizontal`, with every square comparison written out as its three factors.

## Implementation notes

The square comparisons of the rectangle

```
        g''        g'
  X'' ———→ X' ———→ X
   | f''     | f'    | f
   v         v       v
  Y'' ———→ Y' ———→ Y
         h         g
```

enter `squareComparison_horizontal` through their `.inv`, because
`AlgebraicGeometry.Space.modulePullbackCompIso` points from the composite of inverse images to
the inverse image along the composite.  The comparisons whose source is a threefold composite
are the named-composite `AlgebraicGeometry.Space.modulePullbackTriangle`.

A component of `transportNatTrans e` is `eqToHom (Functor.congr_obj e M)`, and matching two
spellings of one transport there makes the kernel whnf `(modulePullback B S hS k).obj M`, which
times out.  So the two compatibility hypotheses take their transports as arguments, and the
identity for the unprimed comparison is supplied between natural transformations; the passage to
components happens in `Stacks.CategoryTheory.congr_inv_app_of_whiskerLeft_eq` and
`Stacks.CategoryTheory.map_congr_inv_app_of_whiskerRight_eq`, where the functors are variables.
For the same reason `modulePullbackSquareComparison_hom_eq` is proved by rewriting rather than by
`rfl`.

## References

* [Stacks Project, Tag 0E47](https://stacks.math.columbia.edu/tag/0E47)
* [Stacks Project, Tag 0736](https://stacks.math.columbia.edu/tag/0736)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor
open Stacks.Cohomology.DerivedBaseChangePasting (transportNatTrans transportNatTrans_app)

universe u

namespace Stacks.CategoryTheory

/-- Transporting a componentwise identity between inverse comparisons along `eqToIso`s. -/
private theorem eqToIso_trans_inv_app_comp {A B : Type*} [Category* A] [Category* B]
    {K₁ K₂ L₁ L₂ H₁ H₂ : A ⥤ B} (C₁ : K₁ ≅ H₁) (C₂ : K₂ ≅ H₂)
    (q : K₁ = K₂) (r₁ : L₁ = K₁) (r₂ : L₂ = K₂) (s : L₁ = L₂) (M : A)
    (x : H₁.obj M ⟶ H₂.obj M)
    (hM : x ≫ C₂.inv.app M = C₁.inv.app M ≫ (transportNatTrans q).app M) :
    x ≫ (eqToIso r₂ ≪≫ C₂).inv.app M =
      (eqToIso r₁ ≪≫ C₁).inv.app M ≫ (transportNatTrans s).app M := by
  simp only [Iso.trans_inv, eqToIso.inv, NatTrans.comp_app, eqToHom_app,
    transportNatTrans_app, Category.assoc] at hM ⊢
  rw [reassoc_of% hM]
  simp only [eqToHom_trans]

/-- The compatibility of a comparison with an equality of its outer functor: the variant of
`Stacks.CategoryTheory.congr_inv_app_of_eqToIso_trans` in which the identity for `C₁`, `C₂` is
an equation of natural transformations, the transport whiskered by `G`. -/
theorem congr_inv_app_of_whiskerLeft_eq {A B C : Type*}
    [Category* A] [Category* B] [Category* C]
    {G : C ⥤ A} {F₁ F₂ : A ⥤ B} {K₁ K₂ L₁ L₂ : C ⥤ B}
    (C₁ : K₁ ≅ G ⋙ F₁) (C₂ : K₂ ≅ G ⋙ F₂) (D₁ : L₁ ≅ G ⋙ F₁) (D₂ : L₂ ≅ G ⋙ F₂)
    (p : F₁ = F₂) (q : K₁ = K₂) (r₁ : L₁ = K₁) (r₂ : L₂ = K₂) (s : L₁ = L₂)
    (h₁ : D₁ = eqToIso r₁ ≪≫ C₁) (h₂ : D₂ = eqToIso r₂ ≪≫ C₂)
    (h : Functor.whiskerLeft G (transportNatTrans p) ≫ C₂.inv =
      C₁.inv ≫ transportNatTrans q)
    (M : C) :
    (transportNatTrans p).app (G.obj M) ≫ D₂.inv.app M =
      D₁.inv.app M ≫ (transportNatTrans s).app M := by
  subst h₁ h₂
  exact eqToIso_trans_inv_app_comp C₁ C₂ q r₁ r₂ s M _
    (by simpa only [NatTrans.comp_app, Functor.whiskerLeft_app] using NatTrans.congr_app h M)

/-- The compatibility of a comparison with an equality of its inner functor: the variant of
`Stacks.CategoryTheory.map_congr_inv_app_of_eqToIso_trans` in which the identity for `C₁`, `C₂`
is an equation of natural transformations, whiskered by `F` on the right. -/
theorem map_congr_inv_app_of_whiskerRight_eq {A B C : Type*}
    [Category* A] [Category* B] [Category* C]
    {G₁ G₂ : C ⥤ A} {F : A ⥤ B} {K₁ K₂ L₁ L₂ : C ⥤ B}
    (C₁ : K₁ ≅ G₁ ⋙ F) (C₂ : K₂ ≅ G₂ ⋙ F) (D₁ : L₁ ≅ G₁ ⋙ F) (D₂ : L₂ ≅ G₂ ⋙ F)
    (p : G₁ = G₂) (q : K₁ = K₂) (r₁ : L₁ = K₁) (r₂ : L₂ = K₂) (s : L₁ = L₂)
    (h₁ : D₁ = eqToIso r₁ ≪≫ C₁) (h₂ : D₂ = eqToIso r₂ ≪≫ C₂)
    (h : Functor.whiskerRight (transportNatTrans p) F ≫ C₂.inv =
      C₁.inv ≫ transportNatTrans q)
    (M : C) :
    F.map ((transportNatTrans p).app M) ≫ D₂.inv.app M =
      D₁.inv.app M ≫ (transportNatTrans s).app M := by
  subst h₁ h₂
  exact eqToIso_trans_inv_app_comp C₁ C₂ q r₁ r₂ s M _
    (by simpa only [NatTrans.comp_app, Functor.whiskerRight_app] using NatTrans.congr_app h M)

end Stacks.CategoryTheory

namespace AlgebraicGeometry.Space

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The transports and the comparison, as named constants -/

section Named

variable {V W : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}

/-- The equality of module inverse images induced by an equality of morphisms. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.modulePullbackEq {k₁ k₂ : V ⟶ W} (e : k₁ = k₂) :
    Stacks.AlgebraicGeometry.Space.modulePullback B S hS k₁ = Stacks.AlgebraicGeometry.Space.modulePullback B S hS k₂ :=
  congrArg (Stacks.AlgebraicGeometry.Space.modulePullback B S hS) e

/-- The equality of inverse images along a composite induced by an equality of the inner
morphism, as a named constant. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.modulePullbackCompEqLeft {X Y Z : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} {a₁ a₂ : X ⟶ Y} (e : a₁ = a₂)
    (b : Y ⟶ Z) :
    Stacks.AlgebraicGeometry.Space.modulePullback B S hS (a₁ ≫ b) = Stacks.AlgebraicGeometry.Space.modulePullback B S hS (a₂ ≫ b) :=
  congrArg (fun k : X ⟶ Y => Stacks.AlgebraicGeometry.Space.modulePullback B S hS (k ≫ b)) e

/-- The equality of inverse images along a composite induced by an equality of the outer
morphism, as a named constant. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.modulePullbackCompEqRight {X Y Z : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (a : X ⟶ Y) {b₁ b₂ : Y ⟶ Z}
    (e : b₁ = b₂) :
    Stacks.AlgebraicGeometry.Space.modulePullback B S hS (a ≫ b₁) = Stacks.AlgebraicGeometry.Space.modulePullback B S hS (a ≫ b₂) :=
  congrArg (fun k : Y ⟶ Z => Stacks.AlgebraicGeometry.Space.modulePullback B S hS (a ≫ k)) e

/-- The comparison of Stacks 03LU for inverse images, in the splitting direction. -/
def _root_.Stacks.AlgebraicGeometry.Space.modulePullbackSplit {X Y Z : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Stacks.AlgebraicGeometry.Space.modulePullback B S hS (f ≫ g) ≅
      Stacks.AlgebraicGeometry.Space.modulePullback B S hS g ⋙ Stacks.AlgebraicGeometry.Space.modulePullback B S hS f :=
  (Stacks.AlgebraicGeometry.Space.modulePullbackCompIso B S hS f g).symm

/-- `AlgebraicGeometry.Space.modulePullbackSplit` read backwards is the comparison of
Stacks 03LU. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.modulePullbackSplit_inv {X Y Z : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (Stacks.AlgebraicGeometry.Space.modulePullbackSplit f g).inv = (Stacks.AlgebraicGeometry.Space.modulePullbackCompIso B S hS f g).hom := rfl

/-- The named-composite comparison `AlgebraicGeometry.Space.modulePullbackTriangle` is a
transport followed by `AlgebraicGeometry.Space.modulePullbackSplit`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.modulePullbackTriangle_eq_split {X Y Z : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} {f : X ⟶ Y}
    {g : Y ⟶ Z} {k : X ⟶ Z} (hk : f ≫ g = k) :
    Stacks.AlgebraicGeometry.Space.modulePullbackTriangle B S hS hk =
      eqToIso (Stacks.AlgebraicGeometry.Space.modulePullbackEq hk.symm) ≪≫ Stacks.AlgebraicGeometry.Space.modulePullbackSplit f g := rfl

/-! ### The two compatibilities between natural transformations

These are the inputs that `Stacks.CategoryTheory.congr_inv_app_of_whiskerLeft_eq` and
`Stacks.CategoryTheory.map_congr_inv_app_of_whiskerRight_eq` take.  Each carries its two
transports as arguments, equalities of inverse images implied by the equality of morphisms
`e`. -/

section Compat

variable {V W Z : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}

/-- Compatibility of the splitting comparison with an equality of the inner morphism, between
natural transformations: `AlgebraicGeometry.Space.modulePullbackCompIso_congr_left` one level
up. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.modulePullbackSplit_congr_left_natTrans {k₁ k₂ : V ⟶ W} (e : k₁ = k₂) (a : W ⟶ Z)
    (p : Stacks.AlgebraicGeometry.Space.modulePullback B S hS k₁ = Stacks.AlgebraicGeometry.Space.modulePullback B S hS k₂)
    (q : Stacks.AlgebraicGeometry.Space.modulePullback B S hS (k₁ ≫ a) = Stacks.AlgebraicGeometry.Space.modulePullback B S hS (k₂ ≫ a)) :
    Functor.whiskerLeft (Stacks.AlgebraicGeometry.Space.modulePullback B S hS a) (transportNatTrans p) ≫
        (Stacks.AlgebraicGeometry.Space.modulePullbackSplit k₂ a).inv =
      (Stacks.AlgebraicGeometry.Space.modulePullbackSplit k₁ a).inv ≫ transportNatTrans q := by
  subst e
  ext M
  simp

/-- Compatibility of the splitting comparison with an equality of the outer morphism, between
natural transformations. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.modulePullbackSplit_congr_right_natTrans (a : V ⟶ W) {k₁ k₂ : W ⟶ Z} (e : k₁ = k₂)
    (p : Stacks.AlgebraicGeometry.Space.modulePullback B S hS k₁ = Stacks.AlgebraicGeometry.Space.modulePullback B S hS k₂)
    (q : Stacks.AlgebraicGeometry.Space.modulePullback B S hS (a ≫ k₁) = Stacks.AlgebraicGeometry.Space.modulePullback B S hS (a ≫ k₂)) :
    Functor.whiskerRight (transportNatTrans p) (Stacks.AlgebraicGeometry.Space.modulePullback B S hS a) ≫
        (Stacks.AlgebraicGeometry.Space.modulePullbackSplit a k₂).inv =
      (Stacks.AlgebraicGeometry.Space.modulePullbackSplit a k₁).inv ≫ transportNatTrans q := by
  subst e
  ext M
  simp

end Compat

end Named

/-! ### The square comparison -/

section Square

variable {X Y X' Y' : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y')
    (g' : X' ⟶ X)

/-- `AlgebraicGeometry.Space.modulePullbackSquareComparison` of a commutative square is
`AlgebraicGeometry.Space.modulePullbackSquare` at the equalities `rfl` and `comm.symm`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.modulePullbackSquareComparison_eq_square (comm : g' ≫ f = f' ≫ g) :
    Stacks.AlgebraicGeometry.Space.modulePullbackSquareComparison f g f' g' comm =
      Stacks.AlgebraicGeometry.Space.modulePullbackSquare B S hS (e := g') (l := f) (r := f') (q := g) rfl comm.symm := rfl

/-- The square comparison in the forward direction, written out as its three factors. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.modulePullbackSquareComparison_hom_eq (comm : g' ≫ f = f' ≫ g) :
    (Stacks.AlgebraicGeometry.Space.modulePullbackSquareComparison f g f' g' comm).hom =
      (Stacks.AlgebraicGeometry.Space.modulePullbackCompIso B S hS g' f).hom ≫
        transportNatTrans (Stacks.AlgebraicGeometry.Space.modulePullbackEq comm) ≫
        (Stacks.AlgebraicGeometry.Space.modulePullbackCompIso B S hS f' g).inv := by
  rw [Stacks.AlgebraicGeometry.Space.modulePullbackSquareComparison, ← Stacks.AlgebraicGeometry.Space.eqToHom_eq_transportNatTrans]
  simp

end Square

/-! ### The associativity pentagon in the splitting direction -/

section Pentagon

variable {W X Y Z : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}

/-- The associativity pentagon of Stacks 03LU at a module, in the splitting direction: for
three composable morphisms of algebraic spaces, the two ways of splitting the inverse image
along the threefold composite into three steps agree. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.modulePullbackTriangle_hom_app_assoc
    {f : W ⟶ X} {g : X ⟶ Y} {p : Y ⟶ Z} {k : W ⟶ Y} {q : X ⟶ Z} {r : W ⟶ Z}
    (hk : f ≫ g = k) (hq : g ≫ p = q) (hr : f ≫ q = r) (hkr : k ≫ p = r)
    (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS Z.obj Z.property) :
    (Stacks.AlgebraicGeometry.Space.modulePullbackTriangle B S hS hkr).hom.app M ≫
        (Stacks.AlgebraicGeometry.Space.modulePullbackTriangle B S hS hk).hom.app ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS p).obj M) =
      (Stacks.AlgebraicGeometry.Space.modulePullbackTriangle B S hS hr).hom.app M ≫
        (Stacks.AlgebraicGeometry.Space.modulePullback B S hS f).map ((Stacks.AlgebraicGeometry.Space.modulePullbackTriangle B S hS hq).hom.app M) := by
  have key := NatTrans.congr_app
    (congrArg Iso.hom (Stacks.AlgebraicGeometry.Space.modulePullbackTriangle_assoc B S hS hk hq hr hkr)) M
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    Functor.associator_hom_app, Category.comp_id] at key
  exact key

end Pentagon

/-! ### The first of the pasting law's five hypotheses -/

section Hyp

variable {X X' X'' Y Y' Y'' : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (f'' : X'' ⟶ Y'') (g : Y' ⟶ Y)
    (h : Y'' ⟶ Y')
variable (f : X ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X) (g'' : X'' ⟶ X')

/-- The pentagon along the bottom of the rectangle: hypothesis `h1` of
`Stacks.Cohomology.DerivedBaseChangePasting.squareComparison_horizontal`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.modulePasting_pentagon_bottom (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS Y.obj Y.property) :
    (Stacks.AlgebraicGeometry.Space.modulePullbackCompIso B S hS f'' h).hom.app ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS g).obj M) ≫
        (Stacks.AlgebraicGeometry.Space.modulePullbackTriangle B S hS
          (f := f'' ≫ h) (g := g) (Category.assoc f'' h g)).symm.hom.app M =
      (Stacks.AlgebraicGeometry.Space.modulePullback B S hS f'').map
          ((Stacks.AlgebraicGeometry.Space.modulePullbackCompIso B S hS h g).hom.app M) ≫
        (Stacks.AlgebraicGeometry.Space.modulePullbackCompIso B S hS f'' (h ≫ g)).hom.app M := by
  simpa only [Stacks.AlgebraicGeometry.Space.modulePullbackTriangle_rfl, Iso.symm_inv, Iso.symm_hom] using
    (Stacks.AlgebraicGeometry.Space.modulePullbackTriangle_inv_app_assoc B S hS (f := f'') (g := h) (p := g)
    (k := f'' ≫ h) (q := h ≫ g) (r := f'' ≫ h ≫ g) rfl rfl rfl (Category.assoc f'' h g) M).symm

/-- The pentagon along the top of the rectangle: hypothesis `h2` of
`Stacks.Cohomology.DerivedBaseChangePasting.squareComparison_horizontal`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.modulePasting_pentagon_top (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS Y.obj Y.property) :
    (Stacks.AlgebraicGeometry.Space.modulePullbackCompIso B S hS g'' g').hom.app ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS f).obj M) ≫
        (Stacks.AlgebraicGeometry.Space.modulePullbackCompIso B S hS (g'' ≫ g') f).hom.app M =
      (Stacks.AlgebraicGeometry.Space.modulePullback B S hS g'').map ((Stacks.AlgebraicGeometry.Space.modulePullbackCompIso B S hS g' f).hom.app M) ≫
        (Stacks.AlgebraicGeometry.Space.modulePullbackTriangle B S hS (f := g'') (g := g' ≫ f)
          (Category.assoc g'' g' f).symm).symm.hom.app M := by
  simpa only [Stacks.AlgebraicGeometry.Space.modulePullbackTriangle_rfl, Iso.symm_inv, Iso.symm_hom] using
    (Stacks.AlgebraicGeometry.Space.modulePullbackTriangle_inv_app_assoc B S hS (f := g'') (g := g') (p := f)
    (k := g'' ≫ g') (q := g' ≫ f) (r := (g'' ≫ g') ≫ f) rfl rfl
    (Category.assoc g'' g' f).symm rfl M).symm

/-- The pentagon along the diagonal of the rectangle: hypothesis `h3` of
`squareComparison_horizontal`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.modulePasting_pentagon_middle (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS Y.obj Y.property) :
    (Stacks.AlgebraicGeometry.Space.modulePullbackCompIso B S hS g'' f').hom.app ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS g).obj M) ≫
        (Stacks.AlgebraicGeometry.Space.modulePullbackTriangle B S hS (f := g'' ≫ f') (g := g)
          (Category.assoc g'' f' g)).symm.hom.app M =
      (Stacks.AlgebraicGeometry.Space.modulePullback B S hS g'').map ((Stacks.AlgebraicGeometry.Space.modulePullbackCompIso B S hS f' g).hom.app M) ≫
        (Stacks.AlgebraicGeometry.Space.modulePullbackTriangle B S hS (f := g'') (g := f' ≫ g)
          (k := g'' ≫ f' ≫ g) rfl).symm.hom.app M := by
  simpa only [Stacks.AlgebraicGeometry.Space.modulePullbackTriangle_rfl, Iso.symm_inv, Iso.symm_hom] using
    (Stacks.AlgebraicGeometry.Space.modulePullbackTriangle_inv_app_assoc B S hS (f := g'') (g := f') (p := g)
    (k := g'' ≫ f') (q := f' ≫ g) (r := g'' ≫ f' ≫ g) rfl rfl rfl
    (Category.assoc g'' f' g) M).symm

/-! ### The two compatibility hypotheses

These are `h4` and `h5` of `squareComparison_horizontal`.  Each takes the two transports its
statement needs as arguments. -/

/-- The compatibility of the comparison with the commutativity of the right-hand square:
hypothesis `h4` of `squareComparison_horizontal`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.modulePasting_congr_rightSquare (comm : g' ≫ f = f' ≫ g)
    (esq : Stacks.AlgebraicGeometry.Space.modulePullback B S hS (f' ≫ g) = Stacks.AlgebraicGeometry.Space.modulePullback B S hS (g' ≫ f))
    (eWR : Stacks.AlgebraicGeometry.Space.modulePullback B S hS (g'' ≫ f' ≫ g) =
      Stacks.AlgebraicGeometry.Space.modulePullback B S hS ((g'' ≫ g') ≫ f))
    (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS Y.obj Y.property) :
    (Stacks.AlgebraicGeometry.Space.modulePullback B S hS g'').map ((transportNatTrans esq).app M) ≫
        (Stacks.AlgebraicGeometry.Space.modulePullbackTriangle B S hS (f := g'') (g := g' ≫ f)
          (Category.assoc g'' g' f).symm).symm.hom.app M =
      (Stacks.AlgebraicGeometry.Space.modulePullbackTriangle B S hS (f := g'') (g := f' ≫ g)
          (k := g'' ≫ f' ≫ g) rfl).symm.hom.app M ≫
        (transportNatTrans eWR).app M :=
  Stacks.CategoryTheory.map_congr_inv_app_of_whiskerRight_eq
    (Stacks.AlgebraicGeometry.Space.modulePullbackSplit g'' (f' ≫ g)) (Stacks.AlgebraicGeometry.Space.modulePullbackSplit g'' (g' ≫ f))
    (Stacks.AlgebraicGeometry.Space.modulePullbackTriangle B S hS (f := g'') (g := f' ≫ g) (k := g'' ≫ f' ≫ g) rfl)
    (Stacks.AlgebraicGeometry.Space.modulePullbackTriangle B S hS (f := g'') (g := g' ≫ f)
      (Category.assoc g'' g' f).symm)
    esq (Stacks.AlgebraicGeometry.Space.modulePullbackCompEqRight g'' comm.symm) _ _ eWR
    (Stacks.AlgebraicGeometry.Space.modulePullbackTriangle_eq_split rfl)
    (Stacks.AlgebraicGeometry.Space.modulePullbackTriangle_eq_split (Category.assoc g'' g' f).symm)
    (Stacks.AlgebraicGeometry.Space.modulePullbackSplit_congr_right_natTrans g'' comm.symm esq
      (Stacks.AlgebraicGeometry.Space.modulePullbackCompEqRight g'' comm.symm))
    M

/-- The compatibility of the comparison with the commutativity of the left-hand square:
hypothesis `h5` of `squareComparison_horizontal`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.modulePasting_congr_leftSquare (comm' : g'' ≫ f' = f'' ≫ h)
    (esq' : Stacks.AlgebraicGeometry.Space.modulePullback B S hS (f'' ≫ h) = Stacks.AlgebraicGeometry.Space.modulePullback B S hS (g'' ≫ f'))
    (eRW : Stacks.AlgebraicGeometry.Space.modulePullback B S hS (f'' ≫ h ≫ g) =
      Stacks.AlgebraicGeometry.Space.modulePullback B S hS (g'' ≫ f' ≫ g))
    (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS Y.obj Y.property) :
    (transportNatTrans esq').app ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS g).obj M) ≫
        (Stacks.AlgebraicGeometry.Space.modulePullbackTriangle B S hS (f := g'' ≫ f') (g := g)
          (Category.assoc g'' f' g)).symm.hom.app M =
      (Stacks.AlgebraicGeometry.Space.modulePullbackTriangle B S hS (f := f'' ≫ h) (g := g)
          (Category.assoc f'' h g)).symm.hom.app M ≫
        (transportNatTrans eRW).app M :=
  Stacks.CategoryTheory.congr_inv_app_of_whiskerLeft_eq
    (Stacks.AlgebraicGeometry.Space.modulePullbackSplit (f'' ≫ h) g) (Stacks.AlgebraicGeometry.Space.modulePullbackSplit (g'' ≫ f') g)
    (Stacks.AlgebraicGeometry.Space.modulePullbackTriangle B S hS (f := f'' ≫ h) (g := g) (Category.assoc f'' h g))
    (Stacks.AlgebraicGeometry.Space.modulePullbackTriangle B S hS (f := g'' ≫ f') (g := g) (Category.assoc g'' f' g))
    esq' (Stacks.AlgebraicGeometry.Space.modulePullbackCompEqLeft comm'.symm g) _ _ eRW
    (Stacks.AlgebraicGeometry.Space.modulePullbackTriangle_eq_split (Category.assoc f'' h g))
    (Stacks.AlgebraicGeometry.Space.modulePullbackTriangle_eq_split (Category.assoc g'' f' g))
    (Stacks.AlgebraicGeometry.Space.modulePullbackSplit_congr_left_natTrans comm'.symm g esq'
      (Stacks.AlgebraicGeometry.Space.modulePullbackCompEqLeft comm'.symm g))
    M

end Hyp

/-! ### The pasting, with every comparison written out as its three factors -/

section Pasting

variable {X X' X'' Y Y' Y'' : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (f : X ⟶ Y) (f' : X' ⟶ Y')
    (f'' : X'' ⟶ Y'') (g : Y' ⟶ Y) (g' : X' ⟶ X) (h : Y'' ⟶ Y') (g'' : X'' ⟶ X')

/-- The horizontal pasting of the three square comparisons of a rectangle, with every
comparison written out as its three factors. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.modulePasting_factors (comm : g' ≫ f = f' ≫ g) (comm' : g'' ≫ f' = f'' ≫ h)
    (hW : g'' ≫ f' ≫ g = (g'' ≫ g') ≫ f) (hR : f'' ≫ h ≫ g = g'' ≫ f' ≫ g)
    (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS Y.obj Y.property) :
    (Stacks.AlgebraicGeometry.Space.modulePullback B S hS f'').map ((Stacks.AlgebraicGeometry.Space.modulePullbackCompIso B S hS h g).inv.app M) ≫
        ((Stacks.AlgebraicGeometry.Space.modulePullbackCompIso B S hS f'' h).hom.app ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS g).obj M) ≫
          (transportNatTrans
              (congrArg (fun k : X'' ⟶ Y' => Stacks.AlgebraicGeometry.Space.modulePullback B S hS k) comm').symm).app
            ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS g).obj M) ≫
          (Stacks.AlgebraicGeometry.Space.modulePullbackCompIso B S hS g'' f').inv.app
            ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS g).obj M)) ≫
        (Stacks.AlgebraicGeometry.Space.modulePullback B S hS g'').map
          ((Stacks.AlgebraicGeometry.Space.modulePullbackCompIso B S hS f' g).hom.app M ≫
            (transportNatTrans
              (congrArg (fun k : X' ⟶ Y => Stacks.AlgebraicGeometry.Space.modulePullback B S hS k) comm).symm).app M ≫
            (Stacks.AlgebraicGeometry.Space.modulePullbackCompIso B S hS g' f).inv.app M) ≫
        (Stacks.AlgebraicGeometry.Space.modulePullbackCompIso B S hS g'' g').hom.app ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS f).obj M) =
      (Stacks.AlgebraicGeometry.Space.modulePullbackCompIso B S hS f'' (h ≫ g)).hom.app M ≫
        (transportNatTrans (congrArg (fun k : X'' ⟶ Y => Stacks.AlgebraicGeometry.Space.modulePullback B S hS k)
          (Stacks.AlgebraicGeometry.Space.pasteBaseComm f g f' g' h f'' g'' comm comm')).symm).app M ≫
        (Stacks.AlgebraicGeometry.Space.modulePullbackCompIso B S hS (g'' ≫ g') f).inv.app M :=
  Stacks.Cohomology.DerivedBaseChangePasting.squareComparison_horizontal
    (Stacks.AlgebraicGeometry.Space.modulePullbackCompIso B S hS h g) (Stacks.AlgebraicGeometry.Space.modulePullbackCompIso B S hS g'' g')
    (Stacks.AlgebraicGeometry.Space.modulePullbackCompIso B S hS f' g) (Stacks.AlgebraicGeometry.Space.modulePullbackCompIso B S hS g' f)
    (Stacks.AlgebraicGeometry.Space.modulePullbackCompIso B S hS f'' h) (Stacks.AlgebraicGeometry.Space.modulePullbackCompIso B S hS g'' f')
    (Stacks.AlgebraicGeometry.Space.modulePullbackCompIso B S hS f'' (h ≫ g))
    (Stacks.AlgebraicGeometry.Space.modulePullbackCompIso B S hS (g'' ≫ g') f)
    (Stacks.AlgebraicGeometry.Space.modulePullbackTriangle B S hS (f := f'' ≫ h) (g := g) (Category.assoc f'' h g)).symm
    (Stacks.AlgebraicGeometry.Space.modulePullbackTriangle B S hS (f := g'') (g := g' ≫ f)
      (Category.assoc g'' g' f).symm).symm
    (Stacks.AlgebraicGeometry.Space.modulePullbackTriangle B S hS (f := g'') (g := f' ≫ g) (k := g'' ≫ f' ≫ g) rfl).symm
    (Stacks.AlgebraicGeometry.Space.modulePullbackTriangle B S hS (f := g'' ≫ f') (g := g) (Category.assoc g'' f' g)).symm
    (congrArg (fun k : X' ⟶ Y => Stacks.AlgebraicGeometry.Space.modulePullback B S hS k) comm).symm
    (congrArg (fun k : X'' ⟶ Y' => Stacks.AlgebraicGeometry.Space.modulePullback B S hS k) comm').symm
    (congrArg (fun k : X'' ⟶ Y => Stacks.AlgebraicGeometry.Space.modulePullback B S hS k)
      (Stacks.AlgebraicGeometry.Space.pasteBaseComm f g f' g' h f'' g'' comm comm')).symm
    (Stacks.AlgebraicGeometry.Space.modulePullbackEq hW) (Stacks.AlgebraicGeometry.Space.modulePullbackEq hR)
    (Stacks.AlgebraicGeometry.Space.modulePasting_pentagon_bottom f'' g h) (Stacks.AlgebraicGeometry.Space.modulePasting_pentagon_top f g' g'')
    (Stacks.AlgebraicGeometry.Space.modulePasting_pentagon_middle g f' g'')
    (Stacks.AlgebraicGeometry.Space.modulePasting_congr_rightSquare g f f' g' g'' comm
      (congrArg (fun k : X' ⟶ Y => Stacks.AlgebraicGeometry.Space.modulePullback B S hS k) comm).symm
      (Stacks.AlgebraicGeometry.Space.modulePullbackEq hW))
    (Stacks.AlgebraicGeometry.Space.modulePasting_congr_leftSquare f'' g h f' g'' comm'
      (congrArg (fun k : X'' ⟶ Y' => Stacks.AlgebraicGeometry.Space.modulePullback B S hS k) comm').symm
      (Stacks.AlgebraicGeometry.Space.modulePullbackEq hR))
    M

end Pasting

end AlgebraicGeometry.Space

end
