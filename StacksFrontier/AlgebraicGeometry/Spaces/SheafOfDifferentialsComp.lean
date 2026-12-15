module

public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleModulePushforwardCompTransport
public import StacksFrontier.AlgebraicGeometry.Spaces.SheafOfDifferentials
public import StacksFrontier.CategoryTheory.Adjunction.LeftAdjointUniqTranspose

/-!
# Functoriality of the comparison map of sheaves of differentials

Let `X'' --g--> X' --f--> X` over `Y'' ⟶ Y' ⟶ Y` be a commutative diagram of algebraic spaces
over a scheme `S`.  Stacks 04CX attaches to each square its comparison map
`c_f : f^*Ω_{X/Y} ⟶ Ω_{X'/Y'}`, characterized by sending `f^*d_{X/Y}(t)` to `d_{X'/Y'}(f♯ t)`
on local sections, and Stacks 05Z7 asserts that these compose: `c_{f∘g} = c_g ∘ g^*c_f`.

The characterization of Stacks 04CX is
`AlgebraicGeometry.Space.IsSheafOfDifferentialsMap`, and its uniqueness clause is
`AlgebraicGeometry.Space.eq_of_isSheafOfDifferentialsMap`.  So Stacks 05Z7 is the assertion
that `c_g ∘ g^*c_f` satisfies that characterization for the outer square, which is exactly the
proof the Stacks project indicates; the equation of the source then follows from uniqueness.
This file carries out that verification, and the one clause of Stacks 03LU that it needs.

## Main results

* `AlgebraicGeometry.Space.isSheafOfDifferentialsMap_comp`: **Stacks 05Z7**, the
  characterization — the composite `c_g ∘ g^*c_f`, taken through the comparison
  `(g ≫ f)^* ≅ g^*f^*` of inverse images, has the characterizing property of Stacks 04CX for
  the outer square.
* `AlgebraicGeometry.Space.eq_comp_of_isSheafOfDifferentialsMap`: **Stacks 05Z7** itself,
  `c_{g ≫ f} = c_g ∘ g^*c_f`, each of the three comparison maps being named by its
  characterizing property, which by `eq_of_isSheafOfDifferentialsMap` determines it uniquely.
* `AlgebraicGeometry.Space.moduleSheafFunctor_map_compIsoCongr_hom_app`: the comparison
  `f_* ∘ g_* ≅ (f ≫ g)_*` of direct images of `𝒪`-modules of Stacks 03LU is the geometric
  comparison `AlgebraicGeometry.Space.smallToposMorphismTypeU_comp` of Stacks 03G2, part (3), on
  underlying sheaves of sets.  The comparison appears in the transported form that
  `AlgebraicGeometry.Space.modulePushforwardCompIso_eq_compIsoCongr` identifies it with;
  `AlgebraicGeometry.Space.modulePushforwardCompIso_hom_app_eq` is that identification at a
  single module.
* `AlgebraicGeometry.Space.structureSharpSet_comp`: Stacks 03G8, compatibility with
  composition, at the level of sheaves of sets.
* `AlgebraicGeometry.Space.homEquiv_comp_modulePullbackCompIso_inv_app`: the transpose of
  `c_g ∘ g^*c_f` for the outer square is the transpose of `c_f`, the direct image of the
  transpose of `c_g`, and the comparison of direct images.
* `AlgebraicGeometry.Space.universalDerivationHom_comp_transpose_comp_half₁` and
  `AlgebraicGeometry.Space.universalDerivationHom_comp_transpose_comp_half₂`: the two halves of
  the substitution chain of Stacks 05Z7 — the characterizing property of `c_f`, that of `c_g`
  along the direct image, the naturality of the geometric comparison, and the composition law
  for the structure map.

## Implementation notes

The iterated direct image of a module has two spellings of its underlying sheaf of sets,
`Sheaf.moduleSheafFunctor` of `AlgebraicGeometry.Space.modulePushforward` and the iterated
`AlgebraicGeometry.Space.smallEtaleDirectImage`, and identifying them unfolds
`modulePushforward`, `pushforwardModules` and `SheafOfModules.restrictScalars`.  The two halves
of the substitution chain each cross between the spellings once, which is affordable; gluing
them as *sheaves* of sets would cross again inside a statement that already crosses, and the
nested identifications that this forces on the implicit objects of the composites are not.

So the two halves are glued on *sections*:
`AlgebraicGeometry.Space.universalDerivationHom_comp_transpose_comp_half₁_sections` evaluates
the first half at a single local section, where the identification needed is between two types
rather than between two sheaves of types, and
`AlgebraicGeometry.Space.universalDerivationHom_comp_transpose_comp_factored` keeps the rest of
the chain inside the module spelling, where no identification arises at all.  This is possible
because `AlgebraicGeometry.Space.IsSheafOfDifferentialsMap` is itself a statement about
sections, so the conclusion never has to be assembled as an equation of sheaf morphisms.

## References

* [Stacks Project, Tag 05Z7](https://stacks.math.columbia.edu/tag/05Z7)
* [Stacks Project, Tag 04CX](https://stacks.math.columbia.edu/tag/04CX)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory

universe v₀ v₁ v₂ v₃ u₀ u₁ u₂ u₃

/-- Congruence for the second factor of a two-factor composite. -/
theorem _root_.Stacks.CategoryTheory.comp_congr_of_eq {C : Type u₀} [Category.{v₀} C] {A A' A'' : C} (a : A ⟶ A')
    {c c' : A' ⟶ A''} (h : c = c') : a ≫ c = a ≫ c' :=
  congrArg (fun m ↦ a ≫ m) h

/-- Regrouping of a four-factor composite onto its first three factors. -/
theorem _root_.Stacks.Root.CategoryTheory.comp_assoc₃ {C : Type u₀} [Category.{v₀} C] {O₀ O₁ O₂ O₃ O₄ : C} (a : O₀ ⟶ O₁)
    (b : O₁ ⟶ O₂) (c : O₂ ⟶ O₃) (d : O₃ ⟶ O₄) : a ≫ b ≫ c ≫ d = (a ≫ b ≫ c) ≫ d := by
  simp only [Category.assoc]

/-- The first half of a substitution chain: a three-factor composite rewritten by
factorizations of its two consecutive pairs. -/
theorem _root_.Stacks.CategoryTheory.comp_eq_of_factorizations₁ {C : Type u₀} [Category.{v₀} C] {O₀ O₁ O₂ O₃ O₅ O₆ : C}
    {A : O₀ ⟶ O₁} {a : O₁ ⟶ O₂} {b : O₂ ⟶ O₃} {s : O₀ ⟶ O₅} {m : O₅ ⟶ O₂} {d : O₅ ⟶ O₆}
    {e : O₆ ⟶ O₃} (h₁ : A ≫ a = s ≫ m) (h₂ : m ≫ b = d ≫ e) : A ≫ a ≫ b = s ≫ d ≫ e := by
  rw [← Category.assoc, h₁, Category.assoc, h₂]

/-- The second half of a substitution chain: a composite whose first three factors are
already factorized, rewritten by a factorization of its last pair and the composition law for
the first three. -/
theorem _root_.Stacks.CategoryTheory.comp_eq_of_factorizations₂ {C : Type u₀} [Category.{v₀} C] {O₀ O₃ O₄ O₅ O₆ O₇ : C}
    {c : O₃ ⟶ O₄} {s : O₀ ⟶ O₅} {d : O₅ ⟶ O₆} {e : O₆ ⟶ O₃} {k : O₆ ⟶ O₇} {D : O₇ ⟶ O₄}
    {t : O₀ ⟶ O₇} (h₃ : e ≫ c = k ≫ D) (h₄ : s ≫ d ≫ k = t) :
    (s ≫ d ≫ e) ≫ c = t ≫ D := by
  rw [Category.assoc, Category.assoc, h₃, ← Category.assoc d k D,
    ← Category.assoc s (d ≫ k) D, h₄]

namespace Sheaf

universe w₀ v₄ u₄

/-- Equal morphisms of sheaves of types agree on every section. -/
theorem _root_.Stacks.CategoryTheory.Sheaf.sections_congr {C : Type u₄} [Category.{v₄} C] {J : GrothendieckTopology C}
    {A E : Sheaf J (Type w₀)} {m m' : A ⟶ E} (h : m = m') (X : Cᵒᵖ)
    (s : (Stacks.CategoryTheory.Sheaf.sectionsFunctor J X).obj A) :
    (Stacks.CategoryTheory.Sheaf.sectionsFunctor J X).map m s = (Stacks.CategoryTheory.Sheaf.sectionsFunctor J X).map m' s :=
  congrArg (fun n ↦ (Stacks.CategoryTheory.Sheaf.sectionsFunctor J X).map n s) h

end Sheaf

namespace Functor

variable {A₀ : Type u₀} {A₁ : Type u₁} {A₂ : Type u₂} {E : Type u₃}
  [Category.{v₀} A₀] [Category.{v₁} A₁] [Category.{v₂} A₂] [Category.{v₃} E]

/-- A functor applied to a composition comparison transported along equalities of functors:
the transports contribute nothing, so the image is the image of the untransported
comparison. -/
theorem _root_.Stacks.CategoryTheory.Functor.map_compIsoCongr_hom_app {p p' : A₀ ⥤ A₁} {q q' : A₁ ⥤ A₂} {pq pq' : A₀ ⥤ A₂}
    (hp : p = p') (hq : q = q') (hpq : pq = pq') (P : p ⋙ q ≅ pq) (F : A₂ ⥤ E) (M : A₀)
    {T₁ T₂ : E} {t : T₁ ⟶ T₂} (ht : HEq (F.map (P.hom.app M)) t)
    (u : F.obj ((p' ⋙ q').obj M) ⟶ F.obj (pq'.obj M)) (hu : HEq u t) :
    F.map ((Stacks.CategoryTheory.Functor.compIsoCongr hp hq hpq P).hom.app M) = u := by
  subst hp hq hpq
  have h1 : F.map ((Stacks.CategoryTheory.Functor.compIsoCongr (rfl : p = p) (rfl : q = q) (rfl : pq = pq) P).hom.app M) =
      F.map (P.hom.app M) := by simp [Stacks.CategoryTheory.Functor.compIsoCongr]
  exact h1.trans (eq_of_heq (ht.trans hu.symm))

end Functor

end CategoryTheory

namespace AlgebraicGeometry.Space

universe u

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section Comp

variable {X Y Z : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}

/-- Equal morphisms of sheaves of modules have equal underlying morphisms of sheaves of
sets. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.moduleSheafFunctor_map_congr {W : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}
    {M N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS W.obj W.property} {c c' : M ⟶ N} (h : c = c') :
    (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS W)).map c =
      (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS W)).map c' :=
  congrArg (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS W)).map h

/-- The comparison of direct images of modules at the level of the morphisms of ringed topoi is
the geometric comparison of Stacks 03G2, part (3), on underlying sheaves of sets. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.moduleSheafFunctor_map_pushforwardModulesCompAt_hom_app (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) :
    (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Z)).map
        ((Stacks.AlgebraicGeometry.Space.pushforwardModulesCompAt B S hS f g).hom.app F) =
      (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU_comp B S hS f g).hom.app
        ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).obj F) :=
  ((congrArg (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Z)).map
        (show (Stacks.AlgebraicGeometry.Space.pushforwardModulesCompAt B S hS f g).hom.app F =
            (Stacks.AlgebraicGeometry.RingedToposHom.pushforwardModulesCompIso (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f)
                (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS g)).inv.app F ≫
              (Stacks.AlgebraicGeometry.Space.pushforwardModulesCompTransport B S hS f g).hom.app F from rfl)).trans
      (((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Z)).map_comp _ _).trans
        (congrArg₂ (fun a b ↦ a ≫ b)
          (Stacks.AlgebraicGeometry.Space.moduleSheafFunctor_map_pushforwardModulesCompIso_inv_app B S hS f g F)
          (Stacks.AlgebraicGeometry.Space.moduleSheafFunctor_map_pushforwardModulesCompTransport_hom_app B S hS f g F)))).trans
    (Category.id_comp _)

/-- The sheaf of sets underlying an iterated direct image of modules along the morphisms of
ringed topoi of Stacks 03G8 is the iterated direct image of sheaves of sets. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.moduleSheaf_pushforwardModules_comp_obj (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) :
    (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Z)).obj
        (((Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).pushforwardModules ⋙
          (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS g).pushforwardModules).obj F) =
      (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU B S hS g).pushforward.obj
        ((Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU B S hS f).pushforward.obj
          ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).obj F)) := rfl

/-- The sheaf of sets underlying the direct image of modules along the morphism of ringed topoi
of Stacks 03G8 of a composite is the direct image of sheaves of sets of the composite. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.moduleSheaf_pushforwardModules_obj (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) :
    (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU B S hS (f ≫ g)).pushforward.obj
        ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).obj F) =
      (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Z)).obj
        ((Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS (f ≫ g)).pushforwardModules.obj F) := rfl

/-- The sheaf of sets underlying an iterated direct image of `𝒪`-modules is the iterated direct
image of sheaves of sets. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.moduleSheaf_modulePushforward_comp_obj (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) :
    (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Z)).obj
        ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS f ⋙ Stacks.AlgebraicGeometry.Space.modulePushforward B S hS g).obj F) =
      (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU B S hS g).pushforward.obj
        ((Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU B S hS f).pushforward.obj
          ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).obj F)) := rfl

/-- The sheaf of sets underlying the direct image of `𝒪`-modules along a composite is the
direct image of sheaves of sets along the composite. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.moduleSheaf_modulePushforward_obj (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) :
    (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU B S hS (f ≫ g)).pushforward.obj
        ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).obj F) =
      (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Z)).obj
        ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS (f ≫ g)).obj F) := rfl

/-- The geometric comparison of Stacks 03G2, part (3), read on the iterated direct image of
modules taken through the morphisms of ringed topoi of Stacks 03G8: the underlying sheaf of
sets is the iterated direct image, so this is reflexivity. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.heq_smallToposMorphismTypeU_comp_hom_app_pushforwardModules (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) :
    HEq (show (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Z)).obj
            (((Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).pushforwardModules ⋙
              (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS g).pushforwardModules).obj F) ⟶
          (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Z)).obj
            ((Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS (f ≫ g)).pushforwardModules.obj F) from
        (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU_comp B S hS f g).hom.app
          ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).obj F))
      (show (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU B S hS g).pushforward.obj
            ((Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU B S hS f).pushforward.obj
              ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).obj F)) ⟶
          (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU B S hS (f ≫ g)).pushforward.obj
            ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).obj F) from
        (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU_comp B S hS f g).hom.app
          ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).obj F)) :=
  HEq.refl _

/-- The geometric comparison of Stacks 03G2, part (3), read on the iterated direct image of
`𝒪`-modules: the underlying sheaf of sets is the iterated direct image, so this is
reflexivity. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.heq_smallToposMorphismTypeU_comp_hom_app_modulePushforward (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) :
    HEq (show (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Z)).obj
            ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS f ⋙ Stacks.AlgebraicGeometry.Space.modulePushforward B S hS g).obj F) ⟶
          (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Z)).obj
            ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS (f ≫ g)).obj F) from
        (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU_comp B S hS f g).hom.app
          ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).obj F))
      (show (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU B S hS g).pushforward.obj
            ((Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU B S hS f).pushforward.obj
              ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).obj F)) ⟶
          (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU B S hS (f ≫ g)).pushforward.obj
            ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).obj F) from
        (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU_comp B S hS f g).hom.app
          ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).obj F)) :=
  HEq.refl _

/-- **Stacks 03LU.**  The comparison `f_* ∘ g_* ≅ (f ≫ g)_*` of direct images of `𝒪`-modules is
the geometric comparison `AlgebraicGeometry.Space.smallToposMorphismTypeU_comp` of Stacks 03G2,
part (3), on underlying sheaves of sets.  The comparison appears in the transported form that
`AlgebraicGeometry.Space.modulePushforwardCompIso_eq_compIsoCongr` identifies it with, and
`AlgebraicGeometry.Space.modulePushforwardCompIso_hom_app_eq` is that identification at a
single module. -/
@[stacks 03LU "the composition comparison for direct images is the geometric comparison"]
theorem _root_.Stacks.AlgebraicGeometry.Space.moduleSheafFunctor_map_compIsoCongr_hom_app (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) :
    (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Z)).map
        ((Stacks.CategoryTheory.Functor.compIsoCongr
          (Stacks.AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward B S hS f)
          (Stacks.AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward B S hS g)
          (Stacks.AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward B S hS (f ≫ g))
          (Stacks.AlgebraicGeometry.Space.pushforwardModulesCompAt B S hS f g)).hom.app F) =
      (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU_comp B S hS f g).hom.app
        ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).obj F) :=
  Stacks.CategoryTheory.Functor.map_compIsoCongr_hom_app
    (Stacks.AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward B S hS f)
    (Stacks.AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward B S hS g)
    (Stacks.AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward B S hS (f ≫ g))
    (Stacks.AlgebraicGeometry.Space.pushforwardModulesCompAt B S hS f g)
    (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Z)) F
    (heq_of_eq (Stacks.AlgebraicGeometry.Space.moduleSheafFunctor_map_pushforwardModulesCompAt_hom_app B S hS f g F))
    ((Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU_comp B S hS f g).hom.app
      ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).obj F))
    ((Stacks.AlgebraicGeometry.Space.heq_smallToposMorphismTypeU_comp_hom_app_modulePushforward B S hS f g F).trans
      (Stacks.AlgebraicGeometry.Space.heq_smallToposMorphismTypeU_comp_hom_app_pushforwardModules B S hS f g F).symm)

/-- `AlgebraicGeometry.Space.modulePushforwardCompIso_eq_compIsoCongr` on the underlying
natural transformations. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.modulePushforwardCompIso_hom_eq (f : X ⟶ Y) (g : Y ⟶ Z) :
    (Stacks.AlgebraicGeometry.Space.modulePushforwardCompIso B S hS f g).hom =
      (Stacks.CategoryTheory.Functor.compIsoCongr
          (Stacks.AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward B S hS f)
          (Stacks.AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward B S hS g)
          (Stacks.AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward B S hS (f ≫ g))
          (Stacks.AlgebraicGeometry.Space.pushforwardModulesCompAt B S hS f g)).hom :=
  congrArg Iso.hom (Stacks.AlgebraicGeometry.Space.modulePushforwardCompIso_eq_compIsoCongr B S hS f g)

/-- `AlgebraicGeometry.Space.modulePushforwardCompIso_eq_compIsoCongr` at a single module. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.modulePushforwardCompIso_hom_app_eq (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) :
    (Stacks.AlgebraicGeometry.Space.modulePushforwardCompIso B S hS f g).hom.app F =
      (Stacks.CategoryTheory.Functor.compIsoCongr
          (Stacks.AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward B S hS f)
          (Stacks.AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward B S hS g)
          (Stacks.AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward B S hS (f ≫ g))
          (Stacks.AlgebraicGeometry.Space.pushforwardModulesCompAt B S hS f g)).hom.app F :=
  CategoryTheory.NatTrans.congr_app (Stacks.AlgebraicGeometry.Space.modulePushforwardCompIso_hom_eq B S hS f g) F

/-- `AlgebraicGeometry.Space.moduleSheafFunctor_map_compIsoCongr_hom_app` with its equation
read at the direct images of sheaves of sets. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.moduleSheafFunctor_map_compIsoCongr_hom_app' (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) :
    (show (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU B S hS g).pushforward.obj
          ((Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU B S hS f).pushforward.obj
            ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).obj F)) ⟶
        (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU B S hS (f ≫ g)).pushforward.obj
          ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).obj F) from
      (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Z)).map
        ((Stacks.CategoryTheory.Functor.compIsoCongr
          (Stacks.AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward B S hS f)
          (Stacks.AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward B S hS g)
          (Stacks.AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward B S hS (f ≫ g))
          (Stacks.AlgebraicGeometry.Space.pushforwardModulesCompAt B S hS f g)).hom.app F)) =
      (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU_comp B S hS f g).hom.app
        ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).obj F) :=
  Stacks.AlgebraicGeometry.Space.moduleSheafFunctor_map_compIsoCongr_hom_app B S hS f g F

/-- **Stacks 03G8**, compatibility with composition, at the level of sheaves of sets. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.structureSharpSet_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    Stacks.AlgebraicGeometry.Space.structureSharpSet B S hS g ≫
        (Stacks.AlgebraicGeometry.Space.smallEtaleDirectImage B S hS g).map (Stacks.AlgebraicGeometry.Space.structureSharpSet B S hS f) ≫
        (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU_comp B S hS f g).hom.app (Stacks.AlgebraicGeometry.Space.structureSetSheaf B S hS X) =
      Stacks.AlgebraicGeometry.Space.structureSharpSet B S hS (f ≫ g) := by
  refine (Iso.cancel_iso_hom_right _ _
    ((Stacks.AlgebraicGeometry.Space.smallEtaleDirectImageRanIso B S hS (f ≫ g)).app (Stacks.AlgebraicGeometry.Space.structureSetSheaf B S hS X))).mp ?_
  refine Eq.trans ?_ (Stacks.AlgebraicGeometry.Space.structureSharpSet_comp_ranIso B S hS (f ≫ g)).symm
  refine Eq.trans (Category.assoc _ _ _) (Eq.trans
    (congrArg (fun m ↦ Stacks.AlgebraicGeometry.Space.structureSharpSet B S hS g ≫ m) (Category.assoc _ _ _)) ?_)
  exact (Stacks.AlgebraicGeometry.Space.structureSharpSet_comp_formula B S hS f g).trans
    (Stacks.AlgebraicGeometry.Space.structureSharpRanSet_comp B S hS f g)

/-- The direct image of modules is the direct image of sheaves of sets on the underlying
sheaves. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.moduleSheafFunctor_map_modulePushforward_map (f : X ⟶ Y)
    {M N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property} (m : M ⟶ N) :
    (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Y)).map
        ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS f).map m) =
      (Stacks.AlgebraicGeometry.Space.smallEtaleDirectImage B S hS f).map
        ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).map m) := rfl

/-- `AlgebraicGeometry.Space.modulePullbackCompIso` is the comparison of the two left adjoints
of `(f ≫ g)_*`, stated as an equation. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.modulePullbackCompIso_eq (f : X ⟶ Y) (g : Y ⟶ Z) :
    Stacks.AlgebraicGeometry.Space.modulePullbackCompIso B S hS f g =
      Adjunction.leftAdjointUniq (Stacks.AlgebraicGeometry.Space.moduleCompAdjunction B S hS f g)
        (Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction B S hS (f ≫ g)) := rfl

/-- `AlgebraicGeometry.Space.moduleCompAdjunction` written out. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.moduleCompAdjunction_eq (f : X ⟶ Y) (g : Y ⟶ Z) :
    Stacks.AlgebraicGeometry.Space.moduleCompAdjunction B S hS f g =
      ((Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction B S hS g).comp
        (Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction B S hS f)).ofNatIsoRight
          (Stacks.AlgebraicGeometry.Space.modulePushforwardCompIso B S hS f g) := rfl

/-- The transpose of a morphism out of `(f ≫ g)^*M`, written through the comparison of inverse
images: it is the iterated transpose, followed by the comparison of direct images. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.homEquiv_modulePullbackCompIso_inv_app_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS Z.obj Z.property) (N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property)
    (ψ : (Stacks.AlgebraicGeometry.Space.modulePullback B S hS g ⋙ Stacks.AlgebraicGeometry.Space.modulePullback B S hS f).obj M ⟶ N) :
    (Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction B S hS (f ≫ g)).homEquiv M N
        ((Stacks.AlgebraicGeometry.Space.modulePullbackCompIso B S hS f g).inv.app M ≫ ψ) =
      (Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction B S hS g).homEquiv M _
          ((Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction B S hS f).homEquiv _ N ψ) ≫
        (Stacks.AlgebraicGeometry.Space.modulePushforwardCompIso B S hS f g).hom.app N := by
  rw [Stacks.AlgebraicGeometry.Space.modulePullbackCompIso_eq, Stacks.CategoryTheory.Adjunction.homEquiv_leftAdjointUniq_inv_app_comp,
    Stacks.AlgebraicGeometry.Space.moduleCompAdjunction_eq, Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv]
  rfl

end Comp

section Differentials

variable {X Y X' Y' X'' Y'' : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}

/-- `AlgebraicGeometry.Space.pushforwardUniversalDerivationHom` written out. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.pushforwardUniversalDerivationHom_eq (f : X' ⟶ X) (p' : X' ⟶ Y') :
    Stacks.AlgebraicGeometry.Space.pushforwardUniversalDerivationHom B S hS f p' =
      Stacks.AlgebraicGeometry.Space.structureSharpSet B S hS f ≫
        (Stacks.AlgebraicGeometry.Space.smallEtaleDirectImage B S hS f).map (Stacks.AlgebraicGeometry.Space.universalDerivationHom B S hS p') := rfl

/-- **Stacks 04CX**, the characterizing property on underlying sheaves of sets: the universal
derivation followed by the transpose of `c_f` is `f♯` followed by the direct image of
`d_{X'/Y'}`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.universalDerivationHom_comp_homEquiv (f : X' ⟶ X) (p : X ⟶ Y) (p' : X' ⟶ Y')
    {c : (Stacks.AlgebraicGeometry.Space.modulePullback B S hS f).obj (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p) ⟶
      Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p'}
    (h : Stacks.AlgebraicGeometry.Space.IsSheafOfDifferentialsMap B S hS f p p' c) :
    Stacks.AlgebraicGeometry.Space.universalDerivationHom B S hS p ≫
        (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).map
          ((Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction B S hS f).homEquiv (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p)
            (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p') c) =
      Stacks.AlgebraicGeometry.Space.structureSharpSet B S hS f ≫
        (Stacks.AlgebraicGeometry.Space.smallEtaleDirectImage B S hS f).map (Stacks.AlgebraicGeometry.Space.universalDerivationHom B S hS p') :=
  Stacks.CategoryTheory.Sheaf.hom_ext_sections (fun U t ↦ h U t)

/-- The transpose of `c_g ∘ g^*c_f` for the outer square: the transpose of `c_f`, the direct
image of the transpose of `c_g`, and the comparison of direct images. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.homEquiv_comp_modulePullbackCompIso_inv_app (f : X' ⟶ X) (g : X'' ⟶ X') (p : X ⟶ Y)
    (p' : X' ⟶ Y') (p'' : X'' ⟶ Y'')
    (cf : (Stacks.AlgebraicGeometry.Space.modulePullback B S hS f).obj (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p) ⟶
      Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p')
    (cg : (Stacks.AlgebraicGeometry.Space.modulePullback B S hS g).obj (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p') ⟶
      Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p'') :
    (Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction B S hS (g ≫ f)).homEquiv
        (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p) (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p'')
        ((Stacks.AlgebraicGeometry.Space.modulePullbackCompIso B S hS g f).inv.app (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p) ≫
          (Stacks.AlgebraicGeometry.Space.modulePullback B S hS g).map cf ≫ cg) =
      (Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction B S hS f).homEquiv (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p)
          (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p') cf ≫
        (Stacks.AlgebraicGeometry.Space.modulePushforward B S hS f).map
          ((Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction B S hS g).homEquiv (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p')
            (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p'') cg) ≫
        (Stacks.CategoryTheory.Functor.compIsoCongr
          (Stacks.AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward B S hS g)
          (Stacks.AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward B S hS f)
          (Stacks.AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward B S hS (g ≫ f))
          (Stacks.AlgebraicGeometry.Space.pushforwardModulesCompAt B S hS g f)).hom.app
          (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p'') := by
  rw [Stacks.AlgebraicGeometry.Space.homEquiv_modulePullbackCompIso_inv_app_comp, Adjunction.homEquiv_naturality_left,
    Adjunction.homEquiv_naturality_right, Category.assoc,
    Stacks.AlgebraicGeometry.Space.modulePushforwardCompIso_hom_app_eq]

/-- The naturality of the geometric comparison of Stacks 03G2, part (3), at the universal
derivation. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU_comp_hom_naturality_universalDerivationHom (f : X' ⟶ X)
    (g : X'' ⟶ X') (p'' : X'' ⟶ Y'') :
    (Stacks.AlgebraicGeometry.Space.smallEtaleDirectImage B S hS f).map
        ((Stacks.AlgebraicGeometry.Space.smallEtaleDirectImage B S hS g).map (Stacks.AlgebraicGeometry.Space.universalDerivationHom B S hS p'')) ≫
        (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU_comp B S hS g f).hom.app
          ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X'')).obj
            (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p'')) =
      (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU_comp B S hS g f).hom.app (Stacks.AlgebraicGeometry.Space.structureSetSheaf B S hS X'') ≫
        (Stacks.AlgebraicGeometry.Space.smallEtaleDirectImage B S hS (g ≫ f)).map (Stacks.AlgebraicGeometry.Space.universalDerivationHom B S hS p'') :=
  (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU_comp B S hS g f).hom.naturality _

/-- An iterated direct image of modules followed by the comparison of direct images, on
underlying sheaves of sets: the three factors separately. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.moduleSheafFunctor_map_comp_modulePushforward_map (f : X' ⟶ X) (g : X'' ⟶ X')
    {M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property} {N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X'.obj X'.property}
    {P : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X''.obj X''.property} (a : M ⟶ (Stacks.AlgebraicGeometry.Space.modulePushforward B S hS f).obj N)
    (b : N ⟶ (Stacks.AlgebraicGeometry.Space.modulePushforward B S hS g).obj P) :
    (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).map
        (a ≫ (Stacks.AlgebraicGeometry.Space.modulePushforward B S hS f).map b ≫
          (Stacks.CategoryTheory.Functor.compIsoCongr
          (Stacks.AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward B S hS g)
          (Stacks.AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward B S hS f)
          (Stacks.AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward B S hS (g ≫ f))
          (Stacks.AlgebraicGeometry.Space.pushforwardModulesCompAt B S hS g f)).hom.app P) =
      (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).map a ≫
        (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).map
          ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS f).map b) ≫
        (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).map
          ((Stacks.CategoryTheory.Functor.compIsoCongr
          (Stacks.AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward B S hS g)
          (Stacks.AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward B S hS f)
          (Stacks.AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward B S hS (g ≫ f))
          (Stacks.AlgebraicGeometry.Space.pushforwardModulesCompAt B S hS g f)).hom.app P) :=
  ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).map_comp _ _).trans
    (Stacks.CategoryTheory.comp_congr_of_eq _
      ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).map_comp _ _))

/-- The direct image along `f` of the characterizing property of `c_g`, with the direct image
of the transpose written through the direct image of modules. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.smallEtaleDirectImage_map_universalDerivationHom_comp (f : X' ⟶ X) (g : X'' ⟶ X')
    (p' : X' ⟶ Y') (p'' : X'' ⟶ Y'')
    {cg : (Stacks.AlgebraicGeometry.Space.modulePullback B S hS g).obj (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p') ⟶
      Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p''}
    (hg : Stacks.AlgebraicGeometry.Space.IsSheafOfDifferentialsMap B S hS g p' p'' cg) :
    (Stacks.AlgebraicGeometry.Space.smallEtaleDirectImage B S hS f).map (Stacks.AlgebraicGeometry.Space.universalDerivationHom B S hS p') ≫
        (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).map
          ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS f).map
            ((Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction B S hS g).homEquiv (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p')
              (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p'') cg)) =
      (Stacks.AlgebraicGeometry.Space.smallEtaleDirectImage B S hS f).map (Stacks.AlgebraicGeometry.Space.structureSharpSet B S hS g) ≫
        (Stacks.AlgebraicGeometry.Space.smallEtaleDirectImage B S hS f).map
          ((Stacks.AlgebraicGeometry.Space.smallEtaleDirectImage B S hS g).map (Stacks.AlgebraicGeometry.Space.universalDerivationHom B S hS p'')) :=
  (Stacks.CategoryTheory.comp_congr_of_eq _
      (Stacks.AlgebraicGeometry.Space.moduleSheafFunctor_map_modulePushforward_map B S hS f _)).trans
    ((((Stacks.AlgebraicGeometry.Space.smallEtaleDirectImage B S hS f).map_comp _ _).symm.trans
        (congrArg (Stacks.AlgebraicGeometry.Space.smallEtaleDirectImage B S hS f).map
          (Stacks.AlgebraicGeometry.Space.universalDerivationHom_comp_homEquiv B S hS g p' p'' hg))).trans
      ((Stacks.AlgebraicGeometry.Space.smallEtaleDirectImage B S hS f).map_comp _ _))

/-- The transpose of `c_g ∘ g^*c_f`, composed with the universal derivation, written through
the transposes of `c_f` and `c_g`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.universalDerivationHom_comp_transpose_comp_aux (f : X' ⟶ X) (g : X'' ⟶ X') (p : X ⟶ Y)
    (p' : X' ⟶ Y') (p'' : X'' ⟶ Y'')
    {cf : (Stacks.AlgebraicGeometry.Space.modulePullback B S hS f).obj (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p) ⟶
      Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p'}
    {cg : (Stacks.AlgebraicGeometry.Space.modulePullback B S hS g).obj (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p') ⟶
      Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p''} :
    Stacks.AlgebraicGeometry.Space.universalDerivationHom B S hS p ≫
        (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).map
          ((Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction B S hS (g ≫ f)).homEquiv
            (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p) (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p'')
            ((Stacks.AlgebraicGeometry.Space.modulePullbackCompIso B S hS g f).inv.app (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p) ≫
              (Stacks.AlgebraicGeometry.Space.modulePullback B S hS g).map cf ≫ cg)) =
      Stacks.AlgebraicGeometry.Space.universalDerivationHom B S hS p ≫
      (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).map
          ((Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction B S hS f).homEquiv (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p)
          (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p') cf ≫
            (Stacks.AlgebraicGeometry.Space.modulePushforward B S hS f).map
              ((Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction B S hS g).homEquiv (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p')
            (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p'') cg) ≫
            (Stacks.CategoryTheory.Functor.compIsoCongr
            (Stacks.AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward B S hS g)
            (Stacks.AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward B S hS f)
            (Stacks.AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward B S hS (g ≫ f))
            (Stacks.AlgebraicGeometry.Space.pushforwardModulesCompAt B S hS g f)).hom.app
              (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p'')) :=
  Stacks.CategoryTheory.comp_congr_of_eq _
    (Stacks.AlgebraicGeometry.Space.moduleSheafFunctor_map_congr B S hS
      (Stacks.AlgebraicGeometry.Space.homEquiv_comp_modulePullbackCompIso_inv_app B S hS f g p p' p'' cf cg))

/-- The naturality of the geometric comparison of Stacks 03G2, part (3), with the comparison
replaced by the comparison of direct images of modules on underlying sheaves of sets. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU_comp_hom_naturality_universalDerivationHom' (f : X' ⟶ X)
    (g : X'' ⟶ X') (p'' : X'' ⟶ Y'') :
    (Stacks.AlgebraicGeometry.Space.smallEtaleDirectImage B S hS f).map
        ((Stacks.AlgebraicGeometry.Space.smallEtaleDirectImage B S hS g).map (Stacks.AlgebraicGeometry.Space.universalDerivationHom B S hS p'')) ≫
        (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).map
          ((Stacks.CategoryTheory.Functor.compIsoCongr
            (Stacks.AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward B S hS g)
            (Stacks.AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward B S hS f)
            (Stacks.AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward B S hS (g ≫ f))
            (Stacks.AlgebraicGeometry.Space.pushforwardModulesCompAt B S hS g f)).hom.app
            (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p'')) =
      (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU_comp B S hS g f).hom.app (Stacks.AlgebraicGeometry.Space.structureSetSheaf B S hS X'') ≫
        (Stacks.AlgebraicGeometry.Space.smallEtaleDirectImage B S hS (g ≫ f)).map (Stacks.AlgebraicGeometry.Space.universalDerivationHom B S hS p'') :=
  (Stacks.CategoryTheory.comp_congr_of_eq _
      (Stacks.AlgebraicGeometry.Space.moduleSheafFunctor_map_compIsoCongr_hom_app' B S hS g f
        (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p''))).trans
    (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU_comp_hom_naturality_universalDerivationHom B S hS f g p'')

/-- The first half of the substitution chain of Stacks 05Z7: the characterizing property of
`c_f`, then that of `c_g` along the direct image.  Read from the sheaves of sets, so that its
equation is typed at the direct images of sheaves of sets. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.universalDerivationHom_comp_transpose_comp_half₁ (f : X' ⟶ X) (g : X'' ⟶ X') (p : X ⟶ Y)
    (p' : X' ⟶ Y') (p'' : X'' ⟶ Y'')
    {cf : (Stacks.AlgebraicGeometry.Space.modulePullback B S hS f).obj (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p) ⟶
      Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p'}
    {cg : (Stacks.AlgebraicGeometry.Space.modulePullback B S hS g).obj (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p') ⟶
      Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p''}
    (hf : Stacks.AlgebraicGeometry.Space.IsSheafOfDifferentialsMap B S hS f p p' cf)
    (hg : Stacks.AlgebraicGeometry.Space.IsSheafOfDifferentialsMap B S hS g p' p'' cg) :
      Stacks.AlgebraicGeometry.Space.structureSharpSet B S hS f ≫
        (Stacks.AlgebraicGeometry.Space.smallEtaleDirectImage B S hS f).map (Stacks.AlgebraicGeometry.Space.structureSharpSet B S hS g) ≫
        (Stacks.AlgebraicGeometry.Space.smallEtaleDirectImage B S hS f).map
          ((Stacks.AlgebraicGeometry.Space.smallEtaleDirectImage B S hS g).map (Stacks.AlgebraicGeometry.Space.universalDerivationHom B S hS p'')) =
      Stacks.AlgebraicGeometry.Space.universalDerivationHom B S hS p ≫
        (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).map
          ((Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction B S hS f).homEquiv (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p)
            (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p') cf) ≫
        (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).map
          ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS f).map
            ((Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction B S hS g).homEquiv (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p')
              (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p'') cg)) :=
  (Stacks.CategoryTheory.comp_eq_of_factorizations₁
    (Stacks.AlgebraicGeometry.Space.universalDerivationHom_comp_homEquiv B S hS f p p' hf)
    (Stacks.AlgebraicGeometry.Space.smallEtaleDirectImage_map_universalDerivationHom_comp B S hS f g p' p'' hg)).symm

/-- The second half of the substitution chain of Stacks 05Z7: the naturality of the geometric
comparison of Stacks 03G2, part (3), then the composition law for the structure map. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.universalDerivationHom_comp_transpose_comp_half₂ (f : X' ⟶ X) (g : X'' ⟶ X')
    (p'' : X'' ⟶ Y'') :
    (Stacks.AlgebraicGeometry.Space.structureSharpSet B S hS f ≫
        (Stacks.AlgebraicGeometry.Space.smallEtaleDirectImage B S hS f).map (Stacks.AlgebraicGeometry.Space.structureSharpSet B S hS g) ≫
        (Stacks.AlgebraicGeometry.Space.smallEtaleDirectImage B S hS f).map
          ((Stacks.AlgebraicGeometry.Space.smallEtaleDirectImage B S hS g).map (Stacks.AlgebraicGeometry.Space.universalDerivationHom B S hS p''))) ≫
        (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).map
          ((Stacks.CategoryTheory.Functor.compIsoCongr
            (Stacks.AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward B S hS g)
            (Stacks.AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward B S hS f)
            (Stacks.AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward B S hS (g ≫ f))
            (Stacks.AlgebraicGeometry.Space.pushforwardModulesCompAt B S hS g f)).hom.app
            (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p'')) =
      Stacks.AlgebraicGeometry.Space.structureSharpSet B S hS (g ≫ f) ≫
        (Stacks.AlgebraicGeometry.Space.smallEtaleDirectImage B S hS (g ≫ f)).map
          (Stacks.AlgebraicGeometry.Space.universalDerivationHom B S hS p'') :=
  Stacks.CategoryTheory.comp_eq_of_factorizations₂
    (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU_comp_hom_naturality_universalDerivationHom' B S hS f g p'')
    (Stacks.AlgebraicGeometry.Space.structureSharpSet_comp B S hS g f)

/-- The transpose of `c_g ∘ g^*c_f` for the outer square, read on underlying sheaves of sets
and regrouped: the universal derivation, the transpose of `c_f`, the direct image of the
transpose of `c_g`, and then the comparison of direct images, all spelled with the underlying
sheaf of sets of a direct image *of modules*. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.universalDerivationHom_comp_transpose_comp_factored (f : X' ⟶ X) (g : X'' ⟶ X')
    (p : X ⟶ Y) (p' : X' ⟶ Y') (p'' : X'' ⟶ Y'')
    {cf : (Stacks.AlgebraicGeometry.Space.modulePullback B S hS f).obj (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p) ⟶
      Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p'}
    {cg : (Stacks.AlgebraicGeometry.Space.modulePullback B S hS g).obj (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p') ⟶
      Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p''} :
    Stacks.AlgebraicGeometry.Space.universalDerivationHom B S hS p ≫
        (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).map
          ((Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction B S hS (g ≫ f)).homEquiv
            (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p) (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p'')
            ((Stacks.AlgebraicGeometry.Space.modulePullbackCompIso B S hS g f).inv.app (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p) ≫
              (Stacks.AlgebraicGeometry.Space.modulePullback B S hS g).map cf ≫ cg)) =
      (Stacks.AlgebraicGeometry.Space.universalDerivationHom B S hS p ≫
          (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).map
            ((Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction B S hS f).homEquiv (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p)
              (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p') cf) ≫
          (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).map
            ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS f).map
              ((Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction B S hS g).homEquiv (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p')
                (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p'') cg))) ≫
        (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).map
          ((Stacks.CategoryTheory.Functor.compIsoCongr
            (Stacks.AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward B S hS g)
            (Stacks.AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward B S hS f)
            (Stacks.AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward B S hS (g ≫ f))
            (Stacks.AlgebraicGeometry.Space.pushforwardModulesCompAt B S hS g f)).hom.app
            (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p'')) :=
  (Stacks.AlgebraicGeometry.Space.universalDerivationHom_comp_transpose_comp_aux B S hS f g p p' p'').trans
    ((Stacks.CategoryTheory.comp_congr_of_eq _
        (Stacks.AlgebraicGeometry.Space.moduleSheafFunctor_map_comp_modulePushforward_map B S hS f g
          ((Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction B S hS f).homEquiv (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p)
            (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p') cf)
          ((Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction B S hS g).homEquiv (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p')
            (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p'') cg))).trans
      (Stacks.Root.CategoryTheory.comp_assoc₃ _ _ _ _))

/-- The first half of the substitution chain of Stacks 05Z7, read on a single local section
`t` over an étale chart `U` and composed with the comparison of direct images.  The two
spellings of the iterated direct image are identified here on *sections*, where the
identification is between two types, rather than between two sheaves of types. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.universalDerivationHom_comp_transpose_comp_half₁_sections (f : X' ⟶ X) (g : X'' ⟶ X')
    (p : X ⟶ Y) (p' : X' ⟶ Y') (p'' : X'' ⟶ Y'')
    {cf : (Stacks.AlgebraicGeometry.Space.modulePullback B S hS f).obj (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p) ⟶
      Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p'}
    {cg : (Stacks.AlgebraicGeometry.Space.modulePullback B S hS g).obj (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p') ⟶
      Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p''}
    (hf : Stacks.AlgebraicGeometry.Space.IsSheafOfDifferentialsMap B S hS f p p' cf)
    (hg : Stacks.AlgebraicGeometry.Space.IsSheafOfDifferentialsMap B S hS g p' p'' cg)
    (U : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)ᵒᵖ) (t : (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).obj.obj U) :
    (Stacks.CategoryTheory.Sheaf.sectionsFunctor (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj) U).map
        ((Stacks.AlgebraicGeometry.Space.universalDerivationHom B S hS p ≫
          (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).map
            ((Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction B S hS f).homEquiv (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p)
              (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p') cf) ≫
          (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).map
            ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS f).map
              ((Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction B S hS g).homEquiv (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p')
                (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p'') cg))) ≫
          (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).map
            ((Stacks.CategoryTheory.Functor.compIsoCongr
              (Stacks.AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward B S hS g)
              (Stacks.AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward B S hS f)
              (Stacks.AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward B S hS (g ≫ f))
              (Stacks.AlgebraicGeometry.Space.pushforwardModulesCompAt B S hS g f)).hom.app
              (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p''))) t =
      (Stacks.CategoryTheory.Sheaf.sectionsFunctor (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj) U).map
        ((Stacks.AlgebraicGeometry.Space.structureSharpSet B S hS f ≫
          (Stacks.AlgebraicGeometry.Space.smallEtaleDirectImage B S hS f).map (Stacks.AlgebraicGeometry.Space.structureSharpSet B S hS g) ≫
          (Stacks.AlgebraicGeometry.Space.smallEtaleDirectImage B S hS f).map
            ((Stacks.AlgebraicGeometry.Space.smallEtaleDirectImage B S hS g).map
              (Stacks.AlgebraicGeometry.Space.universalDerivationHom B S hS p''))) ≫
          (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).map
            ((Stacks.CategoryTheory.Functor.compIsoCongr
              (Stacks.AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward B S hS g)
              (Stacks.AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward B S hS f)
              (Stacks.AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward B S hS (g ≫ f))
              (Stacks.AlgebraicGeometry.Space.pushforwardModulesCompAt B S hS g f)).hom.app
              (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p''))) t :=
  congrArg
    ((Stacks.CategoryTheory.Sheaf.sectionsFunctor (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj) U).map
      ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).map
          ((Stacks.CategoryTheory.Functor.compIsoCongr
            (Stacks.AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward B S hS g)
            (Stacks.AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward B S hS f)
            (Stacks.AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward B S hS (g ≫ f))
            (Stacks.AlgebraicGeometry.Space.pushforwardModulesCompAt B S hS g f)).hom.app
            (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p''))))
    (Stacks.CategoryTheory.Sheaf.sections_congr
      (Stacks.AlgebraicGeometry.Space.universalDerivationHom_comp_transpose_comp_half₁ B S hS f g p p' p'' hf hg).symm U t)

/-- **Stacks 05Z7**, the characterization: for two stacked commutative squares, the composite
`c_g ∘ g^*c_f` of the comparison maps of the inner squares, read through the comparison
`(g ≫ f)^* ≅ g^*f^*` of inverse images of Stacks 03LU, has the characterizing property of
Stacks 04CX for the outer square. -/
@[stacks 05Z7 "the composite satisfies the characterization of `c_{g ≫ f}`"]
theorem _root_.Stacks.AlgebraicGeometry.Space.isSheafOfDifferentialsMap_comp (f : X' ⟶ X) (g : X'' ⟶ X') (p : X ⟶ Y) (p' : X' ⟶ Y')
    (p'' : X'' ⟶ Y'')
    {cf : (Stacks.AlgebraicGeometry.Space.modulePullback B S hS f).obj (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p) ⟶
      Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p'}
    {cg : (Stacks.AlgebraicGeometry.Space.modulePullback B S hS g).obj (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p') ⟶
      Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p''}
    (hf : Stacks.AlgebraicGeometry.Space.IsSheafOfDifferentialsMap B S hS f p p' cf)
    (hg : Stacks.AlgebraicGeometry.Space.IsSheafOfDifferentialsMap B S hS g p' p'' cg) :
    Stacks.AlgebraicGeometry.Space.IsSheafOfDifferentialsMap B S hS (g ≫ f) p p''
      ((Stacks.AlgebraicGeometry.Space.modulePullbackCompIso B S hS g f).inv.app (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p) ≫
        (Stacks.AlgebraicGeometry.Space.modulePullback B S hS g).map cf ≫ cg) :=
  fun U t ↦ (Stacks.CategoryTheory.Sheaf.sections_congr (Stacks.AlgebraicGeometry.Space.universalDerivationHom_comp_transpose_comp_factored
      B S hS f g p p' p'' (cf := cf) (cg := cg)) U t).trans
    ((Stacks.AlgebraicGeometry.Space.universalDerivationHom_comp_transpose_comp_half₁_sections B S hS f g p p' p'' hf hg U t).trans
      (Stacks.CategoryTheory.Sheaf.sections_congr
        (Stacks.AlgebraicGeometry.Space.universalDerivationHom_comp_transpose_comp_half₂ B S hS f g p'') U t))

/-- **Stacks 05Z7.**  The comparison maps of Stacks 04CX compose: for two stacked commutative
squares with top edges `g : X'' ⟶ X'` and `f : X' ⟶ X`, the comparison map of the outer square
is the comparison map of the inner right square pulled back along `g`, followed by the
comparison map of the inner left square, the two being composable through the comparison
`(g ≫ f)^* ≅ g^*f^*` of Stacks 03LU.  Each of the three comparison maps appears through its
characterizing property of Stacks 04CX, which determines it uniquely. -/
@[stacks 05Z7]
theorem _root_.Stacks.AlgebraicGeometry.Space.eq_comp_of_isSheafOfDifferentialsMap (f : X' ⟶ X) (g : X'' ⟶ X') (p : X ⟶ Y)
    (p' : X' ⟶ Y') (p'' : X'' ⟶ Y'')
    {c : (Stacks.AlgebraicGeometry.Space.modulePullback B S hS (g ≫ f)).obj (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p) ⟶
      Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p''}
    {cf : (Stacks.AlgebraicGeometry.Space.modulePullback B S hS f).obj (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p) ⟶
      Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p'}
    {cg : (Stacks.AlgebraicGeometry.Space.modulePullback B S hS g).obj (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p') ⟶
      Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p''}
    (hc : Stacks.AlgebraicGeometry.Space.IsSheafOfDifferentialsMap B S hS (g ≫ f) p p'' c)
    (hf : Stacks.AlgebraicGeometry.Space.IsSheafOfDifferentialsMap B S hS f p p' cf)
    (hg : Stacks.AlgebraicGeometry.Space.IsSheafOfDifferentialsMap B S hS g p' p'' cg) :
    c = (Stacks.AlgebraicGeometry.Space.modulePullbackCompIso B S hS g f).inv.app (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS p) ≫
      (Stacks.AlgebraicGeometry.Space.modulePullback B S hS g).map cf ≫ cg :=
  Stacks.AlgebraicGeometry.Space.eq_of_isSheafOfDifferentialsMap B S hS (g ≫ f) p p'' hc
    (Stacks.AlgebraicGeometry.Space.isSheafOfDifferentialsMap_comp B S hS f g p p' p'' hf hg)

end Differentials

end AlgebraicGeometry.Space

end
