module

public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleChartLocalizedTopos
public import StacksCore.Tactic.StacksAttribute

/-!
# The morphism of small étale topoi of a morphism of étale scheme charts

Let `S` be a scheme and let
```
  U --g--> V
  |        |
  p        q
  v        v
  X --f--> Y
```
be a commutative diagram of algebraic spaces over `S` with `p` and `q` étale and `U`, `V`
schemes. Stacks 04M5 asserts that, via the identifications of Stacks 04M1 of the small étale
ringed topoi of `U` and `V` with the localizations of those of `X` at `h_U` and of `Y` at `h_V`,
the morphism of small étale ringed topoi `(g_small, g♯)` is 2-isomorphic to the morphism
`(f_{small,s}, f_s♯)` that Stacks 04J8 builds from `(f_small, f♯)` and the map
`s : h_U ⟶ f_small⁻¹h_V` corresponding to `g`.

## Main definitions

* `AlgebraicGeometry.Space.chartSquareTwoIso`: the 2-isomorphism `f_small ∘ p_small ≅ q_small ∘
  g_small` of the commutative square, from the composition law of Stacks 03G8.
* `AlgebraicGeometry.Space.chartRelocalizationSheafMap`: the map `s : h_U ⟶ f_small⁻¹h_V`
  corresponding to `g`.

## Main results

* `AlgebraicGeometry.Space.chartRelocalizedTwoIso`: **Stacks 04M5.**
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The 2-isomorphism of the morphisms of small étale ringed topoi of two equal morphisms of
algebraic spaces. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHomEqTwoIso {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} {a b : X ⟶ Y}
    (h : a = b) :
    Stacks.AlgebraicGeometry.RingedToposHom.TwoIso.{u, u + 1, u, u, u + 1, u} (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS a)
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS b) := by
  subst h
  exact Stacks.AlgebraicGeometry.RingedToposHom.TwoIso.refl (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS a)

variable {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (f : X ⟶ Y) (U : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)
  (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj) (g : Stacks.AlgebraicGeometry.Space.chartSpace B S hS X U ⟶ Stacks.AlgebraicGeometry.Space.chartSpace B S hS Y V)
  (hg : g ≫ Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Y V = Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X U ≫ f)

/-- **The commutative square of charts, on small étale ringed topoi.** The composites
`f_small ∘ p_small` and `q_small ∘ g_small` are 2-isomorphic, by the composition law of
Stacks 03G8 and the commutativity `p ≫ f = g ≫ q`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.chartSquareTwoIso :
    Stacks.AlgebraicGeometry.RingedToposHom.TwoIso.{u, u + 1, u, u, u + 1, u}
      (Stacks.AlgebraicGeometry.RingedToposHom.comp.{u, u + 1, u, u, u + 1, u, u, u + 1, u}
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f)
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X U)))
      (Stacks.AlgebraicGeometry.RingedToposHom.comp.{u, u + 1, u, u, u + 1, u, u, u + 1, u}
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Y V))
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS g)) :=
  (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom_compTwoIso B S hS (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X U) f).trans
    ((Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHomEqTwoIso B S hS hg.symm).trans
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom_compTwoIso B S hS g (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Y V)).symm)

/-- The tautological section of `h_V` on the small étale site of `V`, pulled back along `g` and
carried through the commutative square of charts to a section of `p_small⁻¹ f_small⁻¹ h_V`, read on
the site of elements of `h_U` through the identification of Stacks 04M1. This is the section of
`f_small⁻¹h_V` over `U` that `g` determines. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.chartRelocalizationSection :
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS g).toToposHom.inverseImage.obj
        ((Stacks.AlgebraicGeometry.Space.chartLocalizationHom B S hS Y V).toToposHom.inverseImage.obj
          (Stacks.CategoryTheory.Stacks.Topos.Localized.terminalFiber (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS Y.obj)
            (Stacks.AlgebraicGeometry.Space.chartSheaf B S hS Y V))) ⟶
      (Stacks.AlgebraicGeometry.Space.chartLocalizationHom B S hS X U).toToposHom.inverseImage.obj
        (((Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS X).sheafLocalizationMorphism
          (Stacks.AlgebraicGeometry.Space.chartSheaf B S hS X U)).toToposHom.inverseImage.obj
            ((Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).toToposHom.inverseImage.obj
              (Stacks.AlgebraicGeometry.Space.chartSheaf B S hS Y V))) :=
  (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS g).toToposHom.inverseImage.map
      ((Stacks.AlgebraicGeometry.Space.chartLocalizationHom B S hS Y V).toToposHom.inverseImage.map
          (Stacks.AlgebraicGeometry.RingedSite.tautologicalSection (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y)
            (Stacks.AlgebraicGeometry.Space.chartSheaf B S hS Y V)) ≫
        (Stacks.AlgebraicGeometry.Space.chartLocalizationInverseImageIso B S hS Y V).inv.app (Stacks.AlgebraicGeometry.Space.chartSheaf B S hS Y V)) ≫
    (Stacks.AlgebraicGeometry.Space.chartSquareTwoIso B S hS f U V g hg).inverseImageIso.hom.app (Stacks.AlgebraicGeometry.Space.chartSheaf B S hS Y V) ≫
    (Stacks.AlgebraicGeometry.Space.chartLocalizationInverseImageIso B S hS X U).hom.app
      ((Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).toToposHom.inverseImage.obj (Stacks.AlgebraicGeometry.Space.chartSheaf B S hS Y V))

/-- **The map `s : h_U ⟶ f_small⁻¹h_V` corresponding to `g`.** By the Yoneda lemma for the site
of elements of `h_U` (Stacks 0791) and the identification of Stacks 04M1, a map
`h_U ⟶ f_small⁻¹h_V` is a section of `f_small⁻¹h_V` over the chart `U`; this is the one
`AlgebraicGeometry.Space.chartRelocalizationSection` that `g` determines. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.chartRelocalizationSheafMap :
    Stacks.AlgebraicGeometry.Space.chartSheaf B S hS X U ⟶
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).toToposHom.inverseImage.obj (Stacks.AlgebraicGeometry.Space.chartSheaf B S hS Y V) :=
  (Stacks.CategoryTheory.Stacks.Topos.Localized.homEquivFiberSheaf (Stacks.AlgebraicGeometry.Space.chartSheaf B S hS X U).obj
      (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj) (Stacks.AlgebraicGeometry.Space.chartSheaf B S hS X U).property
      (Over.mk (𝟙 (Stacks.AlgebraicGeometry.Space.chartSheaf B S hS X U)))
      ((Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).toToposHom.inverseImage.obj
        (Stacks.AlgebraicGeometry.Space.chartSheaf B S hS Y V))).symm
    ((Stacks.AlgebraicGeometry.Space.chartLocalizationHom_fullyFaithful B S hS X U).preimage
      ((((Stacks.AlgebraicGeometry.RingedSite.isTerminalTautologicalSource (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y)
          (Stacks.AlgebraicGeometry.Space.chartSheaf B S hS Y V)).isTerminalObj
          ((Stacks.AlgebraicGeometry.RingedToposHom.comp (Stacks.AlgebraicGeometry.Space.chartLocalizationHom B S hS Y V)
            (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS g)).toToposHom.inverseImage)).from _) ≫
        Stacks.AlgebraicGeometry.Space.chartRelocalizationSection B S hS f U V g hg))

/-- **The defining property of `s`.** Pulled back along the identification of Stacks 04M1, the
section `τ ≫ j_U⁻¹(s)` of `j_U⁻¹ f_small⁻¹ h_V` is the section that `g` determines. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartRelocalizationSheafMap_spec :
    (Stacks.AlgebraicGeometry.Space.chartLocalizationHom B S hS X U).toToposHom.inverseImage.map
        (Stacks.AlgebraicGeometry.RingedSite.tautologicalSection (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS X) (Stacks.AlgebraicGeometry.Space.chartSheaf B S hS X U) ≫
          ((Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS X).sheafLocalizationMorphism
            (Stacks.AlgebraicGeometry.Space.chartSheaf B S hS X U)).toToposHom.inverseImage.map
              (Stacks.AlgebraicGeometry.Space.chartRelocalizationSheafMap B S hS f U V g hg)) =
      (((Stacks.AlgebraicGeometry.RingedSite.isTerminalTautologicalSource (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y)
          (Stacks.AlgebraicGeometry.Space.chartSheaf B S hS Y V)).isTerminalObj
          ((Stacks.AlgebraicGeometry.RingedToposHom.comp (Stacks.AlgebraicGeometry.Space.chartLocalizationHom B S hS Y V)
            (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS g)).toToposHom.inverseImage)).from _) ≫
        Stacks.AlgebraicGeometry.Space.chartRelocalizationSection B S hS f U V g hg := by
  have h := (Stacks.CategoryTheory.Stacks.Topos.Localized.homEquivFiberSheaf (Stacks.AlgebraicGeometry.Space.chartSheaf B S hS X U).obj
      (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj) (Stacks.AlgebraicGeometry.Space.chartSheaf B S hS X U).property
      (Over.mk (𝟙 (Stacks.AlgebraicGeometry.Space.chartSheaf B S hS X U)))
      ((Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).toToposHom.inverseImage.obj
        (Stacks.AlgebraicGeometry.Space.chartSheaf B S hS Y V))).apply_symm_apply
    ((Stacks.AlgebraicGeometry.Space.chartLocalizationHom_fullyFaithful B S hS X U).preimage
      ((((Stacks.AlgebraicGeometry.RingedSite.isTerminalTautologicalSource (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y)
          (Stacks.AlgebraicGeometry.Space.chartSheaf B S hS Y V)).isTerminalObj
          ((Stacks.AlgebraicGeometry.RingedToposHom.comp (Stacks.AlgebraicGeometry.Space.chartLocalizationHom B S hS Y V)
            (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS g)).toToposHom.inverseImage)).from _) ≫
        Stacks.AlgebraicGeometry.Space.chartRelocalizationSection B S hS f U V g hg))
  rw [Stacks.CategoryTheory.Stacks.Topos.Localized.homEquivFiberSheaf_apply] at h
  exact (congrArg (Stacks.AlgebraicGeometry.Space.chartLocalizationHom B S hS X U).toToposHom.inverseImage.map h).trans
    ((Stacks.AlgebraicGeometry.Space.chartLocalizationHom_fullyFaithful B S hS X U).map_preimage _)

local notation "𝒰" => Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X U)
local notation "𝒱" => Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS Y V)
local notation "𝒳" => Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS X
local notation "𝒴" => Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y
local notation "𝒳ᵤ" => Stacks.AlgebraicGeometry.RingedSite.localizedRingedTopos (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS X)
  (Stacks.AlgebraicGeometry.Space.chartSheaf B S hS X U)
local notation "𝒴ᵥ" => Stacks.AlgebraicGeometry.RingedSite.localizedRingedTopos (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y)
  (Stacks.AlgebraicGeometry.Space.chartSheaf B S hS Y V)

/-- The morphism of ringed topoi `(f_{small,s}, f_s♯) ∘ ι_U` from the small étale ringed topos of
`U` to the localization of the small étale ringed topos of `Y` at `h_V`: the identification of
Stacks 04M1 at `U` followed by the relocalized morphism of Stacks 04J8. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.Space.chartRelocalizedHom : Stacks.AlgebraicGeometry.RingedToposHom 𝒰 𝒴ᵥ :=
  Stacks.AlgebraicGeometry.RingedToposHom.comp (X := 𝒰) (Y := 𝒳ᵤ) (Z := 𝒴ᵥ)
    ((Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).relocalized
      (Stacks.AlgebraicGeometry.Space.chartRelocalizationSheafMap B S hS f U V g hg))
    (Stacks.AlgebraicGeometry.Space.chartLocalizationHom B S hS X U)

/-- The morphism of ringed topoi `ι_V ∘ (g_small, g♯)` from the small étale ringed topos of `U` to
the localization of the small étale ringed topos of `Y` at `h_V`: the morphism of small étale
ringed topoi of `g` followed by the identification of Stacks 04M1 at `V`. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.Space.chartMorphismHom : Stacks.AlgebraicGeometry.RingedToposHom 𝒰 𝒴ᵥ :=
  Stacks.AlgebraicGeometry.RingedToposHom.comp (X := 𝒰) (Y := 𝒱) (Z := 𝒴ᵥ) (Stacks.AlgebraicGeometry.Space.chartLocalizationHom B S hS Y V)
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS g)

/-- The 2-isomorphism of the two composites with the localization morphism `j_{h_V}`: the square of
Stacks 04J8 for `f_s`, the identifications of Stacks 04M1 lying over `X` and over `Y`, and the
commutative square of charts. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.chartRelocalizationLocalizationTwoIso :
    Stacks.AlgebraicGeometry.RingedToposHom.TwoIso (A := 𝒰) (B := 𝒴)
      (Stacks.AlgebraicGeometry.RingedToposHom.comp (X := 𝒰) (Y := 𝒴ᵥ) (Z := 𝒴)
        (Stacks.AlgebraicGeometry.RingedSite.sheafLocalizationMorphism 𝒴 (Stacks.AlgebraicGeometry.Space.chartSheaf B S hS Y V))
        (Stacks.AlgebraicGeometry.Space.chartRelocalizedHom B S hS f U V g hg))
      (Stacks.AlgebraicGeometry.RingedToposHom.comp (X := 𝒰) (Y := 𝒴ᵥ) (Z := 𝒴)
        (Stacks.AlgebraicGeometry.RingedSite.sheafLocalizationMorphism 𝒴 (Stacks.AlgebraicGeometry.Space.chartSheaf B S hS Y V))
        (Stacks.AlgebraicGeometry.Space.chartMorphismHom B S hS U V g)) :=
  (Stacks.AlgebraicGeometry.RingedToposHom.TwoIso.associator (A := 𝒰) (B := 𝒳ᵤ) (C := 𝒴ᵥ) (D := 𝒴)
    (Stacks.AlgebraicGeometry.Space.chartLocalizationHom B S hS X U)
    ((Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).relocalized
      (Stacks.AlgebraicGeometry.Space.chartRelocalizationSheafMap B S hS f U V g hg))
    (Stacks.AlgebraicGeometry.RingedSite.sheafLocalizationMorphism 𝒴 (Stacks.AlgebraicGeometry.Space.chartSheaf B S hS Y V))).trans <|
  (Stacks.AlgebraicGeometry.RingedToposHom.TwoIso.whiskerLeft (A := 𝒰) (B := 𝒳ᵤ) (C := 𝒴)
    (Stacks.AlgebraicGeometry.Space.chartLocalizationHom B S hS X U)
    ((Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).relocalizedRingedSquare
      (Stacks.AlgebraicGeometry.Space.chartRelocalizationSheafMap B S hS f U V g hg))).trans <|
  (Stacks.AlgebraicGeometry.RingedToposHom.TwoIso.associator (A := 𝒰) (B := 𝒳ᵤ) (C := 𝒳) (D := 𝒴)
    (Stacks.AlgebraicGeometry.Space.chartLocalizationHom B S hS X U)
    (Stacks.AlgebraicGeometry.RingedSite.sheafLocalizationMorphism 𝒳 (Stacks.AlgebraicGeometry.Space.chartSheaf B S hS X U))
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f)).symm.trans <|
  (Stacks.AlgebraicGeometry.RingedToposHom.TwoIso.whiskerRight (A := 𝒰) (B := 𝒳) (C := 𝒴)
    (Stacks.AlgebraicGeometry.Space.chartLocalizationTwoIso B S hS X U) (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f)).trans <|
  (Stacks.AlgebraicGeometry.Space.chartSquareTwoIso B S hS f U V g hg).trans <|
  (Stacks.AlgebraicGeometry.RingedToposHom.TwoIso.whiskerLeft (A := 𝒰) (B := 𝒱) (C := 𝒴)
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS g)
    (Stacks.AlgebraicGeometry.Space.chartLocalizationTwoIso B S hS Y V).symm).trans <|
  (Stacks.AlgebraicGeometry.RingedToposHom.TwoIso.associator (A := 𝒰) (B := 𝒱) (C := 𝒴ᵥ) (D := 𝒴)
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS g) (Stacks.AlgebraicGeometry.Space.chartLocalizationHom B S hS Y V)
    (Stacks.AlgebraicGeometry.RingedSite.sheafLocalizationMorphism 𝒴 (Stacks.AlgebraicGeometry.Space.chartSheaf B S hS Y V))).symm

attribute [local implicit_reducible] Stacks.AlgebraicGeometry.RingedToposHom.comp Stacks.MorphismOfTopoi.comp

/-- The component at `h_V` of the conjugate of `chartRelocalizationLocalizationTwoIso`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartRelocalizationLocalizationTwoIso_inverseImageIso_hom_app :
    (Stacks.AlgebraicGeometry.Space.chartRelocalizationLocalizationTwoIso B S hS f U V g hg).inverseImageIso.hom.app
        (Stacks.AlgebraicGeometry.Space.chartSheaf B S hS Y V) =
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS g).toToposHom.inverseImage.map
          ((Stacks.AlgebraicGeometry.Space.chartLocalizationInverseImageIso B S hS Y V).inv.app (Stacks.AlgebraicGeometry.Space.chartSheaf B S hS Y V)) ≫
        (Stacks.AlgebraicGeometry.Space.chartSquareTwoIso B S hS f U V g hg).inverseImageIso.hom.app (Stacks.AlgebraicGeometry.Space.chartSheaf B S hS Y V) ≫
        (Stacks.AlgebraicGeometry.Space.chartLocalizationInverseImageIso B S hS X U).hom.app
          ((Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).toToposHom.inverseImage.obj
            (Stacks.AlgebraicGeometry.Space.chartSheaf B S hS Y V)) ≫
        (Stacks.AlgebraicGeometry.Space.chartLocalizationHom B S hS X U).toToposHom.inverseImage.map
          ((Stacks.AlgebraicGeometry.RingedSite.relocalizationMorphismOfTopoi 𝒳
            (Stacks.AlgebraicGeometry.Space.chartRelocalizationSheafMap B S hS f U V g hg)).inverseImage.map
            (((Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).inverseImageCompLocalizationIso
              (Stacks.AlgebraicGeometry.Space.chartSheaf B S hS Y V)).hom.app (Stacks.AlgebraicGeometry.Space.chartSheaf B S hS Y V))) := by
  simp only [Stacks.AlgebraicGeometry.Space.chartRelocalizationLocalizationTwoIso, Stacks.AlgebraicGeometry.RingedToposHom.TwoIso.inverseImageIso_trans,
    Stacks.AlgebraicGeometry.RingedToposHom.TwoIso.inverseImageIso_symm, Stacks.AlgebraicGeometry.RingedToposHom.TwoIso.inverseImageIso_associator,
    Stacks.AlgebraicGeometry.RingedToposHom.TwoIso.inverseImageIso_whiskerLeft,
    Stacks.AlgebraicGeometry.RingedToposHom.TwoIso.inverseImageIso_whiskerRight, Stacks.AlgebraicGeometry.Space.chartLocalizationTwoIso,
    Stacks.AlgebraicGeometry.RingedSite.compSheafLocalizationMorphismTwoIsoOfInverseImageIso_inverseImageIso,
    Stacks.AlgebraicGeometry.RingedToposHom.relocalizedRingedSquare, Stacks.AlgebraicGeometry.RingedToposHom.TwoIso.inverseImageIso_ofInverseImageIso]
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Stacks.AlgebraicGeometry.RingedToposHom.relocalizedInverseImageSquare_hom_app]
  exact (Category.comp_id _).trans ((congrArg (· ≫ _) ((Category.comp_id _).trans
    (congrArg (· ≫ _) (congrArg (· ≫ _) (Category.id_comp _))))).trans
    (by simp only [Category.assoc]; rfl))

/-- The tautological section pulled back along `ι_V ∘ g_small`, followed by the comparisons of the
commutative square of charts, is the section
`AlgebraicGeometry.Space.chartRelocalizationSection`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartMorphismHom_map_tautologicalSection_comp :
    (Stacks.AlgebraicGeometry.Space.chartMorphismHom B S hS U V g).toToposHom.inverseImage.map
        (Stacks.AlgebraicGeometry.RingedSite.tautologicalSection 𝒴 (Stacks.AlgebraicGeometry.Space.chartSheaf B S hS Y V)) ≫
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS g).toToposHom.inverseImage.map
          ((Stacks.AlgebraicGeometry.Space.chartLocalizationInverseImageIso B S hS Y V).inv.app (Stacks.AlgebraicGeometry.Space.chartSheaf B S hS Y V)) ≫
        (Stacks.AlgebraicGeometry.Space.chartSquareTwoIso B S hS f U V g hg).inverseImageIso.hom.app (Stacks.AlgebraicGeometry.Space.chartSheaf B S hS Y V) ≫
          (Stacks.AlgebraicGeometry.Space.chartLocalizationInverseImageIso B S hS X U).hom.app
            ((Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).toToposHom.inverseImage.obj
              (Stacks.AlgebraicGeometry.Space.chartSheaf B S hS Y V)) =
      Stacks.AlgebraicGeometry.Space.chartRelocalizationSection B S hS f U V g hg := by
  rw [Stacks.AlgebraicGeometry.Space.chartRelocalizationSection, Functor.map_comp, Category.assoc]
  rfl

/-- A composite through a terminal object `T` of maps `T ⟶ P ⟶ Q ⟶ T` may be dropped, in the
bracketing in which it occurs below. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.terminal_reassoc {𝒞 : Type*} [Category* 𝒞] {T P Q A₁ A₂ A₃ A₄ A₅ : 𝒞}
    (hT : IsTerminal T) (x : T ⟶ P) (y : P ⟶ Q) (z : Q ⟶ T) (h₁ : T ⟶ A₁) (h₂ : A₁ ⟶ A₂)
    (h₃ : A₂ ⟶ A₃) (h₄ : A₃ ⟶ A₄) (e : A₄ ⟶ A₅) :
    h₁ ≫ h₂ ≫ h₃ ≫ h₄ ≫ e = x ≫ (y ≫ z ≫ h₁ ≫ h₂ ≫ h₃ ≫ h₄) ≫ e := by
  have hxyz : x ≫ y ≫ z = 𝟙 T := hT.hom_ext _ _
  simp only [Category.assoc, reassoc_of% hxyz]

/-- **The 2-isomorphism over the localization carries the tautological section.** This is where
the choice of `s` enters: Stacks 04IF's localized morphism and Stacks 04J4's relocalization pull
the tautological section of `h_V` back to `τ_U ≫ j_U⁻¹(s)`, and `s` was defined so that this is
the section that `g` determines. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartRelocalization_carriesTautologicalSection :
    Stacks.AlgebraicGeometry.RingedSite.CarriesTautologicalSection (Stacks.AlgebraicGeometry.Space.chartRelocalizedHom B S hS f U V g hg)
      (Stacks.AlgebraicGeometry.Space.chartMorphismHom B S hS U V g)
      (Stacks.AlgebraicGeometry.Space.chartRelocalizationLocalizationTwoIso B S hS f U V g hg) := by
  unfold Stacks.AlgebraicGeometry.RingedSite.CarriesTautologicalSection
  rw [Stacks.AlgebraicGeometry.Space.chartRelocalizationLocalizationTwoIso_inverseImageIso_hom_app]
  have spec := Stacks.AlgebraicGeometry.Space.chartRelocalizationSheafMap_spec B S hS f U V g hg
  have hR := congrArg (Stacks.AlgebraicGeometry.Space.chartLocalizationHom B S hS X U).toToposHom.inverseImage.map
    (Stacks.AlgebraicGeometry.RingedToposHom.relocalized_map_tautologicalSection (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f)
      (Stacks.AlgebraicGeometry.Space.chartRelocalizationSheafMap B S hS f U V g hg))
  replace hR := hR.trans (((Stacks.AlgebraicGeometry.Space.chartLocalizationHom B S hS X U).toToposHom.inverseImage.map_comp _
    _).trans (congrArg (· ≫ _) (((Stacks.AlgebraicGeometry.Space.chartLocalizationHom B S hS X U).toToposHom.inverseImage.map_comp
      _ _).trans (congrArg (_ ≫ ·) (spec.trans (congrArg (_ ≫ ·)
        (Stacks.AlgebraicGeometry.Space.chartMorphismHom_map_tautologicalSection_comp B S hS f U V g hg).symm))))))
  refine Eq.trans ?_ (congrArg (_ ≫ ·) hR).symm
  exact Stacks.AlgebraicGeometry.Space.terminal_reassoc
    ((Stacks.AlgebraicGeometry.RingedSite.isTerminalTautologicalSource 𝒴 (Stacks.AlgebraicGeometry.Space.chartSheaf B S hS Y V)).isTerminalObj
    (Stacks.AlgebraicGeometry.Space.chartMorphismHom B S hS U V g).toToposHom.inverseImage) _ _ _ _ _ _ _ _

/-- **Stacks 04M5.** Let `f : X ⟶ Y` be a morphism of algebraic spaces over `S`, let `U ⟶ X` and
`V ⟶ Y` be étale morphisms from schemes (objects of the small étale sites of `X` and `Y`) and let
`g : U ⟶ V` be a morphism of schemes with `q ∘ g = f ∘ p`. Via the identifications of Stacks 04M1
of the small étale ringed topoi of `U` and `V` with the localizations of those of `X` at `h_U` and
of `Y` at `h_V` (`AlgebraicGeometry.Space.chartLocalizationHom`, an equivalence of topoi), the
morphism of small étale ringed topoi `(g_small, g♯)` is 2-isomorphic to the morphism
`(f_{small,s}, f_s♯)` of Stacks 04J8 built from `(f_small, f♯)` and the map
`s : h_U ⟶ f_small⁻¹h_V` corresponding to `g`
(`AlgebraicGeometry.Space.chartRelocalizationSheafMap`). -/
@[stacks 04M5 "via the identifications of 04M1 at U and V, the morphism (g_small, g^sharp) is
  2-isomorphic to the morphism (f_{small,s}, f_s^sharp) of 04J8 for the map s : h_U -> f^{-1}h_V
  corresponding to g"]
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.chartRelocalizedTwoIso :
    Stacks.AlgebraicGeometry.RingedToposHom.TwoIso (A := 𝒰) (B := 𝒴ᵥ) (Stacks.AlgebraicGeometry.Space.chartRelocalizedHom B S hS f U V g hg)
      (Stacks.AlgebraicGeometry.Space.chartMorphismHom B S hS U V g) :=
  Stacks.AlgebraicGeometry.RingedSite.sheafLocalizationTwoIso
    (Stacks.AlgebraicGeometry.Space.chartRelocalization_carriesTautologicalSection B S hS f U V g hg)

end AlgebraicGeometry.Space

end
