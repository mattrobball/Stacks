module

public import StacksFrontier.AlgebraicGeometry.Duality.CompactlySupportedCohomology.LowerShriekCompositionPoints
public import StacksFrontier.AlgebraicGeometry.Duality.CompactlySupportedCohomology.LowerShriekCovarianceAgreement
public import StacksFrontier.AlgebraicGeometry.Duality.TwistedInverseImageFTS.OpenImmersionPrecomposition

/-!
# The first construction of the covariance map for an open, and its agreement with the third

In Situation [Stacks, Tag 0F42] let `f : X ⟶ Y` be a morphism of `FTS_S`, `i : U ⟶ X` an open
immersion and `g = f ∘ i`. The first construction of [Stacks, Tag 0G56] of the canonical map
`Rg_!(K|_U) ⟶ Rf_! K` is `Rf_!` applied to the map `Ri_!(K|_U) ⟶ K` of [Stacks, Tag 0G4Y] (for
`U ⊆ X ⊆ X`), through `Rg_! = Rf_! ∘ Ri_!` ([Stacks, Tag 0G55]). Here `Ri_!` is computed at the
compactification `X` of `U` over `X`, and the map `Ri_!(K|_U) ⟶ K` is the one which, under
`Hom(Ri_!(K|_U), L) = Hom_U(K|_U, i^! L) = Hom_U(K|_U, L|_U)` ([Stacks, Tag 0G51] and
`i^! = i^*`, [Stacks, Tag 0AU0]), is restriction `Hom_X(K, L) ⟶ Hom_U(K|_U, L|_U)`.

## Main definitions

* `CategoryTheory.ProSeq.mapConstEquiv`: morphisms into a constant pro-object, before and after a
  fully faithful functor.
* `Stacks.Duality.UpperShriekDuality.upperShriekStdOpenIso`: `i^! = Li^*` at the standard model.
* `AlgebraicGeometry.lowerShriekOpenImmersionCounit`: the map `Ri_!(K|_U) ⟶ K` of
  [Stacks, Tag 0G4Y].
* `AlgebraicGeometry.lowerShriekOpenImmersionMapOfComposition`: **[Stacks, Tag 0G56]**,
  construction (1).

## Main results

* `UpperShriekDuality.upperShriekStdOpenIso_hom_app_comp_upperShriekStdCompIso_hom_app`:
  `(f ∘ i)^! = i^! ∘ f^!` ([Stacks, Tag 0ATX]) and `i^! = Li^*` give `(f ∘ i)^! = Li^* ∘ f^!`.
* `AlgebraicGeometry.lowerShriekOpenImmersionMapOfComposition_eq_lowerShriekOpenImmersionMap`:
  **[Stacks, Tag 0G56]**, constructions (1) and (3) agree.
* `lowerShriekOpenImmersionMapOfComposition_eq_lowerShriekOpenImmersionMapOfCompactification`:
  **[Stacks, Tag 0G56]**, constructions (1) and (2) agree.

## References

* [Stacks Project, Tag 0G56](https://stacks.math.columbia.edu/tag/0G56)
* [Stacks Project, Tag 0G55](https://stacks.math.columbia.edu/tag/0G55)
* [Stacks Project, Tag 0G4Y](https://stacks.math.columbia.edu/tag/0G4Y)
-/

attribute [local instance] Stacks.AlgebraicGeometry.faithful_boundedCoherentToPlusCoh
attribute [local instance] Stacks.AlgebraicGeometry.full_boundedCoherentToPlusCoh

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `StacksFrontier.Homology.DerivedCategory.LocallySmall`):
-- `D(𝒪_X)` for a scheme.
attribute [local instance] Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

attribute [local instance] CategoryTheory.uliftCategory

universe v u

namespace CategoryTheory.ProSeq

attribute [local instance 10000] Stacks.CategoryTheory.Functor.hasLeftKanExtension_of_type
  Stacks.CategoryTheory.Functor.hasPointwiseLeftKanExtension_of_type

variable {𝒟 : Type v} [Category.{v} 𝒟] {𝒟' : Type v} [Category.{v} 𝒟'] (ι : 𝒟 ⥤ 𝒟') [ι.Full]
  [ι.Faithful]

/-- For `ι` fully faithful, morphisms `P ⟶ L` into a constant pro-object are the morphisms
`ι P ⟶ ι L`: the left Kan extension along `ι` restricts back to the functor extended. -/
def _root_.Stacks.CategoryTheory.ProSeq.mapConstEquiv (P : Stacks.CategoryTheory.ProSeq 𝒟) (L : 𝒟) :
    (P ⟶ Stacks.CategoryTheory.ProSeq.const.obj L) ≃ ((Stacks.CategoryTheory.ProSeq.map ι).obj P ⟶ Stacks.CategoryTheory.ProSeq.const.obj (ι.obj L)) :=
  have := Stacks.CategoryTheory.Functor.hasPointwiseLeftKanExtension_of_type ι P.points
  (Stacks.CategoryTheory.ProSeq.homConstEquiv P L).trans ((@asIso _ _ _ _ ((ι.lanUnit.app P.points).app L)
    (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit ι P.points
      (ι.obj L)).isIso_hom_app).toEquiv.trans (Stacks.CategoryTheory.ProSeq.homConstEquiv ((Stacks.CategoryTheory.ProSeq.map ι).obj P) (ι.obj L)).symm)

/-- `mapConstEquiv ι P L` sends `φ : P ⟶ const.obj L` to its image `mapConst ι φ` under `map ι`. -/
theorem _root_.Stacks.CategoryTheory.ProSeq.mapConstEquiv_apply (P : Stacks.CategoryTheory.ProSeq 𝒟) (L : 𝒟) (φ : P ⟶ Stacks.CategoryTheory.ProSeq.const.obj L) :
    Stacks.CategoryTheory.ProSeq.mapConstEquiv ι P L φ = Stacks.CategoryTheory.ProSeq.mapConst ι φ :=
  rfl

end CategoryTheory.ProSeq

namespace Stacks.Duality.UpperShriekDuality

open TwistedInverseImageDuality

/-- Three commutative squares pasted horizontally. -/
theorem natural_chase_three {𝒞 : Type*} [Category 𝒞] {A A' B B' D D' F F' : 𝒞} (g₀ : A ⟶ A')
    (u : A ⟶ B) (u' : A' ⟶ B') (gb : B ⟶ B') (p : B ⟶ D) (p' : B' ⟶ D') (gd : D ⟶ D')
    (q : D ⟶ F) (q' : D' ⟶ F') (gf : F ⟶ F') (h₁ : g₀ ≫ u' = u ≫ gb) (h₂ : gb ≫ p' = p ≫ gd)
    (h₃ : gd ≫ q' = q ≫ gf) : g₀ ≫ u' ≫ p' ≫ q' = (u ≫ p ≫ q) ≫ gf := by
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃, Category.assoc, Category.assoc]

variable {S : Scheme.{u}} [AlgebraicGeometry.IsNoetherian S] {U X : AlgebraicGeometry.FTS S} (i : U ⟶ X) [IsOpenImmersion i.left]

/-- **`i^! = Li^*` for an open immersion `i`** ([Stacks, Tag 0AU0]), at the compactification of
`i` by its target, at the standard model on `D^+_{Coh}`. -/
def upperShriekStdOpenIso :
    (plusCoh X.left).ι ⋙ pull i.left ≅ upperShriekStd i (openCompactification i) :=
  NatIso.ofComponents (fun N =>
      (pull i.left).mapIso ((comparison X.left).unitIso.app N.obj) ≪≫
        (pullModelConj i.left).symm.app ((comparison X.left).functor.obj N.obj) ≪≫
        (comparison U.left).inverse.mapIso
          ((ObjectProperty.ι _).mapIso
            ((upperShriekOpenIso i).symm.app ((plusCohToQCoh X.left).obj N))))
    (fun {N N'} g => by
      have h₁ := (comparison X.left).unitIso.hom.naturality g.hom
      have h₂ := (pullModelConj i.left).inv.naturality ((comparison X.left).functor.map g.hom)
      have h₃ := congrArg (fun t => (comparison U.left).inverse.map t.hom)
        ((upperShriekOpenIso i).inv.naturality ((plusCohToQCoh X.left).map g))
      dsimp only [Functor.comp_map, Functor.id_map] at h₁ h₂
      simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp] at h₃
      exact natural_chase_three _ _ _ _ _ _ _ _ _ _
        (((pull i.left).map_comp _ _).symm.trans (((pull i.left).congr_map h₁).trans
          ((pull i.left).map_comp _ _))) h₂ h₃)

/-- The component of `upperShriekStdOpenIso i` at `N` is the image under `pull i.left` of the unit
of `comparison X.left`, followed by the inverse of `pullModelConj i.left` and the image under the
inverse of `comparison U.left` of the inverse of `upperShriekOpenIso i`. -/
theorem upperShriekStdOpenIso_hom_app (N : (plusCoh X.left).FullSubcategory) :
    (upperShriekStdOpenIso i).hom.app N =
      (pull i.left).map ((comparison X.left).unitIso.hom.app N.obj) ≫
        (pullModelConj i.left).inv.app ((comparison X.left).functor.obj N.obj) ≫
        (comparison U.left).inverse.map
          ((upperShriekOpenIso i).inv.app ((plusCohToQCoh X.left).obj N)).hom :=
  rfl

/-- Inverting a composite of isomorphisms, with the inverses given as morphisms. -/
theorem inv_comp_inv_of_comp_eq {𝒞 : Type*} [Category 𝒞] {x y z : 𝒞} (a : x ⟶ y) (a' : y ⟶ x)
    (b : y ⟶ z) (b' : z ⟶ y) (c : x ⟶ z) (c' : z ⟶ x) (ha : a ≫ a' = 𝟙 _) (hb : b ≫ b' = 𝟙 _)
    (hc : c' ≫ c = 𝟙 _) (H : a ≫ b = c) : b' ≫ a' = c' := by
  subst H
  rw [← Category.id_comp (b' ≫ a'), ← hc, Category.assoc, Category.assoc, reassoc_of% hb, ha,
    Category.comp_id]

/-- Two composites `P₀ ⟶ P₅` agree, given a commutative square `a₃ ≫ a₄ = d₁ ≫ c₁`, the relation
`a₂ ≫ d₁ = e ≫ b₁` for a right inverse `e` of `a₁`, `c₁ ≫ a₅ = b₂` and `b₃ = 𝟙`. -/
theorem openComp_chase {𝒞 : Type*} [Category 𝒞] {P₀ P₁ P₂ P₃ P₄ P₅ Q₁ : 𝒞}
    (a₁ : P₀ ⟶ P₁) (a₂ : P₁ ⟶ P₂) (a₃ : P₂ ⟶ P₃) (a₄ : P₃ ⟶ P₄) (a₅ : P₄ ⟶ P₅) (b₁ : P₀ ⟶ Q₁)
    (b₂ : Q₁ ⟶ P₅) (b₃ : P₅ ⟶ P₅) (d₁ : P₂ ⟶ Q₁) (c₁ : Q₁ ⟶ P₄) (e : P₁ ⟶ P₀)
    (F₁ : a₃ ≫ a₄ = d₁ ≫ c₁) (F₂ : a₂ ≫ d₁ = e ≫ b₁) (F₃ : a₁ ≫ e = 𝟙 _)
    (F₄ : c₁ ≫ a₅ = b₂) (F₅ : b₃ = 𝟙 _) :
    (a₁ ≫ a₂ ≫ a₃) ≫ a₄ ≫ a₅ = b₁ ≫ b₂ ≫ b₃ := by
  subst F₄ F₅
  rw [Category.comp_id, Category.assoc, Category.assoc, reassoc_of% F₁, reassoc_of% F₂,
    reassoc_of% F₃]

variable {Y : AlgebraicGeometry.FTS S} (f : X ⟶ Y) (c : AlgebraicGeometry.CompactificationOf (Over.mk f.left))

/-- **`i^! = Li^*` turns `(f ∘ i)^! = i^! ∘ f^!` into `(f ∘ i)^! = Li^* ∘ f^!`** at the standard
model on `D^+_{Coh}`: [Stacks, Tag 0ATX] at the compactification of `i` by its target and the
compactification of `f ∘ i` restricted from one of `f`, followed by `i^! = Li^*`
([Stacks, Tag 0AU0]), is the identification `g^! = i^* ∘ f^!` of the construction of upper shriek
functors. -/
theorem upperShriekStdOpenIso_hom_app_comp_upperShriekStdCompIso_hom_app
    (L : (plusCoh Y.left).FullSubcategory) :
    (upperShriekStdOpenIso i).hom.app ((upperShriekStdPlusCoh f c).obj L) ≫
        (upperShriekStdCompIso i f (openCompactification i) c (c.precompOpen i.left)).hom.app L =
      (upperShriekStdPrecompOpenIso i f c (c.precompOpen i.left)).hom.app L := by
  have hC :
      (upperShriekStdCompIso i f (openCompactification i) c (c.precompOpen i.left)).hom.app L =
      (comparison U.left).inverse.map ((upperShriek i (openCompactification i)).map
        ((upperShriekStdPlusCohCompIso f c).hom.app L)).hom ≫
      (comparison U.left).inverse.map ((upperShriekCompIso i f (openCompactification i) c
        (c.precompOpen i.left)).inv.app ((plusCohToQCohPlus Y.left).obj L)).hom.hom := by
    simp only [upperShriekStdCompIso, upperShriekCompStdIso, Iso.trans_hom, NatTrans.comp_app,
      Functor.isoWhiskerRight_hom,
      Functor.whiskerRight_app, Functor.associator_inv_app,
      Iso.symm_hom, Category.id_comp, Functor.comp_map]
    exact congrArg (_ ≫ ·) (Category.id_comp _)
  have hP :
      (upperShriekStdPrecompOpenIso i f c (c.precompOpen i.left)).hom.app L =
      (pullModelConj i.left).inv.app ((upperShriek f c).obj ((plusCohToQCoh Y.left).obj L)).obj ≫
      (comparison U.left).inverse.map ((upperShriekPrecompOpenIso i f c).inv.app
        ((plusCohToQCoh Y.left).obj L)).hom ≫
      (upperShriekStdCompactificationIso (i ≫ f) (c.precompOpen i.left)
        (c.precompOpen i.left)).hom.app L := by
    simp [upperShriekStdPrecompOpenIso, upperShriekStdPullIso]
    rfl
  rw [upperShriekStdOpenIso_hom_app, hC, hP]
  set ε := (upperShriekStdPlusCohCompIso f c).hom.app L
  have F₁ := congrArg (fun t => (comparison U.left).inverse.map t.hom)
    ((upperShriekOpenIso i).inv.naturality ε)
  simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp] at F₁
  have F₂ := (pullModelConj i.left).inv.naturality ε.hom
  simp only [Functor.comp_map] at F₂
  have F₃ : (pull i.left).map ((comparison X.left).unitIso.hom.app
        ((upperShriekStdPlusCoh f c).obj L).obj) ≫
        (pull i.left).map ((comparison X.left).inverse.map ε.hom) = 𝟙 _ :=
    ((pull i.left).map_comp _ _).symm.trans
      ((congrArg (pull i.left).map ((comparison X.left).unit_inverse_comp _)).trans
        ((pull i.left).map_id _))
  have H : ((upperShriekCompIso i f (openCompactification i) c (c.precompOpen i.left)).hom.app
        ((plusCohToQCohPlus Y.left).obj L)).hom ≫
      (upperShriekOpenIso i).hom.app ((upperShriek f c).obj ((plusCohToQCoh Y.left).obj L)) =
      (upperShriekPrecompOpenIso i f c).hom.app ((plusCohToQCoh Y.left).obj L) :=
    upperShriekCompIso_precompOpen_hom_app i f c ((plusCohToQCohPlus Y.left).obj L)
  have H' : (upperShriekOpenIso i).inv.app
        ((upperShriek f c).obj ((plusCohToQCoh Y.left).obj L)) ≫
      ((upperShriekCompIso i f (openCompactification i) c (c.precompOpen i.left)).inv.app
        ((plusCohToQCohPlus Y.left).obj L)).hom =
      (upperShriekPrecompOpenIso i f c).inv.app ((plusCohToQCoh Y.left).obj L) := by
    refine inv_comp_inv_of_comp_eq _ _ _ _ _ _ ?_ (Iso.hom_inv_id_app _ _)
      (Iso.inv_hom_id_app _ _) H
    exact congrArg InducedCategory.Hom.hom ((upperShriekCompIso i f (openCompactification i) c
      (c.precompOpen i.left)).hom_inv_id_app ((plusCohToQCohPlus Y.left).obj L))
  have F₄ : (comparison U.left).inverse.map ((upperShriekOpenIso i).inv.app
        ((upperShriek f c).obj ((plusCohToQCoh Y.left).obj L))).hom ≫
      (comparison U.left).inverse.map ((upperShriekCompIso i f (openCompactification i) c
        (c.precompOpen i.left)).inv.app ((plusCohToQCohPlus Y.left).obj L)).hom.hom =
      (comparison U.left).inverse.map ((upperShriekPrecompOpenIso i f c).inv.app
        ((plusCohToQCoh Y.left).obj L)).hom :=
    ((comparison U.left).inverse.map_comp _ _).symm.trans
      (congrArg (fun t => (comparison U.left).inverse.map t.hom) H')
  exact openComp_chase _ _ _ _ _ _ _ _ _ _ _ F₁.symm F₂.symm F₃ F₄
    (upperShriekStdCompactificationIso_self_hom_app (i ≫ f) (c.precompOpen i.left) L)

end Stacks.Duality.UpperShriekDuality

namespace CategoryTheory

/-- For isomorphisms `A : P ≅ Q`, `C : Q ≅ R`, `D : S ≅ R` of functors to types, `A` after the
inverse of `A ≪≫ C ≪≫ D⁻¹` is `D` followed by the inverse of `C`, on elements. -/
theorem _root_.Stacks.CategoryTheory.Iso.trans_trans_symm_inv_comp_hom {𝒟 : Type*} [Category 𝒟] {P P' Q R S' : 𝒟}
    (A₁ : P ≅ P') (A₂ : P' ≅ Q) (C : Q ≅ R) (D : S' ≅ R) :
    ((A₁ ≪≫ A₂ ≪≫ C) ≪≫ D.symm).inv ≫ (A₁ ≪≫ A₂).hom = D.hom ≫ C.inv := by
  simp

/-- The inverse of the identification `Hom(A, F -) ≅ Hom(A, Q (P -))` induced by `e : P ⋙ Q ≅ F`,
restricted along `ι`, is composition with `e`. -/
theorem _root_.Stacks.CategoryTheory.isoWhiskerLeft_isoWhiskerRight_coyoneda_inv_app {𝒟 : Type*} [Category 𝒟] {𝒞p : Type*}
    [Category 𝒞p] {ℬ : Type*} [Category ℬ] {𝒜s : Type*} [Category.{v} 𝒜s] (ι : 𝒟 ⥤ 𝒞p)
    (P : 𝒞p ⥤ ℬ) (Q : ℬ ⥤ 𝒜s) (F : 𝒞p ⥤ 𝒜s) (e : P ⋙ Q ≅ F) (A : 𝒜s) (L : 𝒟)
    (z : A ⟶ Q.obj (P.obj (ι.obj L))) :
    (Functor.isoWhiskerLeft ι (Functor.isoWhiskerRight e.symm (coyoneda.obj (op A)) ≪≫
      Functor.associator P Q (coyoneda.obj (op A)))).inv.app L z = z ≫ e.hom.app (ι.obj L) :=
  rfl

end CategoryTheory

namespace AlgebraicGeometry

open Stacks.Duality Stacks.Duality.TwistedInverseImageDuality Stacks.Duality.UpperShriekDuality

attribute [local instance 10000] Stacks.CategoryTheory.Functor.hasLeftKanExtension_of_type
  Stacks.CategoryTheory.Functor.hasPointwiseLeftKanExtension_of_type
attribute [local instance] Stacks.Cohomology.ProjectionFormulaPerfect.hasSheafifyOpens
  Stacks.Cohomology.ProjectionFormulaPerfect.wEqualsLocallyBijectiveOpens
attribute [local instance] Stacks.AssociatedSheaf.abelianModulesRingSheaf

variable {S : Scheme.{u}} [IsNoetherian S] {U X Y : Stacks.AlgebraicGeometry.FTS S}

/-- **The map `Ri_!(K|_U) ⟶ K` of [Stacks, Tag 0G4Y]** for an open immersion `i : U ⟶ X` (the
opens `U ⊆ X ⊆ X`, with `R(id)_! K = K`), `Ri_!` computed at the compactification `X` of `U`
over `X`: the morphism which, under
`Hom(Ri_!(K|_U), L) = Hom_U(K|_U, i^! L) = Hom_U(K|_U, L|_U)` ([Stacks, Tag 0G51] for `i` and
`i^! = Li^*`, [Stacks, Tag 0AU0]), corresponds to the identity of `K|_U`; composing with it is
the restriction map `Hom_X(K, L) ⟶ Hom_U(K|_U, L|_U)` of the display of [Stacks, Tag 0G4Y]
(`AlgebraicGeometry.lowerShriekHomEquiv_mapConst_lowerShriekOpenImmersionCounit`), and by
[Stacks, Tag 0G2X] it is the only such morphism. -/
def _root_.Stacks.AlgebraicGeometry.lowerShriekOpenImmersionCounit (i : U ⟶ X) [IsOpenImmersion i.left]
    (K : Stacks.AlgebraicGeometry.BoundedCoherentDerived X.left) :
    (Stacks.AlgebraicGeometry.lowerShriek i (Stacks.Duality.openCompactification i)).obj
        ((Stacks.AlgebraicGeometry.restrictBoundedCoherentLift i.left).obj K) ⟶ Stacks.CategoryTheory.ProSeq.const.obj K :=
  (Stacks.CategoryTheory.ProSeq.mapConstEquiv (Stacks.AlgebraicGeometry.boundedCoherentToPlusCoh X.left) _ K).symm
    ((Stacks.AlgebraicGeometry.lowerShriekHomEquiv i (Stacks.Duality.openCompactification i) _
      ((Stacks.AlgebraicGeometry.boundedCoherentToPlusCoh X.left).obj K)).symm
      ((Stacks.AlgebraicGeometry.restrictBoundedCoherentPullIso i).inv.app K ≫
        (upperShriekStdOpenIso i).hom.app ((Stacks.AlgebraicGeometry.boundedCoherentToPlusCoh X.left).obj K)))

/-- **The display of [Stacks, Tag 0G4Y] for `U ⊆ X ⊆ X`**: under the bijection of
[Stacks, Tag 0G51] for `i` and `i^! = Li^*` ([Stacks, Tag 0AU0]), composing a morphism
`ψ : K ⟶ N` with the map `Ri_!(K|_U) ⟶ K` is the restriction `ψ|_U : K|_U ⟶ N|_U`. -/
theorem _root_.Stacks.AlgebraicGeometry.lowerShriekHomEquiv_mapConst_lowerShriekOpenImmersionCounit (i : U ⟶ X)
    [IsOpenImmersion i.left] (K : Stacks.AlgebraicGeometry.BoundedCoherentDerived X.left)
    {N : (plusCoh X.left).FullSubcategory} (ψ : (Stacks.AlgebraicGeometry.boundedCoherentToPlusCoh X.left).obj K ⟶ N) :
    Stacks.AlgebraicGeometry.lowerShriekHomEquiv i (Stacks.Duality.openCompactification i)
        ((Stacks.AlgebraicGeometry.restrictBoundedCoherentLift i.left).obj K) N
        (Stacks.CategoryTheory.ProSeq.mapConst (Stacks.AlgebraicGeometry.boundedCoherentToPlusCoh X.left) (Stacks.AlgebraicGeometry.lowerShriekOpenImmersionCounit i K) ≫
          Stacks.CategoryTheory.ProSeq.const.map ψ) =
      (Stacks.AlgebraicGeometry.restrictBoundedCoherentPullIso i).inv.app K ≫ (pull i.left).map ψ.hom ≫
        (upperShriekStdOpenIso i).hom.app N := by
  rw [Stacks.AlgebraicGeometry.lowerShriekHomEquiv_comp_const, ← Stacks.CategoryTheory.ProSeq.mapConstEquiv_apply, Stacks.AlgebraicGeometry.lowerShriekOpenImmersionCounit,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact (Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) ((upperShriekStdOpenIso i).hom.naturality ψ).symm)

/-- **The first construction of [Stacks, Tag 0G56], at `K`**: `Rf_!` applied to the map
`Ri_!(K|_U) ⟶ K` of [Stacks, Tag 0G4Y] (`AlgebraicGeometry.lowerShriekOpenImmersionCounit`), as
the morphism `Rf_! Ri_!(K|_U) ⟶ Rf_! K` of `CategoryTheory.ProSeq.bindConstMap`, preceded by
`Rg_! = Rf_! ∘ Ri_!` ([Stacks, Tag 0G55], `AlgebraicGeometry.lowerShriekCompIso`), for any
compactification `cU` of `g = f ∘ i`. -/
def _root_.Stacks.AlgebraicGeometry.lowerShriekOpenImmersionCompMap (f : X ⟶ Y) (c : Stacks.AlgebraicGeometry.CompactificationOf (Over.mk f.left))
    (i : U ⟶ X) [IsOpenImmersion i.left] (cU : Stacks.AlgebraicGeometry.CompactificationOf (Over.mk (i ≫ f).left))
    (K : Stacks.AlgebraicGeometry.BoundedCoherentDerived X.left) :
    (Stacks.AlgebraicGeometry.lowerShriek (i ≫ f) cU).obj ((Stacks.AlgebraicGeometry.restrictBoundedCoherentLift i.left).obj K) ⟶
      (Stacks.AlgebraicGeometry.lowerShriek f c).obj K :=
  (Stacks.AlgebraicGeometry.lowerShriekCompIso i f (Stacks.Duality.openCompactification i) c cU _).inv ≫
    Stacks.CategoryTheory.ProSeq.bindConstMap (Stacks.AlgebraicGeometry.lowerShriek f c) (Stacks.AlgebraicGeometry.lowerShriekOpenImmersionCounit i K)

variable {Z : Stacks.AlgebraicGeometry.FTS S} in
/-- The inverse of the isomorphism of [Stacks, Tag 0G55] on functors of points, followed by the
identification `Hom(R(g ∘ f)_! K, L) = Hom_X(K, (g ∘ f)^! L)` of [Stacks, Tag 0G51], is the
identification `Hom(Rg_! Rf_! K, L) = Hom_X(K, f^! g^! L)` followed by `f^! g^! = (g ∘ f)^!`. -/
theorem _root_.Stacks.AlgebraicGeometry.lowerShriekCompIso_inv_unop_hom_comp_lowerShriekPointsFunctorIsoStd_hom_app (f : X ⟶ Y)
    (g : Y ⟶ Z) (cf : Stacks.AlgebraicGeometry.CompactificationOf (Over.mk f.left))
    (cg : Stacks.AlgebraicGeometry.CompactificationOf (Over.mk g.left))
    (cfg : Stacks.AlgebraicGeometry.CompactificationOf (Over.mk (f ≫ g).left)) (K : Stacks.AlgebraicGeometry.BoundedCoherentDerived X.left) :
    (Stacks.AlgebraicGeometry.lowerShriekCompIso f g cf cg cfg K).inv.unop.hom ≫
        (Stacks.AlgebraicGeometry.lowerShriekPointsFunctorIsoStd (f ≫ g) cfg).hom.app (op K) =
      (Stacks.AlgebraicGeometry.lowerShriekCompPointsUpperShriekIso f g cf cg K).hom ≫
        (Functor.isoWhiskerLeft (Stacks.AlgebraicGeometry.boundedCoherentToPlusCoh Z.left)
          (Functor.isoWhiskerRight (upperShriekStdCompIso f g cf cg cfg).symm
            (coyoneda.obj (op ((Stacks.AlgebraicGeometry.boundedCoherentDerived X.left).ι.obj K))) ≪≫
            Functor.associator _ _ _)).inv :=
  Stacks.CategoryTheory.Iso.trans_trans_symm_inv_comp_hom
    ((Stacks.CategoryTheory.ProSeq.pointsFunctorIsoMap (Stacks.AlgebraicGeometry.boundedCoherentToPlusCoh Z.left)
      (Stacks.AlgebraicGeometry.lowerShriek (f ≫ g) cfg)).app (op K))
    (Functor.isoWhiskerLeft (Stacks.AlgebraicGeometry.boundedCoherentToPlusCoh Z.left)
      (Stacks.CategoryTheory.ProSeq.pointsIsoHomConst _ ≪≫ (Stacks.AlgebraicGeometry.lowerShriekHomIso (f ≫ g) cfg).app (op K)))
    (Functor.isoWhiskerLeft (Stacks.AlgebraicGeometry.boundedCoherentToPlusCoh Z.left)
      (Functor.isoWhiskerRight (upperShriekStdCompIso f g cf cg cfg).symm
        (coyoneda.obj (op ((Stacks.AlgebraicGeometry.boundedCoherentDerived X.left).ι.obj K))) ≪≫ Functor.associator _ _ _))
    (Stacks.AlgebraicGeometry.lowerShriekCompPointsUpperShriekIso f g cf cg K)

/-- On functors of points, the first construction of [Stacks, Tag 0G56] at any compactification
`cU` of `g = f ∘ i` is the identification of the proof of [Stacks, Tag 0G55] applied to the image
of the point under `Rf_!` of `Ri_!(K|_U) ⟶ K`, followed by `i^! f^! = g^!`. -/
theorem _root_.Stacks.AlgebraicGeometry.lowerShriekPointsFunctorIsoStd_hom_app_app_lowerShriekOpenImmersionCompMap_of (f : X ⟶ Y)
    (c : Stacks.AlgebraicGeometry.CompactificationOf (Over.mk f.left)) (i : U ⟶ X) [IsOpenImmersion i.left]
    (cU : Stacks.AlgebraicGeometry.CompactificationOf (Over.mk (i ≫ f).left)) (K : Stacks.AlgebraicGeometry.BoundedCoherentDerived X.left)
    (L : Stacks.AlgebraicGeometry.BoundedCoherentDerived Y.left) (x : ((Stacks.AlgebraicGeometry.lowerShriek f c).obj K).points.obj L) :
    ((Stacks.AlgebraicGeometry.lowerShriekPointsFunctorIsoStd (i ≫ f) cU).hom.app
        (op ((Stacks.AlgebraicGeometry.restrictBoundedCoherentLift i.left).obj K))).app L
        ((Stacks.AlgebraicGeometry.lowerShriekOpenImmersionCompMap f c i cU K).unop.hom.app L x) =
      (Stacks.AlgebraicGeometry.lowerShriekCompPointsUpperShriekIso i f (Stacks.Duality.openCompactification i) c
          ((Stacks.AlgebraicGeometry.restrictBoundedCoherentLift i.left).obj K)).hom.app L
          ((Stacks.CategoryTheory.ProSeq.bindConstMap (Stacks.AlgebraicGeometry.lowerShriek f c) (Stacks.AlgebraicGeometry.lowerShriekOpenImmersionCounit i K)).unop.hom.app
            L x) ≫
        (upperShriekStdCompIso i f (Stacks.Duality.openCompactification i) c cU).hom.app
          ((Stacks.AlgebraicGeometry.boundedCoherentToPlusCoh Y.left).obj L) := by
  have h₁ : (Stacks.AlgebraicGeometry.lowerShriekOpenImmersionCompMap f c i cU K).unop.hom ≫
      (Stacks.AlgebraicGeometry.lowerShriekPointsFunctorIsoStd (i ≫ f) cU).hom.app
        (op ((Stacks.AlgebraicGeometry.restrictBoundedCoherentLift i.left).obj K)) =
      (Stacks.CategoryTheory.ProSeq.bindConstMap (Stacks.AlgebraicGeometry.lowerShriek f c) (Stacks.AlgebraicGeometry.lowerShriekOpenImmersionCounit i K)).unop.hom ≫
        (Stacks.AlgebraicGeometry.lowerShriekCompPointsUpperShriekIso i f (Stacks.Duality.openCompactification i) c
          ((Stacks.AlgebraicGeometry.restrictBoundedCoherentLift i.left).obj K)).hom ≫
        (Functor.isoWhiskerLeft (Stacks.AlgebraicGeometry.boundedCoherentToPlusCoh Y.left)
          (Functor.isoWhiskerRight
            (upperShriekStdCompIso i f (Stacks.Duality.openCompactification i) c cU).symm
            (coyoneda.obj (op ((Stacks.AlgebraicGeometry.boundedCoherentDerived U.left).ι.obj
              ((Stacks.AlgebraicGeometry.restrictBoundedCoherentLift i.left).obj K)))) ≪≫ Functor.associator _ _ _)).inv :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (Stacks.AlgebraicGeometry.lowerShriekCompIso_inv_unop_hom_comp_lowerShriekPointsFunctorIsoStd_hom_app i f
        (Stacks.Duality.openCompactification i) c cU ((Stacks.AlgebraicGeometry.restrictBoundedCoherentLift i.left).obj K)))
  have h₂ := ConcreteCategory.congr_hom (congr_app h₁ L) x
  exact h₂.trans
    ((NatTrans.comp_app_apply _ _ _ x).trans ((NatTrans.comp_app_apply _ _ _ _).trans
      (Stacks.CategoryTheory.isoWhiskerLeft_isoWhiskerRight_coyoneda_inv_app _ _ _ _
        (upperShriekStdCompIso i f (Stacks.Duality.openCompactification i) c cU) _ L _)))

/-- On functors of points, the first construction of [Stacks, Tag 0G56] is restriction
`Hom_X(K, f^! L) ⟶ Hom_U(K|_U, g^! L)`, under the identifications of [Stacks, Tag 0G51]. -/
theorem _root_.Stacks.AlgebraicGeometry.lowerShriekPointsFunctorIsoStd_hom_app_app_lowerShriekOpenImmersionCompMap (f : X ⟶ Y)
    (c : Stacks.AlgebraicGeometry.CompactificationOf (Over.mk f.left)) (i : U ⟶ X) [IsOpenImmersion i.left]
    (K : Stacks.AlgebraicGeometry.BoundedCoherentDerived X.left) (L : Stacks.AlgebraicGeometry.BoundedCoherentDerived Y.left)
    (x : ((Stacks.AlgebraicGeometry.lowerShriek f c).obj K).points.obj L) :
    ((Stacks.AlgebraicGeometry.lowerShriekPointsFunctorIsoStd (i ≫ f) (c.precompOpen i.left)).hom.app
        (op ((Stacks.AlgebraicGeometry.restrictBoundedCoherentLift i.left).obj K))).app L
        ((Stacks.AlgebraicGeometry.lowerShriekOpenImmersionCompMap f c i (c.precompOpen i.left) K).unop.hom.app L x) =
      (Stacks.AlgebraicGeometry.restrictBoundedCoherentPullIso i).inv.app K ≫
        (pull i.left).map (((Stacks.AlgebraicGeometry.lowerShriekPointsFunctorIsoStd f c).hom.app (op K)).app L x) ≫
        (upperShriekStdPrecompOpenIso i f c (c.precompOpen i.left)).hom.app
          ((Stacks.AlgebraicGeometry.boundedCoherentToPlusCoh Y.left).obj L) := by
  refine (Stacks.AlgebraicGeometry.lowerShriekPointsFunctorIsoStd_hom_app_app_lowerShriekOpenImmersionCompMap_of f c i
    (c.precompOpen i.left) K L x).trans ?_
  rw [Stacks.AlgebraicGeometry.lowerShriekCompPointsUpperShriekIso_hom_app_bindConstMap,
    Stacks.AlgebraicGeometry.lowerShriekHomEquiv_mapConst_lowerShriekOpenImmersionCounit, Category.assoc, Category.assoc]
  exact congrArg (fun t => _ ≫ _ ≫ t)
    (upperShriekStdOpenIso_hom_app_comp_upperShriekStdCompIso_hom_app i f c _)

/-- The first construction of [Stacks, Tag 0G56] at `K` is the third
(`AlgebraicGeometry.lowerShriekOpenImmersionMap`), with `Rg_!` computed at the compactification
of `g = f ∘ i` restricted from that of `f`. -/
theorem _root_.Stacks.AlgebraicGeometry.lowerShriekOpenImmersionCompMap_eq_lowerShriekOpenImmersionMap_app (f : X ⟶ Y)
    (c : Stacks.AlgebraicGeometry.CompactificationOf (Over.mk f.left)) (i : U ⟶ X) [IsOpenImmersion i.left]
    (K : Stacks.AlgebraicGeometry.BoundedCoherentDerived X.left) :
    Stacks.AlgebraicGeometry.lowerShriekOpenImmersionCompMap f c i (c.precompOpen i.left) K =
      (Stacks.AlgebraicGeometry.lowerShriekOpenImmersionMap f c i (c.precompOpen i.left)).app K := by
  rw [← Stacks.AlgebraicGeometry.lowerShriekOpenImmersionMapOfCompactification_eq_lowerShriekOpenImmersionMap]
  apply Quiver.Hom.unop_inj
  apply ObjectProperty.hom_ext
  ext L x
  apply ((((Stacks.AlgebraicGeometry.lowerShriekPointsFunctorIsoStd (i ≫ f) (c.precompOpen i.left)).app
    (op ((Stacks.AlgebraicGeometry.restrictBoundedCoherentLift i.left).obj K))).app L).toEquiv).injective
  exact (Stacks.AlgebraicGeometry.lowerShriekPointsFunctorIsoStd_hom_app_app_lowerShriekOpenImmersionCompMap
    f c i K L x).trans
    (Stacks.AlgebraicGeometry.lowerShriekPointsFunctorIsoStd_hom_app_app_lowerShriekOpenImmersionMapOfCompactification
      f c i K L x).symm

/-- In Situation [Stacks, Tag 0F42] let `f : X ⟶ Y` be a morphism of `FTS_S`, `i : U ⟶ X` an
open immersion and `g = f ∘ i`. The canonical map `Rg_!(K|_U) ⟶ Rf_! K`, functorial in `K` in
`D^b_{Coh}(𝒪_X)`, obtained from `Rg_! = Rf_! ∘ Ri_!` ([Stacks, Tag 0G55]) and `Rf_!` applied to the
map `Ri_!(K|_U) ⟶ K` of [Stacks, Tag 0G4Y] (`AlgebraicGeometry.lowerShriekOpenImmersionCompMap`),
with `Ri_!` computed at the compactification `X` of `U` over `X` and `Rg_!` at the
compactification restricted from the compactification `c` of `f`. -/
@[stacks 0G56 "construction (1): Rf_! applied to the map Ri_!(K|_U) ⟶ K of Tag 0G4Y, through \
Rg_! = Rf_! ∘ Ri_! of Tag 0G55, functorial in K"]
def _root_.Stacks.AlgebraicGeometry.lowerShriekOpenImmersionMapOfComposition (f : X ⟶ Y) (c : Stacks.AlgebraicGeometry.CompactificationOf (Over.mk f.left))
    (i : U ⟶ X) [IsOpenImmersion i.left] :
    Stacks.AlgebraicGeometry.restrictBoundedCoherentLift i.left ⋙ Stacks.AlgebraicGeometry.lowerShriek (i ≫ f) (c.precompOpen i.left) ⟶
      Stacks.AlgebraicGeometry.lowerShriek f c where
  app K := Stacks.AlgebraicGeometry.lowerShriekOpenImmersionCompMap f c i (c.precompOpen i.left) K
  naturality {K K'} k := by
    rw [Stacks.AlgebraicGeometry.lowerShriekOpenImmersionCompMap_eq_lowerShriekOpenImmersionMap_app,
      Stacks.AlgebraicGeometry.lowerShriekOpenImmersionCompMap_eq_lowerShriekOpenImmersionMap_app]
    exact (Stacks.AlgebraicGeometry.lowerShriekOpenImmersionMap f c i (c.precompOpen i.left)).naturality k

/-- `Rf_!` applied to the map `Ri_!(K|_U) ⟶ K` of [Stacks, Tag 0G4Y] through `Rg_! = Rf_! ∘ Ri_!`
is the map induced by
`Hom(Rf_! K, L) = Hom_X(K, f^! L) ⟶ Hom_U(K|_U, g^! L) = Hom(Rg_!(K|_U), L)`. -/
@[stacks 0G56 "constructions (1) and (3) give the same arrow"]
theorem _root_.Stacks.AlgebraicGeometry.lowerShriekOpenImmersionMapOfComposition_eq_lowerShriekOpenImmersionMap (f : X ⟶ Y)
    (c : Stacks.AlgebraicGeometry.CompactificationOf (Over.mk f.left)) (i : U ⟶ X) [IsOpenImmersion i.left] :
    Stacks.AlgebraicGeometry.lowerShriekOpenImmersionMapOfComposition f c i =
      Stacks.AlgebraicGeometry.lowerShriekOpenImmersionMap f c i (c.precompOpen i.left) :=
  NatTrans.ext (funext fun K => Stacks.AlgebraicGeometry.lowerShriekOpenImmersionCompMap_eq_lowerShriekOpenImmersionMap_app
    f c i K)

/-- `Rf_!` applied to the map `Ri_!(K|_U) ⟶ K` of [Stacks, Tag 0G4Y] through `Rg_! = Rf_! ∘ Ri_!`
is `Rf̄_*` applied to the map `Rj'_!(K|_U) ⟶ Rj_! K` of [Stacks, Tag 0G4Y], for the
compactification `j : X ⟶ X̄`. -/
@[stacks 0G56 "constructions (1) and (2) give the same arrow"]
theorem _root_.Stacks.AlgebraicGeometry.lowerShriekOpenImmersionMapOfComposition_eq_lowerShriekOpenImmersionMapOfCompactification
    (f : X ⟶ Y) (c : Stacks.AlgebraicGeometry.CompactificationOf (Over.mk f.left)) (i : U ⟶ X) [IsOpenImmersion i.left] :
    Stacks.AlgebraicGeometry.lowerShriekOpenImmersionMapOfComposition f c i =
      Stacks.AlgebraicGeometry.lowerShriekOpenImmersionMapOfCompactification f c i :=
  (Stacks.AlgebraicGeometry.lowerShriekOpenImmersionMapOfComposition_eq_lowerShriekOpenImmersionMap f c i).trans
    (Stacks.AlgebraicGeometry.lowerShriekOpenImmersionMapOfCompactification_eq_lowerShriekOpenImmersionMap f c i).symm

end AlgebraicGeometry

end
