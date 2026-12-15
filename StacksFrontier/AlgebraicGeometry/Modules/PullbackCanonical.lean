module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Canonical comparisons between pullbacks of modules along equal morphisms

For morphisms of schemes `k₁ k₂ : Z ⟶ Y`, a natural transformation
`α : pullback k₂ ⟶ pullback k₁` between the pullback functors of sheaves of modules is
**canonical** when its conjugate `pushforward k₁ ⟶ pushforward k₂` (under the adjunctions
`pullback ⊣ pushforward`) acts on every module by a restriction map of its sections. Since the
morphisms between two opens of `Z` form a subsingleton, two canonical natural transformations
with the same source and target are equal (`AlgebraicGeometry.Scheme.Modules.IsCanonical.ext`).

The class of canonical transformations contains the identities and the comparisons
`pullbackCongr` along equalities of morphisms, and is closed under composition and under
transport along the comparison isomorphisms `pullbackComp` after whiskering with a further
pullback on either side. This turns every coherence question about composites of
`pullbackComp`, `pullbackCongr` and their whiskerings — the coherence of the pseudofunctor of
modules on schemes — into a membership check.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.IsRestrictionMap`: a natural transformation between
  pushforwards acting by restriction of sections.
* `AlgebraicGeometry.Scheme.Modules.IsCanonical`: the left-adjoint form.

## Main results

* `AlgebraicGeometry.Scheme.Modules.IsCanonical.ext`: uniqueness.
* `AlgebraicGeometry.Scheme.Modules.isCanonical_comp`, `isCanonical_id`,
  `isCanonical_pullbackCongr`, `isCanonical_whiskerRight`, `isCanonical_whiskerLeft`: closure.
-/

namespace Stacks
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Scheme.Modules
open scoped _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme _root_.AlgebraicGeometry.Scheme.Modules

variable {Z Y : AlgebraicGeometry.Scheme.{u}}

/-- The conjugate of `pullbackComp`: its `hom` is conjugate to the inverse of `pushforwardComp`. -/
lemma conjugateEquiv_pullbackComp_hom {X Y Z : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    conjugateEquiv (AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g))
      ((AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction g).comp (AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction f))
      (AlgebraicGeometry.Scheme.Modules.pullbackComp f g).hom = (AlgebraicGeometry.Scheme.Modules.pushforwardComp f g).inv := by
  rw [← cancel_mono (AlgebraicGeometry.Scheme.Modules.pushforwardComp f g).hom, ← AlgebraicGeometry.Scheme.Modules.conjugateEquiv_pullbackComp_inv,
    conjugateEquiv_comp, Iso.inv_hom_id, conjugateEquiv_id]
  rw [AlgebraicGeometry.Scheme.Modules.conjugateEquiv_pullbackComp_inv]
  exact (AlgebraicGeometry.Scheme.Modules.pushforwardComp f g).inv_hom_id.symm

/-- A natural transformation between two pushforward functors **acts by restriction of
sections**: on every module and every open its component is a restriction map. -/
def IsRestrictionMap {a b : Z ⟶ Y} (τ : AlgebraicGeometry.Scheme.Modules.pushforward a ⟶ AlgebraicGeometry.Scheme.Modules.pushforward b) : Prop :=
  ∀ (M : Z.Modules) (U : Y.Opens), ∃ i : b ⁻¹ᵁ U ⟶ a ⁻¹ᵁ U,
    (τ.app M).app U = M.presheaf.map i.op

/-- **Two natural transformations between pushforwards acting by restriction of sections are
equal**, because the morphisms between two opens form a subsingleton. -/
lemma IsRestrictionMap.ext {a b : Z ⟶ Y} {τ τ' : AlgebraicGeometry.Scheme.Modules.pushforward a ⟶ AlgebraicGeometry.Scheme.Modules.pushforward b}
    (h : IsRestrictionMap τ) (h' : IsRestrictionMap τ') : τ = τ' := by
  ext M U
  obtain ⟨i, hi⟩ := h M U
  obtain ⟨i', hi'⟩ := h' M U
  rw [hi, hi', Subsingleton.elim i i']

/-- A natural transformation `pullback k₂ ⟶ pullback k₁` is **canonical** when its conjugate
`pushforward k₁ ⟶ pushforward k₂` acts by restriction of sections. -/
def IsCanonical {k₁ k₂ : Z ⟶ Y} (α : AlgebraicGeometry.Scheme.Modules.pullback k₂ ⟶ AlgebraicGeometry.Scheme.Modules.pullback k₁) : Prop :=
  IsRestrictionMap (conjugateEquiv (AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction k₁)
    (AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction k₂) α)

/-- **Two canonical natural transformations with the same source and target are equal.** -/
lemma IsCanonical.ext {k₁ k₂ : Z ⟶ Y} {α β : AlgebraicGeometry.Scheme.Modules.pullback k₂ ⟶ AlgebraicGeometry.Scheme.Modules.pullback k₁}
    (hα : IsCanonical α) (hβ : IsCanonical β) : α = β :=
  (conjugateEquiv _ _).injective (IsRestrictionMap.ext hα hβ)

/-- The identity is canonical. -/
lemma isCanonical_id (k : Z ⟶ Y) : IsCanonical (𝟙 (AlgebraicGeometry.Scheme.Modules.pullback k)) := by
  intro M U
  refine ⟨𝟙 _, ?_⟩
  rw [conjugateEquiv_id]
  simp

/-- **Canonical transformations compose.** -/
lemma isCanonical_comp {k₁ k₂ k₃ : Z ⟶ Y} {α : AlgebraicGeometry.Scheme.Modules.pullback k₃ ⟶ AlgebraicGeometry.Scheme.Modules.pullback k₂}
    {β : AlgebraicGeometry.Scheme.Modules.pullback k₂ ⟶ AlgebraicGeometry.Scheme.Modules.pullback k₁} (hα : IsCanonical α) (hβ : IsCanonical β) :
    IsCanonical (α ≫ β) := by
  intro M U
  obtain ⟨i, hi⟩ := hα M U
  obtain ⟨j, hj⟩ := hβ M U
  refine ⟨i ≫ j, ?_⟩
  have key : conjugateEquiv (AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction k₁) (AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction k₃)
      (α ≫ β) = conjugateEquiv (AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction k₁)
        (AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction k₂) β ≫ conjugateEquiv (AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction k₂)
        (AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction k₃) α :=
    (conjugateEquiv_comp _ _ _ β α).symm
  rw [key, NatTrans.comp_app, AlgebraicGeometry.Scheme.Modules.Hom.comp_app, hj, hi, op_comp, Functor.map_comp]
  rfl

/-- **The comparison along an equality of morphisms is canonical.** -/
lemma isCanonical_pullbackCongr {k₁ k₂ : Z ⟶ Y} (h : k₂ = k₁) :
    IsCanonical (AlgebraicGeometry.Scheme.Modules.pullbackCongr h).hom := by
  subst h
  exact isCanonical_id _

/-- The inverse comparison along an equality of morphisms is canonical. -/
lemma isCanonical_pullbackCongr_inv {k₁ k₂ : Z ⟶ Y} (h : k₁ = k₂) :
    IsCanonical (AlgebraicGeometry.Scheme.Modules.pullbackCongr h).inv :=
  isCanonical_pullbackCongr h.symm

/-- **Whiskering on the right by a pullback, transported along `pullbackComp`, preserves
canonicity.** -/
lemma isCanonical_whiskerRight {T : AlgebraicGeometry.Scheme.{u}} {k₁ k₂ : Z ⟶ Y} {α : AlgebraicGeometry.Scheme.Modules.pullback k₂ ⟶ AlgebraicGeometry.Scheme.Modules.pullback k₁}
    (hα : IsCanonical α) (v : T ⟶ Z) :
    IsCanonical ((AlgebraicGeometry.Scheme.Modules.pullbackComp v k₂).inv ≫ Functor.whiskerRight α (AlgebraicGeometry.Scheme.Modules.pullback v) ≫
      (AlgebraicGeometry.Scheme.Modules.pullbackComp v k₁).hom) := by
  intro M U
  obtain ⟨i, hi⟩ := hα ((AlgebraicGeometry.Scheme.Modules.pushforward v).obj M) U
  refine ⟨(TopologicalSpace.Opens.map v.base).map i, ?_⟩
  have key : conjugateEquiv (AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction (v ≫ k₁))
      (AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction (v ≫ k₂))
      ((AlgebraicGeometry.Scheme.Modules.pullbackComp v k₂).inv ≫ Functor.whiskerRight α (AlgebraicGeometry.Scheme.Modules.pullback v) ≫
        (AlgebraicGeometry.Scheme.Modules.pullbackComp v k₁).hom) =
      (AlgebraicGeometry.Scheme.Modules.pushforwardComp v k₁).inv ≫
        Functor.whiskerLeft (AlgebraicGeometry.Scheme.Modules.pushforward v) (conjugateEquiv (AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction k₁)
          (AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction k₂) α) ≫ (AlgebraicGeometry.Scheme.Modules.pushforwardComp v k₂).hom := by
    rw [← conjugateEquiv_comp _ ((AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction k₂).comp
      (AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction v)),
      ← conjugateEquiv_comp _ ((AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction k₁).comp
        (AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction v)),
      conjugateEquiv_pullbackComp_hom, conjugateEquiv_whiskerRight,
      AlgebraicGeometry.Scheme.Modules.conjugateEquiv_pullbackComp_inv, Category.assoc]
  rw [key]
  simp only [NatTrans.comp_app, AlgebraicGeometry.Scheme.Modules.Hom.comp_app, Functor.whiskerLeft_app,
    AlgebraicGeometry.Scheme.Modules.pushforwardComp_inv_app_app, AlgebraicGeometry.Scheme.Modules.pushforwardComp_hom_app_app]
  rw [hi]
  rfl

/-- **Whiskering on the left by a pullback, transported along `pullbackComp`, preserves
canonicity.** -/
lemma isCanonical_whiskerLeft {W : AlgebraicGeometry.Scheme.{u}} {k₁ k₂ : Z ⟶ Y} {α : AlgebraicGeometry.Scheme.Modules.pullback k₂ ⟶ AlgebraicGeometry.Scheme.Modules.pullback k₁}
    (hα : IsCanonical α) (a : Y ⟶ W) :
    IsCanonical ((AlgebraicGeometry.Scheme.Modules.pullbackComp k₂ a).inv ≫ Functor.whiskerLeft (AlgebraicGeometry.Scheme.Modules.pullback a) α ≫
      (AlgebraicGeometry.Scheme.Modules.pullbackComp k₁ a).hom) := by
  intro M U
  obtain ⟨i, hi⟩ := hα M (a ⁻¹ᵁ U)
  refine ⟨i, ?_⟩
  have key : conjugateEquiv (AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction (k₁ ≫ a))
      (AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction (k₂ ≫ a))
      ((AlgebraicGeometry.Scheme.Modules.pullbackComp k₂ a).inv ≫ Functor.whiskerLeft (AlgebraicGeometry.Scheme.Modules.pullback a) α ≫
        (AlgebraicGeometry.Scheme.Modules.pullbackComp k₁ a).hom) =
      (AlgebraicGeometry.Scheme.Modules.pushforwardComp k₁ a).inv ≫
        Functor.whiskerRight (conjugateEquiv (AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction k₁)
          (AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction k₂) α) (AlgebraicGeometry.Scheme.Modules.pushforward a) ≫ (AlgebraicGeometry.Scheme.Modules.pushforwardComp k₂ a).hom := by
    rw [← conjugateEquiv_comp _ ((AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction a).comp
      (AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction k₂)),
      ← conjugateEquiv_comp _ ((AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction a).comp
        (AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction k₁)),
      conjugateEquiv_pullbackComp_hom, conjugateEquiv_whiskerLeft,
      AlgebraicGeometry.Scheme.Modules.conjugateEquiv_pullbackComp_inv, Category.assoc]
  rw [key]
  simp only [NatTrans.comp_app, AlgebraicGeometry.Scheme.Modules.Hom.comp_app, Functor.whiskerRight_app,
    AlgebraicGeometry.Scheme.Modules.pushforwardComp_inv_app_app, AlgebraicGeometry.Scheme.Modules.pushforwardComp_hom_app_app, AlgebraicGeometry.Scheme.Modules.pushforward_map_app]
  exact hi

/-- A transformation which is an `eqToHom` between pullbacks along equal morphisms is
canonical. -/
lemma isCanonical_eqToHom {k₁ k₂ : Z ⟶ Y} (e : k₂ = k₁) (h : AlgebraicGeometry.Scheme.Modules.pullback k₂ = AlgebraicGeometry.Scheme.Modules.pullback k₁) :
    IsCanonical (eqToHom h) := by
  have : eqToHom h = (AlgebraicGeometry.Scheme.Modules.pullbackCongr e).hom := rfl
  rw [this]
  exact isCanonical_pullbackCongr e

/-- **The associativity comparison of the pullback pseudofunctor is canonical** (it is an
`eqToHom` by `AlgebraicGeometry.Scheme.Modules.pseudofunctor_associativity`). -/
lemma isCanonical_assoc {X W T : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ W) (g : W ⟶ Z) (h : Z ⟶ T) :
    IsCanonical ((AlgebraicGeometry.Scheme.Modules.pullbackComp f (g ≫ h)).inv ≫
      Functor.whiskerRight (AlgebraicGeometry.Scheme.Modules.pullbackComp g h).inv _ ≫ (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft _ (AlgebraicGeometry.Scheme.Modules.pullbackComp f g).hom ≫ (AlgebraicGeometry.Scheme.Modules.pullbackComp (f ≫ g) h).hom) := by
  rw [AlgebraicGeometry.Scheme.Modules.pseudofunctor_associativity]
  exact isCanonical_eqToHom (Category.assoc f g h).symm _

/-- A canonical transformation between pullbacks along equal morphisms is the comparison
`pullbackCongr`. -/
lemma IsCanonical.eq_pullbackCongr_hom {k₁ k₂ : Z ⟶ Y} (h : k₂ = k₁)
    {α : AlgebraicGeometry.Scheme.Modules.pullback k₂ ⟶ AlgebraicGeometry.Scheme.Modules.pullback k₁} (hα : IsCanonical α) : α = (AlgebraicGeometry.Scheme.Modules.pullbackCongr h).hom :=
  hα.ext (isCanonical_pullbackCongr h)

/-- **A right inverse of a canonical transformation between pullbacks along equal morphisms is
canonical.** -/
lemma isCanonical_of_comp_eq_id {k₁ k₂ : Z ⟶ Y} (h : k₂ = k₁) {α : AlgebraicGeometry.Scheme.Modules.pullback k₂ ⟶ AlgebraicGeometry.Scheme.Modules.pullback k₁}
    {β : AlgebraicGeometry.Scheme.Modules.pullback k₁ ⟶ AlgebraicGeometry.Scheme.Modules.pullback k₂} (hα : IsCanonical α) (hαβ : α ≫ β = 𝟙 _) :
    IsCanonical β := by
  have e := hα.eq_pullbackCongr_hom h
  subst e
  have hβ : β = (AlgebraicGeometry.Scheme.Modules.pullbackCongr h).inv := by
    rw [← cancel_epi (AlgebraicGeometry.Scheme.Modules.pullbackCongr h).hom, hαβ, Iso.hom_inv_id]
  rw [hβ]
  exact isCanonical_pullbackCongr_inv h

end AlgebraicGeometry.Scheme.Modules

end
end Stacks
