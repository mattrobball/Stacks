module

public import StacksFrontier.AlgebraicGeometry.Stacks.AffineMorphismEquivalenceQuasiCompact
public import StacksFrontier.AlgebraicGeometry.Stacks.HigherDiagonalMonomorphism
public import StacksFrontier.AlgebraicGeometry.Stacks.QuasiCompactFieldValuedPoint
public import StacksFrontier.AlgebraicGeometry.Stacks.QuasiCompactMorphismPermanence
public import StacksFrontier.AlgebraicGeometry.Stacks.QuasiCompactQuasiSeparatedStack
public import StacksFrontier.AlgebraicGeometry.Stacks.QuasiCompactStackInvariance
public import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.HigherDirectImageAffineTower
public import StacksFrontier.AlgebraicGeometry.Stacks.SeparationCancellation
public import StacksFrontier.AlgebraicGeometry.Stacks.SeparationUniversallyInjectiveCover

/-!
# The quasi-compact quasi-separated case of Stacks 076Z over an affine scheme

Let `M` be a rule satisfying hypotheses (1), (2) and (4) of **Stacks 076Z**. This file proves
that the higher direct images along a quasi-compact quasi-separated 1-morphism
`f : 𝒲 ⟶ (Sch/X)_fppf` into the stack of an affine scheme carry `M` into `M`, completing the
induction begun in
`StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.HigherDirectImageAffineTower`.

The source improves the source of `f` along smooth charts by affine schemes, by the Čech step of
**Stacks 072G**. Sorted by the diagonal hypothesis, the two remaining steps are:

* *Charts with affine diagonal.* If `𝒲` is quasi-compact, `f` is quasi-separated, and every
  1-morphism from a stack representable by an affine scheme to `𝒲` has affine diagonal, then the
  terms `𝒰ₙ` of the relative Čech nerve of an affine chart are quasi-compact and their composites
  to `(Sch/X)_fppf` have affine diagonal: the projection `𝒰ₙ₊₁ ⟶ 𝒰ₙ` is a base change of the
  chart, and the diagonal of the chart is affine by assumption. This is the case of an algebraic
  space, which the source passes to schemes and then to separated schemes.
* *Quasi-compact quasi-separated.* For a quasi-compact quasi-separated `f`, the terms of the Čech
  nerve of an affine chart are fibred in setoids over the site, so their composites to
  `(Sch/X)_fppf` are representable by algebraic spaces (**Stacks 04Y5**) and quasi-separated; and
  every 1-morphism `d` from a stack representable by an affine scheme to such a term has affine
  diagonal, by **Stacks 0GQE**: `Δ_d` followed by the comparison to the diagonal of the composite
  to `(Sch/X)_fppf` is a 1-morphism between stacks representable by affine schemes, and the
  comparison is a base change of the relative diagonal of a monomorphism (**Stacks 04YQ (3)**),
  whose own diagonal is an equivalence (**Stacks 0AHJ**), hence affine. This is the passage from
  a stack to an algebraic space.

## Main results

* `AlgebraicGeometry.Stack.StackEtaleModuleRule.preservedBy_of_hasAffineDiagonal_charts`
* `AlgebraicGeometry.Stack.StackEtaleModuleRule.preservedBy_of_isQuasiCompact_of_isQuasiSeparated`
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u t

namespace Stacks.RelativeCech

variable {C : Type*} [Category C] {U : Type*} [Category U] {X : Type*} [Category X]

/-- **The terms of a relative Čech nerve are fibred in setoids when the covering is.** If
`f ⋙ p` is faithful, so is the structure functor `Uₙ ⥤ X ⥤ C` of each term: a morphism of
tuples is determined by its entries, each entry by its image in `C` (which is that of the
morphism of targets, the comparison isomorphisms being vertical), and the morphism of targets by
the first entry. -/
theorem Tuple.faithful_projection_comp_of_faithful (p : X ⥤ C) (f : U ⥤ X) [(f ⋙ p).Faithful]
    (n : ℕ) :
    (Tuple.projection p f n ⋙ p).Faithful where
  map_injective {a b} g h hgh := by
    have hgh' : p.map (Tuple.Hom.target g) = p.map (Tuple.Hom.target h) := hgh
    have hsrc : ∀ i, Tuple.Hom.source g i = Tuple.Hom.source h i := fun i => by
      apply (f ⋙ p).map_injective
      have eg : f.map (Tuple.Hom.source g i) =
          (a.comparison i).hom ≫ Tuple.Hom.target g ≫ (b.comparison i).inv := by
        rw [← Category.assoc, ← Tuple.Hom.comparison_naturality g i, Category.assoc,
          Iso.hom_inv_id, Category.comp_id]
      have eh : f.map (Tuple.Hom.source h i) =
          (a.comparison i).hom ≫ Tuple.Hom.target h ≫ (b.comparison i).inv := by
        rw [← Category.assoc, ← Tuple.Hom.comparison_naturality h i, Category.assoc,
          Iso.hom_inv_id, Category.comp_id]
      simp only [Functor.comp_map, eg, eh, Functor.map_comp, hgh']
    have htgt : Tuple.Hom.target g = Tuple.Hom.target h := by
      rw [← cancel_epi (a.comparison 0).hom, ← Tuple.Hom.comparison_naturality g 0,
        ← Tuple.Hom.comparison_naturality h 0, hsrc 0]
    exact Stacks.Cech.tupleHom_ext htgt (funext hsrc)

end Stacks.RelativeCech

namespace AlgebraicGeometry.Stack

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

namespace AlgebraicStacks

/-- A 1-morphism of algebraic stacks whose functor is an equivalence has a quasi-inverse over
the site (**Stacks 003Z (2)**), whose functor is again an equivalence. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.exists_quasiInverse {𝒜 𝒦 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, t} B S hS} (e : 𝒜 ⟶ 𝒦)
    (he : (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor e.hom).IsEquivalence) :
    ∃ j : 𝒦 ⟶ 𝒜, (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor j.hom).IsEquivalence ∧
      Nonempty (j ≫ e ≅ 𝟙 𝒦) := by
  obtain ⟨F, hF, η, ε, hη, hε⟩ :=
    Stacks.CategoryTheory.Functor.IsFiberedInGroupoids.isEquivalence_over 𝒜.val.val.p 𝒦.val.val.p
      𝒜.val.isFiberedInGroupoids 𝒦.val.isFiberedInGroupoids
      (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor e.hom) (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor_comp_p e.hom) he
  refine ⟨Bicategory.InducedBicategory.mkHom (Bicategory.InducedBicategory.mkHom ⟨F, hF⟩),
    (CategoryTheory.Equivalence.mk (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor e.hom) F η.symm
      ε).isEquivalence_inverse, ⟨?_⟩⟩
  exact Bicategory.InducedBicategory.isoMk (Bicategory.InducedBicategory.isoMk
    (BasedNatIso.mkNatIso ε hε))

/-- **Affine diagonal cancels against an equivalence on the left.** -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.hasAffineDiagonal_of_isEquivalence_comp {𝒜 𝒦 𝒲 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, t} B S hS}
    (e : 𝒜 ⟶ 𝒦) (φ : 𝒦 ⟶ 𝒲) (he : (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor e.hom).IsEquivalence)
    (h : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.HasAffineDiagonal B S hS (e ≫ φ)) : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.HasAffineDiagonal B S hS φ := by
  obtain ⟨j, hj, ⟨hje⟩⟩ := Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.exists_quasiInverse B S hS e he
  exact Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.hasAffineDiagonal_of_equivalence B S hS (e ≫ φ) φ j.hom.hom
    (Stacks.AlgebraicGeometry.Stack.algStackHomHomIso B S hS ((Bicategory.associator j e φ).symm ≪≫
      Bicategory.whiskerRightIso hje φ ≪≫ Bicategory.leftUnitor φ)) hj h

/-- **Quasi-separatedness cancels against an equivalence on the left.** -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isQuasiSeparated_of_isEquivalence_comp {𝒜 𝒦 𝒲 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, t} B S hS}
    (e : 𝒜 ⟶ 𝒦) (φ : 𝒦 ⟶ 𝒲) (he : (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor e.hom).IsEquivalence)
    (h : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsQuasiSeparated B S hS (e ≫ φ)) : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsQuasiSeparated B S hS φ := by
  obtain ⟨j, hj, ⟨hje⟩⟩ := Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.exists_quasiInverse B S hS e he
  exact Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isQuasiSeparated_of_equivalence B S hS (e ≫ φ) φ j.hom.hom
    (Stacks.AlgebraicGeometry.Stack.algStackHomHomIso B S hS ((Bicategory.associator j e φ).symm ≪≫
      Bicategory.whiskerRightIso hje φ ≪≫ Bicategory.leftUnitor φ)) hj h

/-- **A property passes along the relative Čech nerve.** Let `P` be a property of 1-morphisms of
algebraic stacks which cancels against an equivalence on the left, is stable under base change
and under composition. If `P` holds for `c : 𝒰 ⟶ 𝒳` (read on its strict presentation) and for
`c ≫ f`, then it holds for every composite `𝒰ₙ ⟶ 𝒳 ⟶ 𝒴` of a projection of the relative Čech
nerve of `c` with `f`: `𝒰₀` is equivalent to `𝒰`, and `𝒰ₙ₊₁` is equivalent to `𝒰 ×_𝒳 𝒰ₙ`, whose
projection to `𝒰ₙ` is a base change of `c` (**Stacks 06X3**). -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.cechProjection_comp_induction
    (P : ∀ {𝒜 𝒦 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, t} B S hS}, (𝒜 ⟶ 𝒦) → Prop)
    (hcancel : ∀ {𝒜 𝒦 𝒲 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, t} B S hS} (e : 𝒜 ⟶ 𝒦) (φ : 𝒦 ⟶ 𝒲),
      (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor e.hom).IsEquivalence → P (e ≫ φ) → P φ)
    (hbc : ∀ {𝒜 𝒦 𝒦' : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, t} B S hS} (a : 𝒜 ⟶ 𝒦) (b : 𝒦' ⟶ 𝒦),
      P a → P (Stacks.AlgebraicGeometry.Stack.twoFibreProductSquareAlgebraicStacks B S hS a b).snd)
    (hcomp : ∀ {𝒜 𝒦 𝒲 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, t} B S hS} (a : 𝒜 ⟶ 𝒦) (b : 𝒦 ⟶ 𝒲),
      P a → P b → P (a ≫ b))
    {𝒰 𝒳 𝒴 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, t} B S hS} (c : 𝒰 ⟶ 𝒳) (f : 𝒳 ⟶ 𝒴)
    (hc : P (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.strictHom B S hS c)) (hcf : P (c ≫ f)) (n : ℕ) :
    P (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.cechProjection B S hS c n ≫ f) := by
  induction n with
  | zero =>
    exact hcancel (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.cechSingleHom B S hS c) _ (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isEquivalence_cechTermSingle B S hS c) hcf
  | succ n ih =>
    have h := hcomp _ _ (hbc (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.strictHom B S hS c) (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.cechProjection B S hS c n) hc) ih
    exact hcancel (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.cechPrependHom B S hS c n) _
      (Stacks.RelativeCech.isEquivalence_fibreProductToNerve _ _ n) h

/-- **The terms of the relative Čech nerve of a quasi-compact 1-morphism out of a quasi-compact
algebraic stack are quasi-compact**: `𝒰₀ ≃ 𝒰`, and `𝒰ₙ₊₁ ≃ 𝒰 ×_𝒳 𝒰ₙ` is quasi-compact over `𝒰ₙ`
as a base change of `c`. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isQuasiCompactStack_cechTerm {𝒰 𝒳 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, t} B S hS} (c : 𝒰 ⟶ 𝒳)
    (h𝒰 : Stacks.AlgebraicGeometry.Stack.IsQuasiCompactStack.{u, t} B S hS 𝒰.val 𝒰.property)
    (hc : Stacks.AlgebraicGeometry.Stack.IsQuasiCompactMorphism.{u, t} B S hS (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.strictHom B S hS c)) (n : ℕ) :
    Stacks.AlgebraicGeometry.Stack.IsQuasiCompactStack.{u, t} B S hS (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.cechTerm B S hS c n).val
      (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.cechTerm B S hS c n).property := by
  induction n with
  | zero =>
    have : (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.cechSingleHom B S hS c).hom.hom.toFunctor.IsEquivalence :=
      Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isEquivalence_cechTermSingle B S hS c
    exact Stacks.AlgebraicGeometry.Stack.isQuasiCompactStack_of_essSurj B S hS (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.cechSingleHom B S hS c) h𝒰
  | succ n ih =>
    have hsnd : Stacks.AlgebraicGeometry.Stack.IsQuasiCompactMorphism.{u, t} B S hS
        (Stacks.AlgebraicGeometry.Stack.twoFibreProductSquareAlgebraicStacks B S hS (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.strictHom B S hS c)
          (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.cechProjection B S hS c n)).snd :=
      Stacks.AlgebraicGeometry.Stack.isQuasiCompactMorphism_baseChange B S hS (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.strictHom B S hS c) (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.cechProjection B S hS c n)
        (Stacks.AlgebraicGeometry.Stack.twoFibreProductSquareAlgebraicStacks B S hS _ _).swap
        (Stacks.CategoryTheory.Bicategory.isTwoFibreProduct_swap
          (Stacks.AlgebraicGeometry.Stack.isTwoFibreProduct_twoFibreProductSquareAlgebraicStacks B S hS _ _)) hc
    have hpt := Stacks.AlgebraicGeometry.Stack.isQuasiCompactStack_of_isQuasiCompactMorphism B S hS _ hsnd ih
    have : (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.cechPrependHom B S hS c n).hom.hom.toFunctor.IsEquivalence :=
      Stacks.RelativeCech.isEquivalence_fibreProductToNerve _ _ n
    exact Stacks.AlgebraicGeometry.Stack.isQuasiCompactStack_of_essSurj B S hS (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.cechPrependHom B S hS c n) hpt

/-- The terms of the relative Čech nerve of a 1-morphism out of a category fibred in setoids are
fibred in setoids. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.faithful_cechTerm_p {𝒰 𝒳 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, t} B S hS} (c : 𝒰 ⟶ 𝒳)
    (h𝒰 : 𝒰.val.val.p.Faithful) (n : ℕ) : (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.cechTerm B S hS c n).val.val.p.Faithful := by
  have : (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor c.hom ⋙ 𝒳.val.val.p).Faithful := by
    rw [Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor_comp_p]
    exact h𝒰
  exact Stacks.RelativeCech.Tuple.faithful_projection_comp_of_faithful _ _ n

/-- The 2-fibre product of a 1-morphism between stacks representable by affine schemes with
itself is representable by an affine scheme: its projection to the source is a base change of
an affine 1-morphism (**Stacks 0CHR**). -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isAffineRepresentable_twoFibreProduct {𝒜 𝒦 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, t} B S hS}
    (h𝒜 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsAffineRepresentable B S hS 𝒜) (h𝒦 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsAffineRepresentable B S hS 𝒦) (k : 𝒜 ⟶ 𝒦) :
    Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsAffineRepresentable B S hS (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.twoFibreProduct B S hS k k) :=
  Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isAffineRepresentable_of_isAffineHom B S hS h𝒜 _
    (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isAffineHom_snd_of_isTwoFibreProduct B S hS (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.twoFibreProductSquare B S hS k k)
      (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isTwoFibreProduct_twoFibreProductSquare B S hS k k)
      (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isAffineHom_of_isAffineRepresentable B S hS h𝒜 h𝒦 k))

/-- **The relative diagonal of a 1-morphism between stacks representable by affine schemes is
affine**: it is a 1-morphism between stacks representable by affine schemes. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isAffineHom_relativeDiagonal_of_isAffineRepresentable
    {𝒜 𝒦 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, t} B S hS} (h𝒜 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsAffineRepresentable B S hS 𝒜)
    (h𝒦 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsAffineRepresentable B S hS 𝒦) (k : 𝒜 ⟶ 𝒦) :
    Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsAffineHom B S hS (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.relativeDiagonal B S hS k) :=
  Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isAffineHom_of_isAffineRepresentable B S hS h𝒜
    (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isAffineRepresentable_twoFibreProduct B S hS h𝒜 h𝒦 k) _

/-- A 1-morphism between stacks representable by affine schemes has affine diagonal. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.hasAffineDiagonal_of_isAffineRepresentable {𝒜 𝒦 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, t} B S hS}
    (h𝒜 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsAffineRepresentable B S hS 𝒜) (h𝒦 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsAffineRepresentable B S hS 𝒦) (k : 𝒜 ⟶ 𝒦) :
    Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.HasAffineDiagonal B S hS k :=
  (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isAffineHom_relativeDiagonal_of_isAffineRepresentable B S hS h𝒜 h𝒦 k).2

/-- A 1-morphism between stacks representable by affine schemes is quasi-separated. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isQuasiSeparated_of_isAffineRepresentable {𝒜 𝒦 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, t} B S hS}
    (h𝒜 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsAffineRepresentable B S hS 𝒜) (h𝒦 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsAffineRepresentable B S hS 𝒦) (k : 𝒜 ⟶ 𝒦) :
    Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsQuasiSeparated B S hS k :=
  Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isQuasiSeparated_of_hasAffineDiagonal B S hS k
    (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isAffineHom_of_isAffineRepresentable B S hS h𝒜 h𝒦 k).1
    (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.hasAffineDiagonal_of_isAffineRepresentable B S hS h𝒜 h𝒦 k)

/-- **A 1-morphism from a stack representable by an affine scheme into a source representable by
algebraic spaces over a stack representable by an affine scheme has affine diagonal.** Let
`d : 𝒰 ⟶ 𝒲` and `g : 𝒲 ⟶ 𝒵` with `𝒰`, `𝒵` representable by affine schemes and `g` representable
by algebraic spaces. Then `Δ_{d ≫ g} = Δ_d ≫ m` with `m : 𝒰 ×_𝒲 𝒰 ⟶ 𝒰 ×_𝒵 𝒰` the comparison
1-morphism, `Δ_{d ≫ g}` is affine as a 1-morphism between stacks representable by affine
schemes, and `m` is a base change of `Δ_g` (**Stacks 050H**), which is a monomorphism
(**Stacks 04YQ (3)**) and so has an equivalence for diagonal (**Stacks 0AHJ**), which is affine.
**Stacks 0GQE** concludes. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.hasAffineDiagonal_of_isRepresentableByAlgebraicSpaces_comp
    {𝒰 𝒲 𝒵 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, t} B S hS} (h𝒰 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsAffineRepresentable B S hS 𝒰)
    (h𝒵 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsAffineRepresentable B S hS 𝒵) (d : 𝒰 ⟶ 𝒲) (g : 𝒲 ⟶ 𝒵)
    (hg : Stacks.AlgebraicGeometry.Stack.IsRepresentableByAlgebraicSpaces B S hS g.hom.hom) : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.HasAffineDiagonal B S hS d := by
  have hΔg : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.HasAffineDiagonal B S hS (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.relativeDiagonal B S hS g) :=
    Stacks.AlgebraicGeometry.Stack.isAffineHom_of_isEquivalence B S hS _
      ((Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isMonomorphism_iff_isEquivalence_relativeDiagonal B S hS
        (Stacks.AlgebraicGeometry.Stack.relativeDiagonalAlgebraicStacks B S hS g)).1
        (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isMonomorphism_relativeDiagonal_of_isRepresentableByAlgebraicSpaces B S hS g hg))
  have hm : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.HasAffineDiagonal B S hS (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.mapBase B S hS d d g) :=
    Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.hasAffineDiagonal_baseChange_of_isTwoFibreProduct B S hS (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.relativeDiagonal B S hS g)
      (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.mapCospan B S hS d d g) (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.mapBaseSquareStacks B S hS d g).swap
      (Stacks.CategoryTheory.Bicategory.isTwoFibreProduct_swap (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isTwoFibreProduct_mapBaseSquareStacks B S hS d g)) hΔg
  exact (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isAffineHom_of_comp_of_isAffineHom_relativeDiagonal B S hS (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.relativeDiagonal B S hS d)
    (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.relativeDiagonal B S hS (d ≫ g)) (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.mapBase B S hS d d g)
    (eqToIso (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.relativeDiagonal_comp B S hS d g))
    (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isAffineHom_relativeDiagonal_of_isAffineRepresentable B S hS h𝒰 h𝒵 (d ≫ g)) hm).2

end AlgebraicStacks

namespace StackEtaleModuleRule

/-- **The case of charts with affine diagonal.** Let `M` satisfy hypotheses (1), (2) and (4) of
**Stacks 076Z** and let `f : 𝒲 ⟶ (Sch/X)_fppf` be a quasi-separated 1-morphism from a
quasi-compact algebraic stack into the stack of an affine scheme, such that every 1-morphism to
(the strict presentation of) `𝒲` from a stack representable by an affine scheme has affine
diagonal. Then the higher direct images along `f` carry `M` into `M`.

Take a smooth surjective chart `c` by an affine scheme (**Stacks 04YC**). It is quasi-compact,
its composite to `(Sch/X)_fppf` being affine and `f` quasi-separated (**Stacks 050Y**), so the
terms of its relative Čech nerve are quasi-compact; and their composites to `(Sch/X)_fppf` have
affine diagonal, by `AlgebraicGeometry.Stack.AlgebraicStacks.cechProjection_comp_induction`, from
the affine diagonal of `c` and of its composite to `(Sch/X)_fppf`.
`AlgebraicGeometry.Stack.StackEtaleModuleRule.preservedBy_of_hasAffineDiagonal` treats each term
and the Čech step concludes. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.StackEtaleModuleRule.preservedBy_of_hasAffineDiagonal_charts (M : Stacks.AlgebraicGeometry.Stack.StackEtaleModuleRule B S hS)
    (hserre : Stacks.AlgebraicGeometry.Stack.StackEtaleModuleRule.IsWeakSerre.{u, t} B S hS M)
    (hpull : Stacks.AlgebraicGeometry.Stack.StackEtaleModuleRule.IsStableUnderSmoothPullback.{u, t} B S hS M)
    (haff : Stacks.AlgebraicGeometry.Stack.StackEtaleModuleRule.PreservesHigherDirectImagesOfAffine.{u, t} B S hS M)
    {𝒲 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, t} B S hS} {X : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
    (hX : IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X))
    (f : 𝒲 ⟶ Stacks.AlgebraicGeometry.Stack.schemeStack.{u, t} B S hS X)
    (h𝒲 : Stacks.AlgebraicGeometry.Stack.IsQuasiCompactStack.{u, t} B S hS 𝒲.val 𝒲.property)
    (hqs : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsQuasiSeparated B S hS f)
    (hD : ∀ {𝒰 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, t} B S hS}, Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsAffineRepresentable B S hS 𝒰 →
      ∀ d : 𝒰 ⟶ Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.strictSource B S hS f, Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.HasAffineDiagonal B S hS d)
    (i : ℕ) : Stacks.AlgebraicGeometry.Stack.StackEtaleModuleRule.PreservedBy B S hS M f i := by
  obtain ⟨U, hU, c, hrep, hsurj, hsm⟩ := Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.exists_affineChart B S hS 𝒲 h𝒲
  have hUa := Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isAffineRepresentable_schemeStack_of_isAffine B S hS hU
  have hXa := Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isAffineRepresentable_schemeStack_of_isAffine B S hS hX
  have hU' : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsAffineRepresentable B S hS
      (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.strictSource B S hS (Stacks.AlgebraicGeometry.Stack.StackEtaleModuleRule.strictChart B S hS c f)) :=
    (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isAffineRepresentable_iff_of_isEquivalence B S hS
      (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.strictSourceEquiv B S hS (Stacks.AlgebraicGeometry.Stack.StackEtaleModuleRule.strictChart B S hS c f))
      (inferInstanceAs (𝟭 _).IsEquivalence)).2 hUa
  have hfqs : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsQuasiSeparated B S hS (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.strictHom B S hS f) :=
    Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isQuasiSeparated_of_equivalence B S hS f (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.strictHom B S hS f)
      (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.strictSourceEquiv B S hS f).hom.hom
      (Stacks.AlgebraicGeometry.Stack.algStackHomHomIso B S hS (Iso.refl (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.strictSourceEquiv B S hS f ≫ f)))
      (inferInstanceAs (𝟭 _).IsEquivalence) hqs
  have hcqc : Stacks.AlgebraicGeometry.Stack.IsQuasiCompactMorphism.{u, t} B S hS
      (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.strictHom B S hS (Stacks.AlgebraicGeometry.Stack.StackEtaleModuleRule.strictChart B S hS c f)) :=
    Stacks.AlgebraicGeometry.Stack.isQuasiCompactMorphism_of_comp_of_isQuasiSeparated B S hS _
      (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.strictHom B S hS f)
      (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isQuasiCompactMorphism_of_isAffineHom B S hS _
        (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isAffineHom_of_isAffineRepresentable B S hS hU' hXa _)) hfqs
  refine Stacks.AlgebraicGeometry.Stack.StackEtaleModuleRule.preservedBy_of_cechTerms B S hS c f M hserre hpull hrep hsurj hsm (fun n j => ?_) i
  exact Stacks.AlgebraicGeometry.Stack.StackEtaleModuleRule.preservedBy_of_hasAffineDiagonal B S hS M hserre hpull haff hX _
    (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isQuasiCompactStack_cechTerm B S hS _
      (Stacks.AlgebraicGeometry.Stack.isQuasiCompactStack_schemeStack_of_isAffine.{u, t} B S hS U hU) hcqc n)
    (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.cechProjection_comp_induction B S hS
      (fun φ => Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.HasAffineDiagonal B S hS φ)
      (fun e φ he h => Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.hasAffineDiagonal_of_isEquivalence_comp B S hS e φ he h)
      (fun a b h => Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.hasAffineDiagonal_baseChange_of_isTwoFibreProduct B S hS a b
        _ (Stacks.AlgebraicGeometry.Stack.isTwoFibreProduct_twoFibreProductSquareAlgebraicStacks B S hS a b) h)
      (fun a b ha hb => Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.hasAffineDiagonal_comp B S hS a b ha hb) _
      (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.strictHom B S hS f)
      (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.hasAffineDiagonal_strictHom B S hS _ (hD hUa _))
      (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.hasAffineDiagonal_of_isAffineRepresentable B S hS hUa hXa _) n) j

/-- **The quasi-compact quasi-separated case of Stacks 076Z over an affine scheme.** Let `M`
satisfy hypotheses (1), (2) and (4) of **Stacks 076Z** and let `f : 𝒲 ⟶ (Sch/X)_fppf` be a
quasi-compact quasi-separated 1-morphism into the stack of an affine scheme. Then the higher
direct images along `f` carry `M` into `M`.

The source `𝒲` is quasi-compact; take a smooth surjective chart `c` by an affine scheme
(**Stacks 04YC**). The terms `𝒰ₙ` of its relative Čech nerve are quasi-compact, fibred in
setoids over the site, and quasi-separated over `(Sch/X)_fppf`; their composites to
`(Sch/X)_fppf` are therefore representable by algebraic spaces (**Stacks 04Y5**), so every
1-morphism into `𝒰ₙ` from a stack representable by an affine scheme has affine diagonal
(`AlgebraicStacks.hasAffineDiagonal_of_isRepresentableByAlgebraicSpaces_comp`).
`AlgebraicGeometry.Stack.StackEtaleModuleRule.preservedBy_of_hasAffineDiagonal_charts` treats
each term and the Čech step concludes. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.StackEtaleModuleRule.preservedBy_of_isQuasiCompact_of_isQuasiSeparated (M : Stacks.AlgebraicGeometry.Stack.StackEtaleModuleRule B S hS)
    (hserre : Stacks.AlgebraicGeometry.Stack.StackEtaleModuleRule.IsWeakSerre.{u, t} B S hS M)
    (hpull : Stacks.AlgebraicGeometry.Stack.StackEtaleModuleRule.IsStableUnderSmoothPullback.{u, t} B S hS M)
    (haff : Stacks.AlgebraicGeometry.Stack.StackEtaleModuleRule.PreservesHigherDirectImagesOfAffine.{u, t} B S hS M)
    {𝒲 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, t} B S hS} {X : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
    (hX : IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X))
    (f : 𝒲 ⟶ Stacks.AlgebraicGeometry.Stack.schemeStack.{u, t} B S hS X) (hqc : Stacks.AlgebraicGeometry.Stack.IsQuasiCompactMorphism.{u, t} B S hS f)
    (hqs : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsQuasiSeparated B S hS f) (i : ℕ) : Stacks.AlgebraicGeometry.Stack.StackEtaleModuleRule.PreservedBy B S hS M f i := by
  have h𝒲 := Stacks.AlgebraicGeometry.Stack.isQuasiCompactStack_of_isQuasiCompactMorphism B S hS f hqc
    (Stacks.AlgebraicGeometry.Stack.isQuasiCompactStack_schemeStack_of_isAffine.{u, t} B S hS X hX)
  obtain ⟨U, hU, c, hrep, hsurj, hsm⟩ := Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.exists_affineChart B S hS 𝒲 h𝒲
  have hUa := Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isAffineRepresentable_schemeStack_of_isAffine B S hS hU
  have hXa := Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isAffineRepresentable_schemeStack_of_isAffine B S hS hX
  have hU' : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsAffineRepresentable B S hS
      (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.strictSource B S hS (Stacks.AlgebraicGeometry.Stack.StackEtaleModuleRule.strictChart B S hS c f)) :=
    (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isAffineRepresentable_iff_of_isEquivalence B S hS
      (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.strictSourceEquiv B S hS (Stacks.AlgebraicGeometry.Stack.StackEtaleModuleRule.strictChart B S hS c f))
      (inferInstanceAs (𝟭 _).IsEquivalence)).2 hUa
  have hfqs : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsQuasiSeparated B S hS (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.strictHom B S hS f) :=
    Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isQuasiSeparated_of_equivalence B S hS f (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.strictHom B S hS f)
      (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.strictSourceEquiv B S hS f).hom.hom
      (Stacks.AlgebraicGeometry.Stack.algStackHomHomIso B S hS (Iso.refl (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.strictSourceEquiv B S hS f ≫ f)))
      (inferInstanceAs (𝟭 _).IsEquivalence) hqs
  have hcqc : Stacks.AlgebraicGeometry.Stack.IsQuasiCompactMorphism.{u, t} B S hS
      (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.strictHom B S hS (Stacks.AlgebraicGeometry.Stack.StackEtaleModuleRule.strictChart B S hS c f)) :=
    Stacks.AlgebraicGeometry.Stack.isQuasiCompactMorphism_of_comp_of_isQuasiSeparated B S hS _
      (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.strictHom B S hS f)
      (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isQuasiCompactMorphism_of_isAffineHom B S hS _
        (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isAffineHom_of_isAffineRepresentable B S hS hU' hXa _)) hfqs
  have hcqs : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsQuasiSeparated B S hS
      (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.strictHom B S hS (Stacks.AlgebraicGeometry.Stack.StackEtaleModuleRule.strictChart B S hS c f)) :=
    Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isQuasiSeparated_of_comp_of_isQuasiSeparated_diagonal B S hS _
      (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.strictHom B S hS f)
      (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isQuasiSeparated_of_isAffineRepresentable B S hS hU' hXa _) hfqs.2
  have hUp : (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, t} B S hS U).val.val.p.Faithful :=
    inferInstanceAs (Over.forget _).Faithful
  refine Stacks.AlgebraicGeometry.Stack.StackEtaleModuleRule.preservedBy_of_cechTerms B S hS c f M hserre hpull hrep hsurj hsm (fun n j => ?_) i
  have hgqs : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsQuasiSeparated B S hS
      (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.cechProjection B S hS (Stacks.AlgebraicGeometry.Stack.StackEtaleModuleRule.strictChart B S hS c f) n ≫
        Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.strictHom B S hS f) :=
    Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.cechProjection_comp_induction B S hS
      (fun φ => Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsQuasiSeparated B S hS φ)
      (fun e φ he h => Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isQuasiSeparated_of_isEquivalence_comp B S hS e φ he h)
      (fun a b h => Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isQuasiSeparated_baseChange_of_isTwoFibreProduct B S hS a b
        _ (Stacks.AlgebraicGeometry.Stack.isTwoFibreProduct_twoFibreProductSquareAlgebraicStacks B S hS a b) h)
      (fun a b ha hb => Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isQuasiSeparated_comp B S hS a b ha hb) _
      (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.strictHom B S hS f) hcqs
      (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isQuasiSeparated_of_isAffineRepresentable B S hS hUa hXa _) n
  have hfaith := Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.faithful_cechTerm_p B S hS (Stacks.AlgebraicGeometry.Stack.StackEtaleModuleRule.strictChart B S hS c f) hUp n
  have hgfaith : (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.strictHom B S hS
      (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.cechProjection B S hS (Stacks.AlgebraicGeometry.Stack.StackEtaleModuleRule.strictChart B S hS c f) n ≫
        Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.strictHom B S hS f)).hom).Faithful := by
    have : (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.strictHom B S hS
        (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.cechProjection B S hS (Stacks.AlgebraicGeometry.Stack.StackEtaleModuleRule.strictChart B S hS c f) n ≫
          Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.strictHom B S hS f)).hom ⋙
        (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, t} B S hS X).val.val.p).Faithful := hfaith
    exact Functor.Faithful.of_comp _ (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, t} B S hS X).val.val.p
  exact Stacks.AlgebraicGeometry.Stack.StackEtaleModuleRule.preservedBy_of_hasAffineDiagonal_charts B S hS M hserre hpull haff hX _
    (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isQuasiCompactStack_cechTerm B S hS _
      (Stacks.AlgebraicGeometry.Stack.isQuasiCompactStack_schemeStack_of_isAffine.{u, t} B S hS U hU) hcqc n) hgqs
    (fun h𝒰 d => Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.hasAffineDiagonal_of_isRepresentableByAlgebraicSpaces_comp
      B S hS h𝒰 hXa d _
      (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isRepresentableByAlgebraicSpaces_of_faithful B S hS _ hgfaith)) j

end StackEtaleModuleRule

end AlgebraicGeometry.Stack

end
