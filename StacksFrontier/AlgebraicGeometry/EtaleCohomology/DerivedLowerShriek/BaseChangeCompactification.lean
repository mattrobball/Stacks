module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.InducedCompactification
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactlySupportedCohomologyZero
public import StacksFrontier.Algebra.Homology.DerivedCategory.BaseChangeBoundedBelow

/-!
# The base change of a compactification, and extension by zero across it

Let
```
X' --g'--> X
|f'        |f
v          v
Y' --g---> Y
```
be a cartesian square of schemes and `j : X ⟶ X̄` a compactification of `X` over `Y`, with
structure morphism `f̄ : X̄ ⟶ Y`. The fibre product `X̄' = X̄ ×_Y Y'` is proper over `Y'`, and
the morphism `j' : X' ⟶ X̄'` with components `g' ≫ j` and `f'` is an open immersion, being the
base change of `j` along `ḡ' : X̄' ⟶ X̄`: the square formed by `g'`, `j'`, `j` and `ḡ'` is
cartesian by the pasting law. So `j'` is a compactification of `X'` over `Y'`; it is the one
through which [Stacks, Tag 0F7L] computes `Rf'_!`.

Across the cartesian square of compactifications extension by zero commutes with inverse image
([Stacks, Tag 03S6]), and this persists on bounded below derived categories, inverse image and
extension by zero being exact: `Rj'_! ∘ (g')⁻¹ ≅ (ḡ')⁻¹ ∘ Rj_!`. This is the second arrow of the
proof of Tag 0F7L.

## Main definitions

* `AlgebraicGeometry.CompactificationOf.baseChange`: the compactification `X' ⟶ X̄ ×_Y Y'`.
* `Stacks.EtaleCohomology.etaleModuleDerivedExtensionByZeroBaseChangeIso`: the isomorphism
  `(g')⁻¹ ⋙ Rj'_! ≅ Rj_! ⋙ (ḡ')⁻¹` of functors on bounded below derived categories.

## Main results

* `AlgebraicGeometry.CompactificationOf.isPullback_baseChange`: the square of open immersions
  `j'`, `j` over `g'`, `ḡ'` is cartesian.

## References

* [Stacks Project, Tag 0F7L](https://stacks.math.columbia.edu/tag/0F7L)
* [Stacks Project, Tag 03S6](https://stacks.math.columbia.edu/tag/03S6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u r

namespace AlgebraicGeometry.CompactificationOf

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {g' : X' ⟶ X} {f' : X' ⟶ Y'}
  (sq : IsPullback g' f' f g) (j : Stacks.AlgebraicGeometry.CompactificationOf (Over.mk f))

/-- The open immersion `X' ⟶ X̄ ×_Y Y'` with components `g' ≫ j` and `f'`. -/
def _root_.Stacks.AlgebraicGeometry.CompactificationOf.baseChangeImmersion : X' ⟶ pullback j.toBase g :=
  pullback.lift (g' ≫ j.immersion) f' (by rw [Category.assoc, Stacks.AlgebraicGeometry.CompactificationOf.immersion_toBase]; exact sq.w)

/-- The first component of `baseChangeImmersion` is `g' ≫ j`. -/
@[reassoc (attr := simp)]
lemma _root_.Stacks.AlgebraicGeometry.CompactificationOf.baseChangeImmersion_fst :
    Stacks.AlgebraicGeometry.CompactificationOf.baseChangeImmersion sq j ≫ pullback.fst j.toBase g = g' ≫ j.immersion :=
  pullback.lift_fst _ _ _

/-- The second component of `baseChangeImmersion` is `f'`. -/
@[reassoc (attr := simp)]
lemma _root_.Stacks.AlgebraicGeometry.CompactificationOf.baseChangeImmersion_snd : Stacks.AlgebraicGeometry.CompactificationOf.baseChangeImmersion sq j ≫ pullback.snd j.toBase g = f' :=
  pullback.lift_snd _ _ _

/-- **The square of the base-changed open immersion is cartesian**: `X'` is the inverse image of
`X` in `X̄ ×_Y Y'`, by the pasting law applied to the cartesian squares `X'` over `X` and
`X̄ ×_Y Y'` over `X̄`. -/
theorem _root_.Stacks.AlgebraicGeometry.CompactificationOf.isPullback_baseChangeImmersion :
    IsPullback g' (Stacks.AlgebraicGeometry.CompactificationOf.baseChangeImmersion sq j) j.immersion (pullback.fst j.toBase g) := by
  have hbot : IsPullback (pullback.fst j.toBase g) (pullback.snd j.toBase g) j.toBase g :=
    IsPullback.of_hasPullback j.toBase g
  refine IsPullback.of_bot ?_ (Stacks.AlgebraicGeometry.CompactificationOf.baseChangeImmersion_fst sq j).symm hbot
  rw [Stacks.AlgebraicGeometry.CompactificationOf.baseChangeImmersion_snd, Stacks.AlgebraicGeometry.CompactificationOf.immersion_toBase]
  exact sq

/-- `baseChangeImmersion` is an open immersion, as a base change of `j`. -/
instance _root_.Stacks.AlgebraicGeometry.CompactificationOf.isOpenImmersion_baseChangeImmersion : IsOpenImmersion (Stacks.AlgebraicGeometry.CompactificationOf.baseChangeImmersion sq j) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (Stacks.AlgebraicGeometry.CompactificationOf.isPullback_baseChangeImmersion sq j)
    inferInstance

/-- `baseChangeImmersion` is étale, being an open immersion. -/
instance _root_.Stacks.AlgebraicGeometry.CompactificationOf.etale_baseChangeImmersion : Etale (Stacks.AlgebraicGeometry.CompactificationOf.baseChangeImmersion sq j) :=
  inferInstance

/-- **The base change of a compactification along a cartesian square**: for `X'` the base
change of `X` along `g : Y' ⟶ Y`, the open immersion `X' ⟶ X̄ ×_Y Y'` into the base change of
the ambient proper scheme is a compactification of `X'` over `Y'`. -/
def _root_.Stacks.AlgebraicGeometry.CompactificationOf.baseChange : Stacks.AlgebraicGeometry.CompactificationOf (Over.mk f') where
  obj := StructuredArrow.mk (Y := Over.mk (pullback.snd j.toBase g))
    (Over.homMk (Stacks.AlgebraicGeometry.CompactificationOf.baseChangeImmersion sq j) (Stacks.AlgebraicGeometry.CompactificationOf.baseChangeImmersion_snd sq j))
  property := by
    refine ⟨Stacks.AlgebraicGeometry.CompactificationOf.isOpenImmersion_baseChangeImmersion sq j, ?_⟩
    change IsProper (pullback.snd j.toBase g)
    infer_instance

/-- The ambient scheme of `baseChange` is `X̄ ×_Y Y'`. -/
@[simp]
lemma _root_.Stacks.AlgebraicGeometry.CompactificationOf.baseChange_space : (Stacks.AlgebraicGeometry.CompactificationOf.baseChange sq j).space = pullback j.toBase g :=
  rfl

/-- The open immersion of `baseChange` is `baseChangeImmersion`. -/
@[simp]
lemma _root_.Stacks.AlgebraicGeometry.CompactificationOf.baseChange_immersion : (Stacks.AlgebraicGeometry.CompactificationOf.baseChange sq j).immersion = Stacks.AlgebraicGeometry.CompactificationOf.baseChangeImmersion sq j :=
  rfl

/-- The structure morphism of `baseChange` is the projection `X̄ ×_Y Y' ⟶ Y'`. -/
@[simp]
lemma _root_.Stacks.AlgebraicGeometry.CompactificationOf.baseChange_toBase : (Stacks.AlgebraicGeometry.CompactificationOf.baseChange sq j).toBase = pullback.snd j.toBase g :=
  rfl

/-- The open immersion of `baseChange` is an open immersion. -/
instance _root_.Stacks.AlgebraicGeometry.CompactificationOf.isOpenImmersion_baseChange_immersion : IsOpenImmersion (Stacks.AlgebraicGeometry.CompactificationOf.baseChange sq j).immersion :=
  Stacks.AlgebraicGeometry.CompactificationOf.isOpenImmersion_baseChangeImmersion sq j

/-- The square of the base-changed compactification is cartesian. -/
theorem _root_.Stacks.AlgebraicGeometry.CompactificationOf.isPullback_baseChange :
    IsPullback g' (Stacks.AlgebraicGeometry.CompactificationOf.baseChange sq j).immersion j.immersion (pullback.fst j.toBase g) :=
  Stacks.AlgebraicGeometry.CompactificationOf.isPullback_baseChangeImmersion sq j

end AlgebraicGeometry.CompactificationOf

namespace Stacks.EtaleCohomology

open _root_.AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits

variable (Λ : Type r) [Ring Λ] {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {g' : X' ⟶ X}
  {f' : X' ⟶ Y'} (sq : IsPullback g' f' f g) (j : AlgebraicGeometry.CompactificationOf (Over.mk f))

/-- **Extension by zero commutes with inverse image across the base change of a compactification,
on bounded below derived categories** ([Stacks, Tag 03S6]): `(g')⁻¹ ⋙ Rj'_! ≅ Rj_! ⋙ (ḡ')⁻¹`
for `j' : X' ⟶ X̄ ×_Y Y'` the base change of `j` (the immersion of
`AlgebraicGeometry.CompactificationOf.baseChange`) and `ḡ' : X̄ ×_Y Y' ⟶ X̄` the projection. The
underived isomorphism is `Stacks.EtaleCohomology.etaleModuleInverseImageExtensionByZeroIso`;
it derives because inverse image and extension by zero are exact. -/
def etaleModuleDerivedExtensionByZeroBaseChangeIso :
    (CategoryTheory.Functor.mapDerivedCategoryPlus (etaleModuleInverseImage.{u, r} Λ g')) ⋙
        etaleModuleDerivedExtensionByZero.{u, r} Λ (AlgebraicGeometry.CompactificationOf.baseChangeImmersion sq j) ≅
      etaleModuleDerivedExtensionByZero.{u, r} Λ j.immersion ⋙
        (CategoryTheory.Functor.mapDerivedCategoryPlus (etaleModuleInverseImage.{u, r} Λ (pullback.fst j.toBase g))) :=
  Stacks.Cohomology.BoundedBelowComplexes.derivedBaseChangePlusIso
    (etaleModuleInverseImage.{u, r} Λ g')
    (etaleModuleInverseImage.{u, r} Λ (pullback.fst j.toBase g))
    (etaleModuleExtensionByZero.{u, r} Λ j.immersion)
    (etaleModuleExtensionByZero.{u, r} Λ (AlgebraicGeometry.CompactificationOf.baseChangeImmersion sq j))
    (etaleModuleInverseImageExtensionByZeroIso.{u, r} Λ
      (AlgebraicGeometry.CompactificationOf.isPullback_baseChangeImmersion sq j))
    (fun _ _ => CategoryTheory.Functor.rightAcyclic_of_exact _ _)

end Stacks.EtaleCohomology
