module

public import StacksFrontier.AlgebraicGeometry.Topologies.InverseImageArrow
public import StacksFrontier.AlgebraicGeometry.Perfect.RelativeDescentAffineSituation
public import StacksFrontier.AlgebraicGeometry.ModulePullbackPseudofunctor.Basic
public import StacksFrontier.AlgebraicGeometry.Conormal.IsoSquare
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.ExactAlongAnIsomorphism
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryComparisons

/-!
# Relative perfectness across an isomorphism of arrows of schemes

Let `f : X ⟶ S` and `f' : X' ⟶ S'` be morphisms of schemes and `φ` an isomorphism between them in
the arrow category of ringed spaces. Derived restriction of scalars along `f` and along `f'`
are the derived pushforwards along the units `(X, 𝒪_X) ⟶ (X, f⁻¹𝒪_S)` of
`AlgebraicGeometry.RingedSpace.inverseImageArrowUnit`, and the naturality of that unit is a
commutative square of ringed spaces whose horizontal edges are isomorphisms. Its derived square
matches derived restriction of scalars with derived pullback, and relative perfectness in the
sense of Stacks 0DI0 transports across `φ`.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.derivedSquareOfNatIso`: the isomorphism of derived functors
  induced by an isomorphism of two composites of exact functors.
* `AlgebraicGeometry.Scheme.Hom.derivedMatchingIso`: derived restriction of scalars along `f`
  after derived pullback along the source leg of `φ` is derived pullback along the induced
  isomorphism of inverse-image ringed spaces after derived restriction of scalars along `f'`.
* `AlgebraicGeometry.Scheme.Hom.ringedArrowIsoSpec`: the arrow isomorphism between an affine
  morphism of affine schemes and the spectrum of its map on global sections.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isPerfectRelativeTo_arrowIso_iff`: relative perfectness
  transports across an isomorphism of arrows.
* `AlgebraicGeometry.Scheme.Hom.isPerfectRelativeTo_isoSpec_iff_unconditional`: relative
  perfectness of an affine morphism of affine schemes transports along
  `AlgebraicGeometry.Scheme.isoSpec` to the spectrum of its map on global sections.

## References

* [Stacks Project, Definition 36.35.1 (Tag 0DI0)](https://stacks.math.columbia.edu/tag/0DI0)
* [Stacks Project, Lemma 36.35.9 (Tag 0DI8)](https://stacks.math.columbia.edu/tag/0DI8)
-/

attribute [local instance high]
  Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits _root_.Stacks.StrictlyPerfect
open _root_.Stacks.RingedSpaceModuleAdjunction
open AlgebraicGeometry AlgebraicGeometry.RingedSpace
open Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)

attribute [local instance 10000] HasDerivedCategory.standard

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-! ### The generic derived square -/

/-- An isomorphism `F ⋙ G ≅ F' ⋙ G'` of composites of exact functors between abelian categories
induces an isomorphism of the composites of their derived functors at every object `E`. -/
def _root_.Stacks.AlgebraicGeometry.Scheme.Hom.derivedSquareOfNatIso {C₁ C₂ C₃ C₄ : Type*}
    [Category* C₁] [Abelian C₁] [HasDerivedCategory C₁]
    [Category* C₂] [Abelian C₂] [HasDerivedCategory C₂]
    [Category* C₃] [Abelian C₃] [HasDerivedCategory C₃]
    [Category* C₄] [Abelian C₄] [HasDerivedCategory C₄]
    (E : DerivedCategory C₁) (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₄) (F' : C₁ ⥤ C₃) (G' : C₃ ⥤ C₄)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
    [G'.Additive] [PreservesFiniteLimits G'] [PreservesFiniteColimits G']
    (e : F ⋙ G ≅ F' ⋙ G') :
    G.mapDerivedCategory.obj (F.mapDerivedCategory.obj E) ≅
      G'.mapDerivedCategory.obj (F'.mapDerivedCategory.obj E) :=
  (Stacks.DerivedCategoryComparisons.mapDerivedCategoryCompIso F G).symm.app E ≪≫
    (Stacks.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _ e).app E ≪≫
    (Stacks.DerivedCategoryComparisons.mapDerivedCategoryCompIso F' G').app E

/-! ### The arrow of ringed spaces attached to a morphism of schemes -/

variable {X X' S S' : Scheme.{u}}

/-- The morphism of schemes read as an arrow of ringed spaces. -/
abbrev _root_.Stacks.AlgebraicGeometry.Scheme.Hom.ringedArrow (f : X ⟶ S) : Arrow RingedSpace.{u, u} :=
  Arrow.mk (Stacks.AlgebraicGeometry.Scheme.forgetToRingedSpace.map f)

/-- The identity-on-spaces morphism `(X, 𝒪_X) ⟶ (X, f⁻¹𝒪_S)`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Scheme.Hom.arrowUnit (f : X ⟶ S) :
    X.toRingedSpace ⟶ Stacks.AlgebraicGeometry.RingedSpace.inverseImage S.toRingedSpace f.base :=
  Stacks.AlgebraicGeometry.RingedSpace.inverseImageArrowUnit.app (Stacks.AlgebraicGeometry.Scheme.Hom.ringedArrow f)

variable (f : X ⟶ S) (f' : X' ⟶ S') (φ : Stacks.AlgebraicGeometry.Scheme.Hom.ringedArrow f ≅ Stacks.AlgebraicGeometry.Scheme.Hom.ringedArrow f')

/-- The isomorphism of the sources of the two morphisms. -/
abbrev _root_.Stacks.AlgebraicGeometry.Scheme.Hom.arrowLeftIso : X.toRingedSpace ≅ X'.toRingedSpace := Arrow.leftFunc.mapIso φ

/-- The isomorphism of the two inverse-image ringed spaces. -/
abbrev _root_.Stacks.AlgebraicGeometry.Scheme.Hom.arrowInverseImageIso :
    Stacks.AlgebraicGeometry.RingedSpace.inverseImage S.toRingedSpace f.base ≅
      Stacks.AlgebraicGeometry.RingedSpace.inverseImage S'.toRingedSpace f'.base :=
  Stacks.AlgebraicGeometry.RingedSpace.inverseImageArrow.mapIso φ

/-- The naturality square of the unit `AlgebraicGeometry.Scheme.Hom.arrowUnit` at `φ`. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.arrowLeftIso_inv_comp_arrowUnit :
    (Stacks.AlgebraicGeometry.Scheme.Hom.arrowLeftIso f f' φ).inv ≫ Stacks.AlgebraicGeometry.Scheme.Hom.arrowUnit f =
      Stacks.AlgebraicGeometry.Scheme.Hom.arrowUnit f' ≫ (Stacks.AlgebraicGeometry.Scheme.Hom.arrowInverseImageIso f f' φ).inv :=
  Stacks.AlgebraicGeometry.RingedSpace.inverseImageArrowUnit.naturality φ.inv

/-- Restriction of scalars is the pushforward along the unit of the arrow. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.scalarRestriction_eq_modulePushforward :
    Stacks.AlgebraicGeometry.Scheme.Hom.scalarRestriction f = modulePushforward (Stacks.AlgebraicGeometry.Scheme.Hom.arrowUnit f) := rfl

/-- Pushforward along the unit of the arrow preserves finite limits. -/
instance _root_.Stacks.AlgebraicGeometry.Scheme.Hom.preservesFiniteLimits_modulePushforward_arrowUnit :
    PreservesFiniteLimits (modulePushforward (Stacks.AlgebraicGeometry.Scheme.Hom.arrowUnit f)) :=
  Stacks.AlgebraicGeometry.Scheme.Hom.preservesFiniteLimits_scalarRestriction f

/-- Pushforward along the unit of the arrow preserves finite colimits. -/
instance _root_.Stacks.AlgebraicGeometry.Scheme.Hom.preservesFiniteColimits_modulePushforward_arrowUnit :
    PreservesFiniteColimits (modulePushforward (Stacks.AlgebraicGeometry.Scheme.Hom.arrowUnit f)) :=
  Stacks.AlgebraicGeometry.Scheme.Hom.preservesFiniteColimits_scalarRestriction f

/-- Derived restriction of scalars is the derived pushforward along the unit. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.derivedScalarRestriction_eq_mapDerivedCategory :
    Stacks.AlgebraicGeometry.Scheme.Hom.derivedScalarRestriction f = (modulePushforward (Stacks.AlgebraicGeometry.Scheme.Hom.arrowUnit f)).mapDerivedCategory := rfl

/-- Pullback along the source leg of `φ` followed by pushforward along the unit of `f` is
pushforward along the unit of `f'` followed by pullback along the induced isomorphism of
inverse-image ringed spaces. -/
def _root_.Stacks.AlgebraicGeometry.Scheme.Hom.scalarRestrictionPullbackIso :
    modulePullback (Stacks.AlgebraicGeometry.Scheme.Hom.arrowLeftIso f f' φ).hom ⋙ modulePushforward (Stacks.AlgebraicGeometry.Scheme.Hom.arrowUnit f) ≅
      modulePushforward (Stacks.AlgebraicGeometry.Scheme.Hom.arrowUnit f') ⋙ modulePullback (Stacks.AlgebraicGeometry.Scheme.Hom.arrowInverseImageIso f f' φ).hom := by
  exact Functor.isoWhiskerRight (modulePullbackIsoPushforwardInv (Stacks.AlgebraicGeometry.Scheme.Hom.arrowLeftIso f f' φ)) _ ≪≫
    Stacks.RingedSpace.modulePushforwardComp (Stacks.AlgebraicGeometry.Scheme.Hom.arrowLeftIso f f' φ).inv (Stacks.AlgebraicGeometry.Scheme.Hom.arrowUnit f) ≪≫
    eqToIso (congrArg modulePushforward (Stacks.AlgebraicGeometry.Scheme.Hom.arrowLeftIso_inv_comp_arrowUnit f f' φ)) ≪≫
    (Stacks.RingedSpace.modulePushforwardComp (Stacks.AlgebraicGeometry.Scheme.Hom.arrowUnit f')
      (Stacks.AlgebraicGeometry.Scheme.Hom.arrowInverseImageIso f f' φ).inv).symm ≪≫
    Functor.isoWhiskerLeft _ (modulePullbackIsoPushforwardInv (Stacks.AlgebraicGeometry.Scheme.Hom.arrowInverseImageIso f f' φ)).symm

/-- Derived pushforward along the unit of `f` after derived pullback along the source leg of `φ`
is derived pullback along the induced isomorphism of inverse-image ringed spaces after derived
pushforward along the unit of `f'`. -/
def _root_.Stacks.AlgebraicGeometry.Scheme.Hom.derivedMatchingIso'
    (E : DerivedCategory (SheafOfModules.{u} (Stacks.structureSheafRing X'.toRingedSpace))) :
    (modulePushforward (Stacks.AlgebraicGeometry.Scheme.Hom.arrowUnit f)).mapDerivedCategory.obj
        ((derivedPullback (Stacks.AlgebraicGeometry.Scheme.Hom.arrowLeftIso f f' φ).hom).obj E) ≅
      (derivedPullback (Stacks.AlgebraicGeometry.Scheme.Hom.arrowInverseImageIso f f' φ).hom).obj
        ((modulePushforward (Stacks.AlgebraicGeometry.Scheme.Hom.arrowUnit f')).mapDerivedCategory.obj E) := by
  exact (modulePushforward (Stacks.AlgebraicGeometry.Scheme.Hom.arrowUnit f)).mapDerivedCategory.mapIso
      ((Stacks.Cohomology.DerivedPullbackAlongIso.derivedPullbackIsoMapDerivedCategory
        (Stacks.AlgebraicGeometry.Scheme.Hom.arrowLeftIso f f' φ)).app E) ≪≫
    Stacks.AlgebraicGeometry.Scheme.Hom.derivedSquareOfNatIso E (modulePullback (Stacks.AlgebraicGeometry.Scheme.Hom.arrowLeftIso f f' φ).hom)
      (modulePushforward (Stacks.AlgebraicGeometry.Scheme.Hom.arrowUnit f)) (modulePushforward (Stacks.AlgebraicGeometry.Scheme.Hom.arrowUnit f'))
      (modulePullback (Stacks.AlgebraicGeometry.Scheme.Hom.arrowInverseImageIso f f' φ).hom)
      (Stacks.AlgebraicGeometry.Scheme.Hom.scalarRestrictionPullbackIso f f' φ) ≪≫
    (Stacks.Cohomology.DerivedPullbackAlongIso.derivedPullbackIsoMapDerivedCategory
      (Stacks.AlgebraicGeometry.Scheme.Hom.arrowInverseImageIso f f' φ)).symm.app
      ((modulePushforward (Stacks.AlgebraicGeometry.Scheme.Hom.arrowUnit f')).mapDerivedCategory.obj E)

/-- Derived restriction of scalars along `f` after derived pullback along the source leg of `φ`
is derived pullback along the induced isomorphism of inverse-image ringed spaces after derived
restriction of scalars along `f'`. -/
def _root_.Stacks.AlgebraicGeometry.Scheme.Hom.derivedMatchingIso (E : DerivedCategory (OXMod.{u, u} X'.toRingedSpace)) :
    (Stacks.AlgebraicGeometry.Scheme.Hom.derivedScalarRestriction f).obj ((derivedPullback (Stacks.AlgebraicGeometry.Scheme.Hom.arrowLeftIso f f' φ).hom).obj E) ≅
      (derivedPullback (Stacks.AlgebraicGeometry.Scheme.Hom.arrowInverseImageIso f f' φ).hom).obj
        ((Stacks.AlgebraicGeometry.Scheme.Hom.derivedScalarRestriction f').obj E) := by
  rw [Stacks.AlgebraicGeometry.Scheme.Hom.derivedScalarRestriction_eq_mapDerivedCategory f,
    Stacks.AlgebraicGeometry.Scheme.Hom.derivedScalarRestriction_eq_mapDerivedCategory f']
  exact Stacks.AlgebraicGeometry.Scheme.Hom.derivedMatchingIso' f f' φ E


/-! ### Relative perfectness across the square, with no hypothesis -/

/-- Relative perfectness in the sense of Stacks 0DI0 transports across an isomorphism of arrows of
ringed spaces. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.isPerfectRelativeTo_arrowIso_iff [Flat f] [LocallyOfFinitePresentation f] [Flat f']
    [LocallyOfFinitePresentation f'] [CompactSpace X.carrier]
    (E : DerivedCategory (OXMod.{u, u} X'.toRingedSpace)) :
    (Stacks.AlgebraicGeometry.Scheme.Hom.IsPerfectRelativeTo f (Stacks.AlgebraicGeometry.RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily
        (Stacks.AlgebraicGeometry.RingedSpace.inverseImage S.toRingedSpace f.base))
        ((derivedPullback (Stacks.AlgebraicGeometry.Scheme.Hom.arrowLeftIso f f' φ).hom).obj E)) ↔
      (Stacks.AlgebraicGeometry.Scheme.Hom.IsPerfectRelativeTo f'
        (Stacks.AlgebraicGeometry.RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily
          (Stacks.AlgebraicGeometry.RingedSpace.inverseImage S'.toRingedSpace f'.base)) E) :=
  Stacks.AlgebraicGeometry.Scheme.Hom.isPerfectRelativeTo_derivedPullback_iso_iff f f' (Stacks.AlgebraicGeometry.Scheme.Hom.arrowLeftIso f f' φ)
    (Stacks.AlgebraicGeometry.Scheme.Hom.arrowInverseImageIso f f' φ) E (Stacks.AlgebraicGeometry.Scheme.Hom.derivedMatchingIso f f' φ E)


/-! ### The affine case, read on spectra -/

/-- The isomorphism of arrows of ringed spaces between a morphism of affine schemes and the
spectrum of its map on global sections, given by `AlgebraicGeometry.Scheme.isoSpec`. -/
def _root_.Stacks.AlgebraicGeometry.Scheme.Hom.ringedArrowIsoSpec (g : X ⟶ S) [IsAffine X] [IsAffine S] :
    Stacks.AlgebraicGeometry.Scheme.Hom.ringedArrow g ≅ Stacks.AlgebraicGeometry.Scheme.Hom.ringedArrow (Spec.map g.appTop) :=
  Arrow.isoMk (Stacks.AlgebraicGeometry.Scheme.forgetToRingedSpace.mapIso X.isoSpec)
    (Stacks.AlgebraicGeometry.Scheme.forgetToRingedSpace.mapIso S.isoSpec) (by
      change Stacks.AlgebraicGeometry.Scheme.forgetToRingedSpace.map X.isoSpec.hom ≫
          Stacks.AlgebraicGeometry.Scheme.forgetToRingedSpace.map (Spec.map g.appTop) =
        Stacks.AlgebraicGeometry.Scheme.forgetToRingedSpace.map g ≫ Stacks.AlgebraicGeometry.Scheme.forgetToRingedSpace.map S.isoSpec.hom
      rw [← Stacks.AlgebraicGeometry.Scheme.forgetToRingedSpace.map_comp, ← Stacks.AlgebraicGeometry.Scheme.forgetToRingedSpace.map_comp]
      exact congrArg Stacks.AlgebraicGeometry.Scheme.forgetToRingedSpace.map (Scheme.toSpecΓ_naturality g).symm)

/-- The left leg of that square is `AlgebraicGeometry.Scheme.isoSpec` on the source. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.arrowLeftIso_ringedArrowIsoSpec (g : X ⟶ S) [IsAffine X] [IsAffine S] :
    Stacks.AlgebraicGeometry.Scheme.Hom.arrowLeftIso g (Spec.map g.appTop) (Stacks.AlgebraicGeometry.Scheme.Hom.ringedArrowIsoSpec g) =
      Stacks.AlgebraicGeometry.Scheme.forgetToRingedSpace.mapIso X.isoSpec :=
  Iso.ext rfl

/-- A morphism of affine schemes is relatively perfect at the pullback of `E` along
`AlgebraicGeometry.Scheme.isoSpec` exactly when the spectrum of its map on global sections is
relatively perfect at `E`. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.isPerfectRelativeTo_isoSpec_iff_unconditional (g : X ⟶ S) [IsAffine X] [IsAffine S]
    [Flat g] [LocallyOfFinitePresentation g] [Flat (Spec.map g.appTop)]
    [LocallyOfFinitePresentation (Spec.map g.appTop)] [CompactSpace X.carrier]
    (E : DerivedCategory (OXMod.{u, u} (Spec Γ(X, ⊤)).toRingedSpace)) :
    (Stacks.AlgebraicGeometry.Scheme.Hom.IsPerfectRelativeTo g (Stacks.AlgebraicGeometry.RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily
        (Stacks.AlgebraicGeometry.RingedSpace.inverseImage S.toRingedSpace g.base))
        ((derivedPullback (Stacks.AlgebraicGeometry.Scheme.forgetToRingedSpace.mapIso X.isoSpec).hom).obj E)) ↔
      (Stacks.AlgebraicGeometry.Scheme.Hom.IsPerfectRelativeTo (Spec.map g.appTop)
        (Stacks.AlgebraicGeometry.RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily
          (Stacks.AlgebraicGeometry.RingedSpace.inverseImage (Spec Γ(S, ⊤)).toRingedSpace (Spec.map g.appTop).base)) E) := by
  simp only [← Stacks.AlgebraicGeometry.Scheme.Hom.arrowLeftIso_ringedArrowIsoSpec g]
  exact Stacks.AlgebraicGeometry.Scheme.Hom.isPerfectRelativeTo_arrowIso_iff g (Spec.map g.appTop) (Stacks.AlgebraicGeometry.Scheme.Hom.ringedArrowIsoSpec g) E

end AlgebraicGeometry.Scheme.Hom

end
