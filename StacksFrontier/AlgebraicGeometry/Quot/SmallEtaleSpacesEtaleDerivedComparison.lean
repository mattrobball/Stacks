module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ULiftFiniteColimits
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.UniverseLiftFunctor
public import StacksFrontier.Algebra.Homology.DerivedCategory.DerivedCategoryBTransport
public import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.NatIsoSquare
public import StacksFrontier.AlgebraicGeometry.Quot.ComplexesStackCechDescentInterface
public import StacksFrontier.AlgebraicGeometry.Quot.DerivedPullbackPseudofunctor
public import StacksFrontier.AlgebraicGeometry.Spaces.PseudoCoherentCohomologyUnconditional
public import StacksFrontier.AlgebraicGeometry.Spaces.SpacesEtaleModulePullbackFlatExact
public import StacksFrontier.AlgebraicGeometry.Spaces.SpacesEtaleRingedToposHomComp
public import StacksFrontier.AlgebraicGeometry.Spaces.Topologies.BigEtaleAssociatedModulePullback
public import StacksFrontier.AlgebraicGeometry.Spaces.Topologies.BigEtaleSpaceSiteOfFppfSite
public import StacksFrontier.AlgebraicGeometry.Spaces.Topologies.SpacesEtaleModulePullbackComparison
public import StacksFrontier.AlgebraicGeometry.Spaces.Topologies.SpacesEtaleModuleQuasicoherent
public import StacksFrontier.AlgebraicGeometry.Spaces.Topologies.SpacesEtaleSmallQuasiIsoSubcomplex

/-!
# The small étale and the spaces-étale derived categories of modules

Let `X` be an algebraic space over a scheme `S`. Modules on the small étale site of `X` have
sections in `Type u` (`AlgebraicGeometry.Space.derivedModules`, on which the derived pullback
`AlgebraicGeometry.Space.smallEtaleDerivedPullbackData` lives), while modules on the spaces-étale
site of `X` have sections in `Type (u + 1)` (the setting of Stacks 0DHF, in
`AlgebraicGeometry.Space` the theorem
`SimplicialSpacesEtaleSite.isWeakSerreClass_and_derivedPullback_equivalence`). This file
compares the two derived categories through the transport
`ι = AlgebraicGeometry.Space.toSpacesEtaleModules` of Stacks 03G1, which lifts the module sections
one universe and extends along the comparison of sites, and compares the two derived pullbacks
along it.

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleSpacesEtaleDerivedFunctor`: the derived functor
  `Φ_X : D(𝒪_X) ⥤ D(𝒪_{X, spaces-étale})` of the exact functor `ι`.
* `AlgebraicGeometry.Space.smallEtaleSpacesEtaleDerivedPullComparison`: the comparison
  `ε'_f : Φ_Y ⋙ Lf_{spaces}^* ⟶ Lf^* ⋙ Φ_X` of the two derived pullbacks, from the universal
  property of the left derived functor `Lf^* ⋙ Φ_X`.
* `AlgebraicGeometry.Space.spacesEtalePullbackToSpacesEtaleModulesHom`: the intertwining
  `f_{spaces}^* ∘ ι_Y ⟶ ι_X ∘ f^*` of the underived pullbacks, as the mate of the intertwining of
  the direct images.
* `AlgebraicGeometry.Space.SpacesEtaleSmallQuasiIsoSubcomplex`: the sheaf-site Löwenheim–Skolem
  statement (Stacks 0GYY for the spaces-étale topology) through which the full faithfulness and
  the essential image of `Φ` are reached; it holds,
  `AlgebraicGeometry.Space.spacesEtaleSmallQuasiIsoSubcomplex`.

## Main results

* `AlgebraicGeometry.Space.preservesFiniteLimits_toSpacesEtaleModules` and
  `AlgebraicGeometry.Space.preservesFiniteColimits_toSpacesEtaleModules`: `ι` is exact.
* `AlgebraicGeometry.Space.nonempty_smallEtaleSpacesEtaleDerivedFunctor_shift_iso` and
  `AlgebraicGeometry.Space.derivedCategoryB_smallEtaleSpacesEtaleDerivedFunctor_obj`: `Φ_X`
  commutes with the shifts and carries pseudo-coherent objects to complexes with quasi-coherent
  cohomology.
* `AlgebraicGeometry.Space.isIso_smallEtaleSpacesEtaleDerivedPullComparison_of_isFlat`: along a
  flat morphism `ε'_f` is an isomorphism.
* `AlgebraicGeometry.Space.spacesEtalePullbackToSpacesEtaleModulesHom_comp_app'`: the
  intertwining of the underived pullbacks is compatible with the composition comparisons.

## Implementation notes

The derived categories are the standard models `CategoryTheory.HasDerivedCategory.standard`,
which is the model `AlgebraicGeometry.Space.derivedModules` and the derived pullback of
`Stacks.Cohomology.DerivedPullbackOfToposHom` are built in. It is supplied explicitly or by
local instances for these specific categories at the default priority.

The comparison of the pullbacks is stated for the algebraic spaces of an arbitrary big étale
site of algebraic spaces `T`, with `B = T.fppfSite`, the form in which the comparisons of
`StacksFrontier.AlgebraicGeometry.Spaces.Topologies.SpacesEtaleModulePullbackComparison` are proved;
the transport `ι` is read with its target over the ringed topos of the spaces-étale site
(`AlgebraicGeometry.Space.toSpacesEtaleRingedToposModules`), the form the morphisms of
spaces-étale ringed topoi are stated over.

## References

* [Stacks Project, Tag 03G1](https://stacks.math.columbia.edu/tag/03G1)
* [Stacks Project, Tag 08JL](https://stacks.math.columbia.edu/tag/08JL)
* [Stacks Project, Tag 0D6D](https://stacks.math.columbia.edu/tag/0D6D)
* [Stacks Project, Tag 0DHF](https://stacks.math.columbia.edu/tag/0DHF)
* [Stacks Project, Tag 0GYY](https://stacks.math.columbia.edu/tag/0GYY)
-/

attribute [local instance] Stacks.AlgebraicGeometry.Space.additive_toSpacesEtaleModules
attribute [local instance]
  Stacks.AlgebraicGeometry.Space.hasLeftDerivedFunctor_pullbackOnHomotopy_spacesEtaleRingedToposHom
attribute [local instance] Stacks.AlgebraicGeometry.Space.modulePullbackDataTopos_additive
attribute [local instance 10000] Stacks.AlgebraicGeometry.Space.modules_abelian
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify_over
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_hasWeakSheafify_over
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective_over

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

/-! ### The universe lift over the lifted structure sheaf is exact -/

namespace Stacks.SheafOfModules.CoherentLift

universe u v w

variable (X : AlgebraicGeometry.RingedSite.{u, v, w})

attribute [local implicit_reducible] liftRingedSite

/-- The universe lift of sheaves of modules, read on the underlying sheaves of abelian groups, is
the universe lift of abelian sheaves. -/
theorem liftModuleFunctor_comp_toSheaf :
    liftModuleFunctor.{u, v, w} X ⋙ _root_.SheafOfModules.toSheaf.{max u v w}
        (Stacks.SheafOfModules.Tensor.ringSheaf (liftRingedSite.{u, v, w} X).O) =
      _root_.SheafOfModules.toSheaf.{w} (Stacks.SheafOfModules.Tensor.ringSheaf X.O) ⋙
        sheafCompose X.J AddCommGrpCat.uliftFunctor.{max u v, w} :=
  rfl

/-- **The universe lift of sheaves of modules over the lifted structure sheaf is left exact.**
Finite limits of sheaves of modules are computed on the underlying presheaves of abelian groups,
where the lift is postcomposition with `AddCommGrpCat.uliftFunctor`. -/
theorem preservesFiniteLimits_liftModuleFunctor :
    PreservesFiniteLimits (liftModuleFunctor.{u, v, w} X) := by
  let G := _root_.SheafOfModules.forget.{max u v w}
      (Stacks.SheafOfModules.Tensor.ringSheaf (liftRingedSite.{u, v, w} X).O) ⋙
    PresheafOfModules.toPresheaf _
  have : PreservesFiniteLimits (liftModuleFunctor.{u, v, w} X ⋙ G) := by
    change PreservesFiniteLimits
      ((_root_.SheafOfModules.forget.{w} (Stacks.SheafOfModules.Tensor.ringSheaf X.O) ⋙
          PresheafOfModules.toPresheaf _) ⋙
        (Functor.whiskeringRight _ AddCommGrpCat.{w} AddCommGrpCat.{max u v w}).obj
          AddCommGrpCat.uliftFunctor.{max u v, w})
    infer_instance
  exact preservesFiniteLimits_of_reflects_of_preserves _ G

/-- **The universe lift of sheaves of modules over the lifted structure sheaf is right exact.**
Read through `SheafOfModules.toSheaf`, which preserves and reflects finite colimits, it is the
universe lift of abelian sheaves, which commutes with sheafification. -/
theorem preservesFiniteColimits_liftModuleFunctor
    [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify X.J AddCommGrpCat.{max u v w}]
    [X.J.WEqualsLocallyBijective AddCommGrpCat.{max u v w}] :
    PreservesFiniteColimits (liftModuleFunctor.{u, v, w} X) := by
  have : HasSheafify (liftRingedSite.{u, v, w} X).J AddCommGrpCat.{max u v w} :=
    ‹HasSheafify X.J AddCommGrpCat.{max u v w}›
  have : (liftRingedSite.{u, v, w} X).J.WEqualsLocallyBijective AddCommGrpCat.{max u v w} :=
    ‹X.J.WEqualsLocallyBijective AddCommGrpCat.{max u v w}›
  let G := _root_.SheafOfModules.toSheaf.{max u v w}
    (Stacks.SheafOfModules.Tensor.ringSheaf (liftRingedSite.{u, v, w} X).O)
  have : PreservesFiniteColimits (liftModuleFunctor.{u, v, w} X ⋙ G) := by
    rw [liftModuleFunctor_comp_toSheaf]
    have := Stacks.SheafOfModules.toSheaf_preservesFiniteColimits.{w}
      (Stacks.SheafOfModules.Tensor.ringSheaf X.O)
    have : PreservesColimitsOfSize.{w, w}
        (sheafCompose X.J AddCommGrpCat.uliftFunctor.{max u v, w}) :=
      Stacks.Sheaves.UniverseLift.sheafCompose_uliftFunctor_preservesColimits
    have : PreservesColimitsOfSize.{0, 0}
        (sheafCompose X.J AddCommGrpCat.uliftFunctor.{max u v, w}) :=
      preservesSmallestColimits_of_preservesColimits _
    infer_instance
  have := Stacks.SheafOfModules.toSheaf_reflectsFiniteColimits.{max u v w}
    (Stacks.SheafOfModules.Tensor.ringSheaf (liftRingedSite.{u, v, w} X).O)
  exact preservesFiniteColimits_of_reflects_of_preserves _ G

end Stacks.SheafOfModules.CoherentLift

namespace AlgebraicGeometry.Space

universe u

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The transport `ι` is exact -/

/-- **`ι` is left exact**: the universe lift is, and the second step is an equivalence. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.preservesFiniteLimits_toSpacesEtaleModules (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) :
    PreservesFiniteLimits (Stacks.AlgebraicGeometry.Space.toSpacesEtaleModules B S hS X) := by
  have := Stacks.SheafOfModules.CoherentLift.preservesFiniteLimits_liftModuleFunctor.{u + 1, u, u}
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property)
  unfold Stacks.AlgebraicGeometry.Space.toSpacesEtaleModules
  infer_instance

/-- **`ι` is right exact**: the universe lift is, and the second step is an equivalence. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.preservesFiniteColimits_toSpacesEtaleModules (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) :
    PreservesFiniteColimits (Stacks.AlgebraicGeometry.Space.toSpacesEtaleModules B S hS X) := by
  have := Stacks.Cohomology.SiteModules.site_hasSheafify_addCommGrp.{u + 1, u, u + 1}
    (J := (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property).J)
  have := Stacks.Cohomology.SiteModules.site_wEqualsLocallyBijective_addCommGrp.{u + 1, u, u + 1}
    (J := (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property).J)
  have := Stacks.SheafOfModules.CoherentLift.preservesFiniteColimits_liftModuleFunctor.{u + 1, u, u}
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property)
  unfold Stacks.AlgebraicGeometry.Space.toSpacesEtaleModules
  infer_instance

/-- The transport `ι` of Stacks 03G1, with its target read over the ringed topos
`AlgebraicGeometry.Space.spacesEtaleRingedTopos` rather than the ringed site
`AlgebraicGeometry.Space.spacesEtaleRingedSite` (the two have the same underlying data). The
morphisms of spaces-étale ringed topoi of Stacks 0DE7 and their pullbacks and derived pullbacks
are stated over the ringed topos, so this is the form in which `ι` is composed with them. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.toSpacesEtaleRingedToposModules (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) :
    Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property ⥤ SheafOfModules.{u + 1}
      (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.spacesEtaleRingedTopos B S hS X).O) :=
  Stacks.AlgebraicGeometry.Space.toSpacesEtaleModules B S hS X

/-! ### The derived functor `Φ_X` -/

/-- **The comparison `Φ_X : D(𝒪_X) ⥤ D(𝒪_{X, spaces-étale})`**: the derived functor of the exact
transport `ι = AlgebraicGeometry.Space.toSpacesEtaleModules` of Stacks 03G1, from the derived
category of modules on the small étale site of `X` with sections in `Type u` to that of modules
on the spaces-étale site of `X` with sections in `Type (u + 1)`. -/
def _root_.Stacks.AlgebraicGeometry.Space.smallEtaleSpacesEtaleDerivedFunctor (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) :
    Stacks.AlgebraicGeometry.Space.derivedModules B S hS X ⥤ Stacks.AlgebraicGeometry.Space.spacesEtaleDerivedModules B S hS X :=
  letI : HasDerivedCategory (Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj
      X.property) := HasDerivedCategory.standard _
  letI : HasDerivedCategory (SheafOfModules.{u + 1}
      (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.spacesEtaleRingedTopos B S hS X).O)) :=
    HasDerivedCategory.standard _
  haveI := Stacks.AlgebraicGeometry.Space.preservesFiniteLimits_toSpacesEtaleModules B S hS X
  haveI := Stacks.AlgebraicGeometry.Space.preservesFiniteColimits_toSpacesEtaleModules B S hS X
  (Stacks.AlgebraicGeometry.Space.toSpacesEtaleRingedToposModules B S hS X).mapDerivedCategory

/-- **`Φ_X` commutes with the shifts**: `Φ_X(K⟦i⟧) ≅ Φ_X(K)⟦i⟧`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.nonempty_smallEtaleSpacesEtaleDerivedFunctor_shift_iso (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (K : Stacks.AlgebraicGeometry.Space.derivedModules B S hS X) (i : ℤ) :
    Nonempty ((Stacks.AlgebraicGeometry.Space.smallEtaleSpacesEtaleDerivedFunctor B S hS X).obj (K⟦i⟧) ≅
      ((Stacks.AlgebraicGeometry.Space.smallEtaleSpacesEtaleDerivedFunctor B S hS X).obj K)⟦i⟧) := by
  let : HasDerivedCategory (Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) := HasDerivedCategory.standard _
  let : HasDerivedCategory (SheafOfModules.{u + 1}
      (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.spacesEtaleRingedTopos B S hS X).O)) :=
    HasDerivedCategory.standard _
  have := Stacks.AlgebraicGeometry.Space.preservesFiniteLimits_toSpacesEtaleModules B S hS X
  have := Stacks.AlgebraicGeometry.Space.preservesFiniteColimits_toSpacesEtaleModules B S hS X
  exact ⟨((Stacks.AlgebraicGeometry.Space.toSpacesEtaleRingedToposModules B S hS X).mapDerivedCategory.commShiftIso i).app K⟩

/-- **`Φ_X` carries a pseudo-coherent object to a complex with quasi-coherent cohomology**: a
pseudo-coherent object of `D(𝒪_X)` has quasi-coherent cohomology sheaves (Stacks 08JL), `ι`
preserves quasi-coherence, and the cohomology of `Φ_X(K)` is `ι` of that of `K`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.derivedCategoryB_smallEtaleSpacesEtaleDerivedFunctor_obj (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (K : Stacks.AlgebraicGeometry.Space.derivedModules B S hS X)
    (hK : letI : HasDerivedCategory (Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) :=
        HasDerivedCategory.standard _
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property).IsPseudoCoherent K) :
    @Stacks.DerivedCategoryB.derivedCategoryB _ _ _ (HasDerivedCategory.standard _)
      (Stacks.SheafOfModules.isQuasicoherentOnSite.{u + 1, u + 1, u + 1, u + 1}
        (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.spacesEtaleRingedTopos B S hS X).O))
      ((Stacks.AlgebraicGeometry.Space.smallEtaleSpacesEtaleDerivedFunctor B S hS X).obj K) := by
  let : HasDerivedCategory (Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) := HasDerivedCategory.standard _
  let : HasDerivedCategory (SheafOfModules.{u + 1}
      (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.spacesEtaleRingedTopos B S hS X).O)) :=
    HasDerivedCategory.standard _
  have := Stacks.AlgebraicGeometry.Space.preservesFiniteLimits_toSpacesEtaleModules B S hS X
  have := Stacks.AlgebraicGeometry.Space.preservesFiniteColimits_toSpacesEtaleModules B S hS X
  exact Stacks.DerivedCategoryB.derivedCategoryB_mapDerivedCategory_obj
    (Stacks.AlgebraicGeometry.Space.toSpacesEtaleRingedToposModules B S hS X)
    (Stacks.SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      ((Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property).O))) _
    (fun M hM => by
      have : (Stacks.SheafOfModules.IsQuasicoherentOnSite M) := hM
      exact Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_toSpacesEtaleModules B S hS X M)
    (Stacks.AlgebraicGeometry.Space.derivedCategoryB_of_isPseudoCoherent_unconditional B S hS X.obj X.property K hK)

/-! ### The sheaf-site Löwenheim–Skolem statement -/

/-- **Small quasi-isomorphic subcomplexes on the spaces-étale sites** (Stacks 0GYY for the
spaces-étale topology): every complex of modules on the spaces-étale site of
an algebraic space, with sections in `Type (u + 1)`, whose cohomology sheaves have `u`-small
sections, receives a quasi-isomorphism from a complex all of whose terms have `u`-small sections.
By `AlgebraicGeometry.Space.toSpacesEtaleModules_full_faithful_essImage` the terms of such a
complex are in the essential image of `ι`; this is the input for the full faithfulness and the
essential image of `Φ`. -/
def _root_.Stacks.AlgebraicGeometry.Space.SpacesEtaleSmallQuasiIsoSubcomplex : Prop :=
  ∀ (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (M : CochainComplex (SheafOfModules.{u + 1}
      (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.spacesEtaleRingedSite B S hS X).O)) ℤ),
    (∀ (n : ℤ) (V : (Stacks.AlgebraicGeometry.Space.SpacesEtale B S hS X)ᵒᵖ), Small.{u} ((M.homology n).val.obj V)) →
    ∃ (M' : CochainComplex (SheafOfModules.{u + 1}
        (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.spacesEtaleRingedSite B S hS X).O)) ℤ)
      (i : M' ⟶ M), QuasiIso i ∧
      ∀ (n : ℤ) (V : (Stacks.AlgebraicGeometry.Space.SpacesEtale B S hS X)ᵒᵖ), Small.{u} ((M'.X n).val.obj V)

/-- **Small quasi-isomorphic subcomplexes on the spaces-étale sites hold**: this is
`AlgebraicGeometry.Space.spacesEtale_exists_small_quasiIso_subcomplex`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.spacesEtaleSmallQuasiIsoSubcomplex : Stacks.AlgebraicGeometry.Space.SpacesEtaleSmallQuasiIsoSubcomplex B S hS :=
  fun X M h => Stacks.AlgebraicGeometry.Space.spacesEtale_exists_small_quasiIso_subcomplex B S hS X M h

end AlgebraicGeometry.Space

namespace AlgebraicGeometry.Space

universe u

variable {S : Scheme.{u}} {T : Stacks.AlgebraicGeometry.BigEtaleSpaceSite S}

/-! ### The two pullbacks along a morphism of spaces-étale ringed topoi -/

section Bridge


/-- The morphism of ringed sites underlying the morphism of spaces-étale ringed topoi of a
morphism of algebraic spaces: base change of the spaces-étale sites, with the pullback of global
regular functions along the projections. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.spacesEtaleRingedSiteHomOfHom {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces T.fppfSite S T.fppf_mem} (f : X ⟶ Y) :
    Stacks.AlgebraicGeometry.RingedSite.Hom (Stacks.AlgebraicGeometry.Space.spacesEtaleRingedTopos T.fppfSite S T.fppf_mem X)
      (Stacks.AlgebraicGeometry.Space.spacesEtaleRingedTopos T.fppfSite S T.fppf_mem Y) :=
  Stacks.AlgebraicGeometry.RingedSite.Hom.ofRingedToposSiteHom
    (Stacks.AlgebraicGeometry.BigEtaleSpaceSite.smallEtaleRingedSiteHom (T) f)
    (Stacks.AlgebraicGeometry.Space.spacesBaseChange_isMorphismOfSites T.fppfSite S T.fppf_mem f)

/-- The morphism of spaces-étale ringed topoi of Stacks 0DE7 is the morphism of ringed topoi of
`spacesEtaleRingedSiteHomOfHom`, on the nose. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.spacesEtaleRingedToposHom_eq_ringedToposHom {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces T.fppfSite S T.fppf_mem}
    (f : X ⟶ Y) :
    Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.spacesEtaleRingedToposHom f =
      (Stacks.AlgebraicGeometry.Space.spacesEtaleRingedSiteHomOfHom f).ringedToposHom :=
  rfl

/-- **The pullback of modules along the morphism of spaces-étale ringed topoi of Stacks 0DE7 is
the pullback along the site-presented morphism** `f_{small}` of
`AlgebraicGeometry.BigEtaleSpaceSite.smallEtaleRingedSiteHom`: both are left adjoints of the
same pushforward (`AlgebraicGeometry.RingedSite.Hom.pullbackModulesToposIso`). -/
def _root_.Stacks.AlgebraicGeometry.Space.spacesEtalePullbackModulesIsoPullbackTopos {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces T.fppfSite S T.fppf_mem}
    (f : X ⟶ Y) :
    (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.spacesEtaleRingedToposHom f).toModulesHom.pullbackModules ≅
      (Stacks.AlgebraicGeometry.BigEtaleSpaceSite.smallEtaleRingedSiteHom (T) f).pullbackTopos :=
  eqToIso (congrArg (fun φ => φ.pullbackModules)
      (Stacks.AlgebraicGeometry.RingedToposHom.toModulesHom_eq_toRingedToposModulesHom
        (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.spacesEtaleRingedToposHom f))) ≪≫
    (Stacks.AlgebraicGeometry.Space.spacesEtaleRingedSiteHomOfHom f).pullbackModulesToposIso

end Bridge

/-! ### The composition comparisons of the spaces-étale pullbacks -/

section Composition

/-- The comparison of the left adjoints `L₂ ≅ L₁` of two isomorphic right adjoints `R₂ ≅ R₁`, the
first adjunction being transported along the isomorphism, has the inverse of that isomorphism
as its conjugate.  This is `Stacks.Mates.conjugateEquiv_leftAdjointUniq_ofNatIsoRight_hom` with
the two adjunctions in the other order. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.conjugateEquiv_leftAdjointUniq_ofNatIsoRight_left_hom {C₀ C₁ : Type*} [Category C₀]
    [Category C₁] {L₁ L₂ : C₀ ⥤ C₁} {R₁ R₂ : C₁ ⥤ C₀} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (e : R₂ ≅ R₁) :
    conjugateEquiv adj₁ adj₂ (Adjunction.leftAdjointUniq (adj₂.ofNatIsoRight e) adj₁).hom =
      e.inv := by
  have hY := Stacks.Mates.conjugateEquiv_leftAdjointUniq_ofNatIsoRight_hom adj₁ adj₂ e
  have hXY : (Adjunction.leftAdjointUniq (adj₂.ofNatIsoRight e) adj₁).hom =
      (Adjunction.leftAdjointUniq adj₁ (adj₂.ofNatIsoRight e)).inv := by
    rw [← Iso.comp_hom_eq_id, Adjunction.leftAdjointUniq_trans, Adjunction.leftAdjointUniq_refl]
  rw [hXY]
  have h := conjugateEquiv_comp adj₁ adj₂ adj₁
    (Adjunction.leftAdjointUniq adj₁ (adj₂.ofNatIsoRight e)).inv
    (Adjunction.leftAdjointUniq adj₁ (adj₂.ofNatIsoRight e)).hom
  rw [Iso.hom_inv_id, conjugateEquiv_id, hY] at h
  rw [← Iso.comp_hom_eq_id e]
  exact h

/-- The conjugate of a composite of two comparisons of left adjoints of the kind of
`conjugateEquiv_leftAdjointUniq_ofNatIsoRight_left_hom`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.conjugateEquiv_leftAdjointUniq_ofNatIsoRight_comp_hom {C₀ C₁ : Type*} [Category C₀]
    [Category C₁] {L₁ L₂ L₃ : C₀ ⥤ C₁} {R₁ R₂ R₃ : C₁ ⥤ C₀} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (adj₃ : L₃ ⊣ R₃) (e : R₃ ≅ R₂) (e' : R₂ ≅ R₁) :
    conjugateEquiv adj₁ adj₃ ((Adjunction.leftAdjointUniq (adj₃.ofNatIsoRight e) adj₂).hom ≫
        (Adjunction.leftAdjointUniq (adj₂.ofNatIsoRight e') adj₁).hom) = e'.inv ≫ e.inv := by
  rw [← conjugateEquiv_comp adj₁ adj₂ adj₃, Stacks.AlgebraicGeometry.Space.conjugateEquiv_leftAdjointUniq_ofNatIsoRight_left_hom,
    Stacks.AlgebraicGeometry.Space.conjugateEquiv_leftAdjointUniq_ofNatIsoRight_left_hom]


/-- The direct image `f_{spaces,*}` of modules along the morphism of spaces-étale ringed topoi of
a morphism of algebraic spaces. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.spacesEtalePushforward {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces T.fppfSite S T.fppf_mem} (f : X ⟶ Y) :
    SheafOfModules.{u + 1}
        (Stacks.SheafOfModules.Tensor.ringSheaf
          (Stacks.AlgebraicGeometry.Space.spacesEtaleRingedTopos T.fppfSite S T.fppf_mem X).O) ⥤
      SheafOfModules.{u + 1}
        (Stacks.SheafOfModules.Tensor.ringSheaf
          (Stacks.AlgebraicGeometry.Space.spacesEtaleRingedTopos T.fppfSite S T.fppf_mem Y).O) :=
  Stacks.AlgebraicGeometry.RingedToposHom.pushforwardModules (X := Stacks.AlgebraicGeometry.Space.spacesEtaleRingedTopos T.fppfSite S T.fppf_mem X)
    (Y := Stacks.AlgebraicGeometry.Space.spacesEtaleRingedTopos T.fppfSite S T.fppf_mem Y)
    (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.spacesEtaleRingedToposHom f)

/-- The adjunction `f_{spaces}^* ⊣ f_{spaces,*}` of a morphism of algebraic spaces. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.spacesEtalePullbackAdjunction {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces T.fppfSite S T.fppf_mem} (f : X ⟶ Y) :
    (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.spacesEtaleRingedToposHom f).toModulesHom.pullbackModules ⊣
      Stacks.AlgebraicGeometry.Space.spacesEtalePushforward f :=
  Stacks.AlgebraicGeometry.RingedToposHom.pullbackAdjPushforwardModules
    (X := Stacks.AlgebraicGeometry.Space.spacesEtaleRingedTopos T.fppfSite S T.fppf_mem X)
    (Y := Stacks.AlgebraicGeometry.Space.spacesEtaleRingedTopos T.fppfSite S T.fppf_mem Y)
    (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.spacesEtaleRingedToposHom f)

/-- The composition comparison `f_{spaces,*} ⋙ g_{spaces,*} ≅ (f ≫ g)_{spaces,*}` of direct
images of modules on the spaces-étale sites: the composition of direct images along morphisms of
ringed topoi, followed by the 2-isomorphism of Stacks 0DE7. -/
def _root_.Stacks.AlgebraicGeometry.Space.spacesEtalePushforwardModulesCompIso {X Y Z : Stacks.AlgebraicGeometry.AlgebraicSpaces T.fppfSite S T.fppf_mem}
    (f : X ⟶ Y)
    (g : Y ⟶ Z) :
    Stacks.AlgebraicGeometry.Space.spacesEtalePushforward f ⋙ Stacks.AlgebraicGeometry.Space.spacesEtalePushforward g ≅ Stacks.AlgebraicGeometry.Space.spacesEtalePushforward (f ≫ g) :=
  (Stacks.AlgebraicGeometry.RingedToposHom.pushforwardModulesCompIso (X := Stacks.AlgebraicGeometry.Space.spacesEtaleRingedTopos T.fppfSite S T.fppf_mem X)
      (Y := Stacks.AlgebraicGeometry.Space.spacesEtaleRingedTopos T.fppfSite S T.fppf_mem Y)
      (Z := Stacks.AlgebraicGeometry.Space.spacesEtaleRingedTopos T.fppfSite S T.fppf_mem Z)
      (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.spacesEtaleRingedToposHom f)
      (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.spacesEtaleRingedToposHom g)).symm ≪≫
    (Stacks.AlgebraicGeometry.Space.spacesEtaleRingedToposHomCompTwoIsoSpacesEtaleRingedToposHomComp f
      g).pushforwardModulesIso.symm

/-- **The composition comparison of the spaces-étale pullbacks is the comparison of left
adjoints induced by that of the direct images**: the underived compositor of the derived
pullback of Stacks 0D6D on the spaces-étale sites is
`CategoryTheory.Adjunction.leftAdjointCompIso` of `spacesEtalePushforwardModulesCompIso`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.spacesEtalePullbackCompIso_eq_leftAdjointCompIso
    {X Y Z : Stacks.AlgebraicGeometry.AlgebraicSpaces T.fppfSite S T.fppf_mem}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (Stacks.AlgebraicGeometry.RingedToposHom.pullbackModulesCompIso (X := Stacks.AlgebraicGeometry.Space.spacesEtaleRingedTopos T.fppfSite S T.fppf_mem X)
        (Y := Stacks.AlgebraicGeometry.Space.spacesEtaleRingedTopos T.fppfSite S T.fppf_mem Y)
        (Z := Stacks.AlgebraicGeometry.Space.spacesEtaleRingedTopos T.fppfSite S T.fppf_mem Z)
        (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.spacesEtaleRingedToposHom f)
        (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.spacesEtaleRingedToposHom g)).symm ≪≫
        Stacks.AlgebraicGeometry.Space.spacesEtalePullbackModulesCompIsoSpacesEtaleRingedToposHomComp f g =
      Adjunction.leftAdjointCompIso (Stacks.AlgebraicGeometry.Space.spacesEtalePullbackAdjunction g)
        (Stacks.AlgebraicGeometry.Space.spacesEtalePullbackAdjunction f) (Stacks.AlgebraicGeometry.Space.spacesEtalePullbackAdjunction (f ≫ g))
        (Stacks.AlgebraicGeometry.Space.spacesEtalePushforwardModulesCompIso f g) := by
  refine Iso.ext ((Iso.inv_eq_inv _ _).1 ?_)
  apply (conjugateEquiv ((Stacks.AlgebraicGeometry.Space.spacesEtalePullbackAdjunction g).comp (Stacks.AlgebraicGeometry.Space.spacesEtalePullbackAdjunction f))
    (Stacks.AlgebraicGeometry.Space.spacesEtalePullbackAdjunction (f ≫ g))).injective
  rw [Adjunction.conjugateEquiv_leftAdjointCompIso_inv]
  simp only [Iso.trans_inv, Iso.symm_inv,
    Stacks.AlgebraicGeometry.Space.spacesEtalePullbackModulesCompIsoSpacesEtaleRingedToposHomComp,
    Stacks.AlgebraicGeometry.Space.spacesEtalePushforwardModulesCompIso, Iso.trans_hom, Iso.symm_hom]
  unfold Stacks.AlgebraicGeometry.RingedToposHom.pullbackModulesCompIso Stacks.AlgebraicGeometry.RingedToposHom.TwoIso.pullbackModulesIso
  exact Stacks.AlgebraicGeometry.Space.conjugateEquiv_leftAdjointUniq_ofNatIsoRight_comp_hom _ _ _ _ _

end Composition

/-! ### The intertwining of the pullbacks as a mate, and its composition law -/

section Mate


/-- The comparison `f_{spaces,*} ≅ f_{small,*}` of the two presentations of the direct image of
modules along the morphism of spaces-étale ringed topoi of a morphism of algebraic spaces. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.spacesEtalePushforwardIsoPushforwardTopos {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces T.fppfSite S T.fppf_mem}
    (f : X ⟶ Y) :
    Stacks.AlgebraicGeometry.Space.spacesEtalePushforward f ≅
      (Stacks.AlgebraicGeometry.BigEtaleSpaceSite.smallEtaleRingedSiteHom (T) f).pushforwardTopos :=
  (Stacks.AlgebraicGeometry.Space.spacesEtaleRingedSiteHomOfHom f).pushforwardToposIso

/-- **`ι` intertwines the direct images**, in the presentation of the morphism of spaces-étale
ringed topoi of Stacks 0DE7: `ι_Y ∘ f_* ≅ f_{spaces,*} ∘ ι_X`. -/
def _root_.Stacks.AlgebraicGeometry.Space.spacesEtalePushforwardToSpacesEtaleModulesIso {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces T.fppfSite S T.fppf_mem}
    (f : X ⟶ Y) :
    Stacks.AlgebraicGeometry.Space.modulePushforward T.fppfSite S T.fppf_mem f ⋙
      Stacks.AlgebraicGeometry.Space.toSpacesEtaleRingedToposModules T.fppfSite S T.fppf_mem Y ≅
      Stacks.AlgebraicGeometry.Space.toSpacesEtaleRingedToposModules T.fppfSite S T.fppf_mem X ⋙ Stacks.AlgebraicGeometry.Space.spacesEtalePushforward f :=
  Stacks.AlgebraicGeometry.BigEtaleSpaceSite.toSpacesEtaleModulesPushforwardIso (T) f ≪≫
    Functor.isoWhiskerLeft _ (Stacks.AlgebraicGeometry.Space.spacesEtalePushforwardIsoPushforwardTopos f).symm

/-- **The intertwining of the inverse images**, `f_{spaces}^*(ι_Y M) ⟶ ι_X(f^*M)`: the mate of
`spacesEtalePushforwardToSpacesEtaleModulesIso`. -/
def _root_.Stacks.AlgebraicGeometry.Space.spacesEtalePullbackToSpacesEtaleModulesHom {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces T.fppfSite S T.fppf_mem}
    (f : X ⟶ Y) :
    Stacks.AlgebraicGeometry.Space.toSpacesEtaleRingedToposModules T.fppfSite S T.fppf_mem Y ⋙
        (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.spacesEtaleRingedToposHom f).toModulesHom.pullbackModules ⟶
      Stacks.AlgebraicGeometry.Space.modulePullback T.fppfSite S T.fppf_mem f ⋙
        Stacks.AlgebraicGeometry.Space.toSpacesEtaleRingedToposModules T.fppfSite S T.fppf_mem X :=
  Stacks.CategoryTheory.Adjunction.mateOfRightIso (Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction T.fppfSite S T.fppf_mem f)
    (Stacks.AlgebraicGeometry.Space.spacesEtalePullbackAdjunction f)
    (Stacks.AlgebraicGeometry.Space.spacesEtalePushforwardToSpacesEtaleModulesIso f)

/-- **The intertwining of the inverse images is an isomorphism**: `ι` is fully faithful and
`f_{spaces}^*(ι_Y M)`, isomorphic to `f_{small}^*(ι_Y M)`, is in its essential image. -/
instance _root_.Stacks.AlgebraicGeometry.Space.isIso_spacesEtalePullbackToSpacesEtaleModulesHom
    {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces T.fppfSite S T.fppf_mem}
    (f : X ⟶ Y) : IsIso (Stacks.AlgebraicGeometry.Space.spacesEtalePullbackToSpacesEtaleModulesHom f) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro F
  exact Stacks.CategoryTheory.Adjunction.isIso_mateOfRightIso_app_of_mem_essImage _ _ _
    (Stacks.AlgebraicGeometry.Space.fullyFaithfulToSpacesEtaleModules T.fppfSite S T.fppf_mem Y)
    (Stacks.AlgebraicGeometry.Space.fullyFaithfulToSpacesEtaleModules T.fppfSite S T.fppf_mem X)
    ((Stacks.AlgebraicGeometry.Space.toSpacesEtaleRingedToposModules T.fppfSite S T.fppf_mem X).essImage.prop_of_iso
      ((Stacks.AlgebraicGeometry.Space.spacesEtalePullbackModulesIsoPullbackTopos f).app _).symm
      (Stacks.AlgebraicGeometry.BigEtaleSpaceSite.mem_essImage_pullbackTopos_toSpacesEtaleModules
        (T) f F))

/-- The comparisons of the two presentations of the direct images are compatible with the two
composition comparisons. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.spacesEtalePushforwardIsoPushforwardTopos_comp
    {X Y Z : Stacks.AlgebraicGeometry.AlgebraicSpaces T.fppfSite S T.fppf_mem}
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (N : SheafOfModules.{u + 1}
      (Stacks.SheafOfModules.Tensor.ringSheaf
        (Stacks.AlgebraicGeometry.Space.spacesEtaleRingedTopos T.fppfSite S T.fppf_mem X).O)) :
    (Stacks.AlgebraicGeometry.BigEtaleSpaceSite.smallEtaleRingedSiteHomPushforwardCompIso (T) f
        g).hom.app N ≫ (Stacks.AlgebraicGeometry.Space.spacesEtalePushforwardIsoPushforwardTopos (f ≫ g)).inv.app N =
      (Stacks.AlgebraicGeometry.Space.spacesEtalePushforwardIsoPushforwardTopos g).inv.app
          ((Stacks.AlgebraicGeometry.BigEtaleSpaceSite.smallEtaleRingedSiteHom (T) f).pushforwardTopos.obj N) ≫
        (Stacks.AlgebraicGeometry.Space.spacesEtalePushforward g).map ((Stacks.AlgebraicGeometry.Space.spacesEtalePushforwardIsoPushforwardTopos f).inv.app N) ≫
        (Stacks.AlgebraicGeometry.Space.spacesEtalePushforwardModulesCompIso f g).hom.app N := by
  ext V x
  rfl

/-- **The intertwining of the direct images is compatible with composition**: the composition
comparison of Stacks 03LU transported through `ι`, followed by the intertwining for `f ≫ g`, is
the intertwinings for `g` and `f` followed by the composition comparison of the spaces-étale
direct images. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.spacesEtalePushforwardToSpacesEtaleModulesIso_comp_hom_app
    {X Y Z : Stacks.AlgebraicGeometry.AlgebraicSpaces T.fppfSite S T.fppf_mem}
    (f : X ⟶ Y) (g : Y ⟶ Z) (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} T.fppfSite S T.fppf_mem X.obj X.property) :
    (Stacks.AlgebraicGeometry.Space.toSpacesEtaleRingedToposModules T.fppfSite S T.fppf_mem Z).map
    ((Stacks.AlgebraicGeometry.Space.modulePushforwardCompIso T.fppfSite S T.fppf_mem f g).hom.app M) ≫
        (Stacks.AlgebraicGeometry.Space.spacesEtalePushforwardToSpacesEtaleModulesIso (f ≫ g)).hom.app M =
      (Stacks.AlgebraicGeometry.Space.spacesEtalePushforwardToSpacesEtaleModulesIso g).hom.app
          ((Stacks.AlgebraicGeometry.Space.modulePushforward T.fppfSite S T.fppf_mem f).obj M) ≫
        (Stacks.AlgebraicGeometry.Space.spacesEtalePushforward g).map
          ((Stacks.AlgebraicGeometry.Space.spacesEtalePushforwardToSpacesEtaleModulesIso f).hom.app M) ≫
        (Stacks.AlgebraicGeometry.Space.spacesEtalePushforwardModulesCompIso f g).hom.app
          ((Stacks.AlgebraicGeometry.Space.toSpacesEtaleRingedToposModules T.fppfSite S T.fppf_mem X).obj M) := by
  have hs := Stacks.AlgebraicGeometry.BigEtaleSpaceSite.toSpacesEtaleModulesPushforwardIso_comp_hom_app T f g M
  have hP := Stacks.AlgebraicGeometry.Space.spacesEtalePushforwardIsoPushforwardTopos_comp f g
    ((Stacks.AlgebraicGeometry.Space.toSpacesEtaleRingedToposModules T.fppfSite S T.fppf_mem X).obj M)
  have hn := (Stacks.AlgebraicGeometry.Space.spacesEtalePushforwardIsoPushforwardTopos g).inv.naturality
    ((Stacks.AlgebraicGeometry.BigEtaleSpaceSite.toSpacesEtaleModulesPushforwardIso T f).hom.app M)
  have e : ∀ {A B : Stacks.AlgebraicGeometry.AlgebraicSpaces T.fppfSite S T.fppf_mem} (k : A ⟶ B)
      (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} T.fppfSite S T.fppf_mem A.obj A.property),
      (Stacks.AlgebraicGeometry.Space.spacesEtalePushforwardToSpacesEtaleModulesIso k).hom.app M =
        (Stacks.AlgebraicGeometry.BigEtaleSpaceSite.toSpacesEtaleModulesPushforwardIso T k).hom.app M ≫
          (Stacks.AlgebraicGeometry.Space.spacesEtalePushforwardIsoPushforwardTopos k).inv.app
            ((Stacks.AlgebraicGeometry.Space.toSpacesEtaleRingedToposModules T.fppfSite S T.fppf_mem A).obj M) :=
    fun _ _ => rfl
  dsimp only [Functor.comp_obj] at hn
  rw [e (f ≫ g) M, e g, e f M, Functor.map_comp, ← Category.assoc, hs, Category.assoc,
    Category.assoc, hP, reassoc_of% hn]
  simp only [Category.assoc]

/-- The underived composition comparison `g_{spaces}^* ⋙ f_{spaces}^* ≅ (f ≫ g)_{spaces}^*` of
the spaces-étale pullbacks, the one the derived comparison of Stacks 0D6D is built from. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.spacesEtalePullbackModulesCompIso {X Y Z : Stacks.AlgebraicGeometry.AlgebraicSpaces T.fppfSite S T.fppf_mem}
    (f : X ⟶ Y)
    (g : Y ⟶ Z) :
    (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.spacesEtaleRingedToposHom g).toModulesHom.pullbackModules ⋙
        (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.spacesEtaleRingedToposHom f).toModulesHom.pullbackModules ≅
      (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.spacesEtaleRingedToposHom (f ≫ g)).toModulesHom.pullbackModules :=
  (Stacks.AlgebraicGeometry.RingedToposHom.pullbackModulesCompIso (X := Stacks.AlgebraicGeometry.Space.spacesEtaleRingedTopos T.fppfSite S T.fppf_mem X)
      (Y := Stacks.AlgebraicGeometry.Space.spacesEtaleRingedTopos T.fppfSite S T.fppf_mem Y)
      (Z := Stacks.AlgebraicGeometry.Space.spacesEtaleRingedTopos T.fppfSite S T.fppf_mem Z)
      (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.spacesEtaleRingedToposHom f)
      (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.spacesEtaleRingedToposHom g)).symm ≪≫
    Stacks.AlgebraicGeometry.Space.spacesEtalePullbackModulesCompIsoSpacesEtaleRingedToposHomComp f g

/-- **The intertwining of the inverse images is compatible with composition**, in the form of
`CategoryTheory.Adjunction.leftAdjointCompIso_hom_app_comp_mateOfRightIso_app`: for
`f : X ⟶ Y`, `g : Y ⟶ Z` and an `𝒪_Z`-module `N`, the composition comparison of the spaces-étale
pullbacks induced by that of the direct images, followed by the intertwining for `f ≫ g`, is
`f_{spaces}^*` of the intertwining for `g`, then the intertwining for `f`, then `ι` of the
composition comparison of Stacks 03LU. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.spacesEtalePullbackToSpacesEtaleModulesHom_comp_app'
    {X Y Z : Stacks.AlgebraicGeometry.AlgebraicSpaces T.fppfSite S T.fppf_mem} (f : X ⟶ Y) (g : Y ⟶ Z)
    (N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} T.fppfSite S T.fppf_mem Z.obj Z.property) :
    (Adjunction.leftAdjointCompIso (Stacks.AlgebraicGeometry.Space.spacesEtalePullbackAdjunction g)
        (Stacks.AlgebraicGeometry.Space.spacesEtalePullbackAdjunction f) (Stacks.AlgebraicGeometry.Space.spacesEtalePullbackAdjunction (f ≫ g))
        (Stacks.AlgebraicGeometry.Space.spacesEtalePushforwardModulesCompIso f g)).hom.app
          ((Stacks.AlgebraicGeometry.Space.toSpacesEtaleRingedToposModules T.fppfSite S T.fppf_mem Z).obj N) ≫
        (Stacks.CategoryTheory.Adjunction.mateOfRightIso (Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction T.fppfSite S T.fppf_mem (f ≫ g))
          (Stacks.AlgebraicGeometry.Space.spacesEtalePullbackAdjunction (f ≫ g))
          (Stacks.AlgebraicGeometry.Space.spacesEtalePushforwardToSpacesEtaleModulesIso (f ≫ g))).app N =
      (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.spacesEtaleRingedToposHom f).toModulesHom.pullbackModules.map
          ((Stacks.CategoryTheory.Adjunction.mateOfRightIso (Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction T.fppfSite S T.fppf_mem g)
            (Stacks.AlgebraicGeometry.Space.spacesEtalePullbackAdjunction g)
            (Stacks.AlgebraicGeometry.Space.spacesEtalePushforwardToSpacesEtaleModulesIso g)).app N) ≫
        (Stacks.CategoryTheory.Adjunction.mateOfRightIso (Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction T.fppfSite S T.fppf_mem f)
          (Stacks.AlgebraicGeometry.Space.spacesEtalePullbackAdjunction f) (Stacks.AlgebraicGeometry.Space.spacesEtalePushforwardToSpacesEtaleModulesIso f)).app
            ((Stacks.AlgebraicGeometry.Space.modulePullback T.fppfSite S T.fppf_mem g).obj N) ≫
        (Stacks.AlgebraicGeometry.Space.toSpacesEtaleRingedToposModules T.fppfSite S T.fppf_mem X).map
          ((Stacks.AlgebraicGeometry.Space.modulePullbackCompIso T.fppfSite S T.fppf_mem f g).hom.app N) :=
  Stacks.CategoryTheory.Adjunction.leftAdjointCompIso_hom_app_comp_mateOfRightIso_app
    (Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction T.fppfSite S T.fppf_mem g)
    (Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction T.fppfSite S T.fppf_mem f)
    (Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction T.fppfSite S T.fppf_mem (f ≫ g)) (Stacks.AlgebraicGeometry.Space.spacesEtalePullbackAdjunction g)
    (Stacks.AlgebraicGeometry.Space.spacesEtalePullbackAdjunction f) (Stacks.AlgebraicGeometry.Space.spacesEtalePullbackAdjunction (f ≫ g))
    (Stacks.AlgebraicGeometry.Space.spacesEtalePushforwardToSpacesEtaleModulesIso g)
    (Stacks.AlgebraicGeometry.Space.spacesEtalePushforwardToSpacesEtaleModulesIso f)
    (Stacks.AlgebraicGeometry.Space.spacesEtalePushforwardToSpacesEtaleModulesIso (f ≫ g))
    (Stacks.AlgebraicGeometry.Space.modulePushforwardCompIso T.fppfSite S T.fppf_mem f g)
    (Stacks.AlgebraicGeometry.Space.spacesEtalePushforwardModulesCompIso f g)
    (Stacks.AlgebraicGeometry.Space.spacesEtalePushforwardToSpacesEtaleModulesIso_comp_hom_app f g)
    (Stacks.AlgebraicGeometry.Space.modulePullbackCompIso T.fppfSite S T.fppf_mem f g)
    (Stacks.AlgebraicGeometry.Space.modulePullbackCompIso_eq_leftAdjointCompIso T.fppfSite S T.fppf_mem f g) N

/-- The pullbacks of `AlgebraicGeometry.Space.modulePullbackDataTopos` are the inverse images of
`𝒪`-modules of Stacks 03LU, as functors between the categories of modules on the small étale
sites. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.modulePullbackDataTopos_pull_eq_modulePullback
    {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces T.fppfSite S T.fppf_mem} (f : X ⟶ Y) :
    (Stacks.AlgebraicGeometry.Space.modulePullbackDataTopos T.fppfSite S T.fppf_mem).pull f =
      Stacks.AlgebraicGeometry.Space.modulePullback T.fppfSite S T.fppf_mem f :=
  Stacks.AlgebraicGeometry.Space.toModulesHom_pullbackModules_eq_modulePullback T.fppfSite S T.fppf_mem f

/-- **The transport `ι` intertwines the two inverse images**: for `f : X ⟶ Y`,
`f_{spaces}^*(ι_Y M) ≅ ι_X(f^*M)`, the pullback on the left being that of the morphism of
spaces-étale ringed topoi of Stacks 0DE7 and the one on the right that of the morphism of small
étale ringed topoi (Stacks 03LU), which the derived pullback
`AlgebraicGeometry.Space.smallEtaleDerivedPullbackData` derives. It is the mate
`AlgebraicGeometry.Space.spacesEtalePullbackToSpacesEtaleModulesHom`, read in the spelling of the
pullbacks of `AlgebraicGeometry.Space.modulePullbackDataTopos`. -/
def _root_.Stacks.AlgebraicGeometry.Space.spacesEtalePullbackToSpacesEtaleModulesIso {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces T.fppfSite S T.fppf_mem}
    (f : X ⟶ Y) :
    Stacks.AlgebraicGeometry.Space.toSpacesEtaleRingedToposModules T.fppfSite S T.fppf_mem Y ⋙
        (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.spacesEtaleRingedToposHom f).toModulesHom.pullbackModules ≅
      (Stacks.AlgebraicGeometry.Space.modulePullbackDataTopos T.fppfSite S T.fppf_mem).pull f ⋙
        Stacks.AlgebraicGeometry.Space.toSpacesEtaleRingedToposModules T.fppfSite S T.fppf_mem X :=
  asIso (Stacks.AlgebraicGeometry.Space.spacesEtalePullbackToSpacesEtaleModulesHom f) ≪≫
    Functor.isoWhiskerRight (eqToIso (Stacks.AlgebraicGeometry.Space.modulePullbackDataTopos_pull_eq_modulePullback f).symm)
      (Stacks.AlgebraicGeometry.Space.toSpacesEtaleRingedToposModules T.fppfSite S T.fppf_mem X)

/-- `spacesEtalePullbackToSpacesEtaleModulesIso` is the mate of
`AlgebraicGeometry.Space.spacesEtalePushforwardToSpacesEtaleModulesIso` (that is,
`AlgebraicGeometry.Space.spacesEtalePullbackToSpacesEtaleModulesHom`), followed by `ι` of the
transport between the two spellings of the pullback. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.spacesEtalePullbackToSpacesEtaleModulesIso_hom
    {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces T.fppfSite S T.fppf_mem} (f : X ⟶ Y) :
    (Stacks.AlgebraicGeometry.Space.spacesEtalePullbackToSpacesEtaleModulesIso f).hom =
      Stacks.CategoryTheory.Adjunction.mateOfRightIso (Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction T.fppfSite S T.fppf_mem f)
          (Stacks.AlgebraicGeometry.Space.spacesEtalePullbackAdjunction f) (Stacks.AlgebraicGeometry.Space.spacesEtalePushforwardToSpacesEtaleModulesIso f) ≫
        Functor.whiskerRight (eqToHom (Stacks.AlgebraicGeometry.Space.modulePullbackDataTopos_pull_eq_modulePullback f).symm)
          (Stacks.AlgebraicGeometry.Space.toSpacesEtaleRingedToposModules T.fppfSite S T.fppf_mem X) :=
  rfl

/-- The composition comparison of `AlgebraicGeometry.Space.modulePullbackDataTopos` is that of
Stacks 03LU, transported along the two spellings of the pullbacks. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.modulePullbackDataTopos_compIso_eq {X Y Z : Stacks.AlgebraicGeometry.AlgebraicSpaces T.fppfSite S T.fppf_mem}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (Stacks.AlgebraicGeometry.Space.modulePullbackDataTopos T.fppfSite S T.fppf_mem).compIso f g =
      eqToIso (Stacks.AlgebraicGeometry.Space.modulePullbackDataTopos_pull_eq_modulePullback (f ≫ g)) ≪≫
        (Stacks.AlgebraicGeometry.Space.modulePullbackCompIso T.fppfSite S T.fppf_mem f g).symm ≪≫
        eqToIso (by rw [Stacks.AlgebraicGeometry.Space.modulePullbackDataTopos_pull_eq_modulePullback f,
          Stacks.AlgebraicGeometry.Space.modulePullbackDataTopos_pull_eq_modulePullback g]) :=
  rfl

end Mate

/-! ### The comparison of the derived pullbacks -/

section Derived

open Stacks.Cohomology.DerivedPullbackOfToposHom


attribute [local instance] Stacks.AlgebraicGeometry.Space.preservesFiniteLimits_toSpacesEtaleModules
  Stacks.AlgebraicGeometry.Space.preservesFiniteColimits_toSpacesEtaleModules

/-- The standard model of the derived category of modules on the small étale site, the model
`AlgebraicGeometry.Space.derivedModules` is built in. -/
local instance _root_.Stacks.AlgebraicGeometry.Space.hasDerivedCategory_smallEtaleModules (X : Stacks.AlgebraicGeometry.AlgebraicSpaces T.fppfSite S T.fppf_mem) :
    HasDerivedCategory (Stacks.AlgebraicGeometry.Space.Modules.{u, u} T.fppfSite S T.fppf_mem X.obj X.property) :=
  HasDerivedCategory.standard _

/-- The standard model of the derived category of modules on the spaces-étale site, the model
the derived pullback of `Stacks.Cohomology.DerivedPullbackOfToposHom` is built in. -/
local instance _root_.Stacks.AlgebraicGeometry.Space.hasDerivedCategory_spacesEtaleModules (X : Stacks.AlgebraicGeometry.AlgebraicSpaces T.fppfSite S T.fppf_mem) :
    HasDerivedCategory (SheafOfModules.{u + 1}
      (Stacks.SheafOfModules.Tensor.ringSheaf
        (Stacks.AlgebraicGeometry.Space.spacesEtaleRingedTopos T.fppfSite S T.fppf_mem X).O)) :=
  HasDerivedCategory.standard _

/-- The pullback of modules along a morphism of spaces-étale ringed topoi is additive. -/
local instance _root_.Stacks.AlgebraicGeometry.Space.additive_spacesEtalePullbackModules {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces T.fppfSite S T.fppf_mem}
    (f : X ⟶ Y) :
    (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.spacesEtaleRingedToposHom f).toModulesHom.pullbackModules.Additive :=
  Stacks.AlgebraicGeometry.RingedToposHom.pullbackModules_additive (X := Stacks.AlgebraicGeometry.Space.spacesEtaleRingedTopos T.fppfSite S T.fppf_mem X)
    (Y := Stacks.AlgebraicGeometry.Space.spacesEtaleRingedTopos T.fppfSite S T.fppf_mem Y)
    (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.spacesEtaleRingedToposHom f)

/-- The adjunction `f_{spaces}^* ⊣ f_{spaces,*}`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.spacesEtalePullbackAdjunctionOfHom {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces T.fppfSite S T.fppf_mem}
    (f : X ⟶ Y) :=
  Stacks.AlgebraicGeometry.RingedToposHom.pullbackAdjPushforwardModules
    (X := Stacks.AlgebraicGeometry.Space.spacesEtaleRingedTopos T.fppfSite S T.fppf_mem X)
    (Y := Stacks.AlgebraicGeometry.Space.spacesEtaleRingedTopos T.fppfSite S T.fppf_mem Y)
    (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.spacesEtaleRingedToposHom f)

/-- `spacesEtalePullbackToSpacesEtaleModulesIso` on the homotopy categories. -/
def _root_.Stacks.AlgebraicGeometry.Space.spacesEtaleMapHomotopyPullbackIso {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces T.fppfSite S T.fppf_mem} (f : X ⟶ Y) :
    (Stacks.AlgebraicGeometry.Space.toSpacesEtaleRingedToposModules T.fppfSite S T.fppf_mem Y).mapHomotopyCategory
    (ComplexShape.up ℤ) ⋙
        (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.spacesEtaleRingedToposHom
          f).toModulesHom.pullbackModules.mapHomotopyCategory
          (ComplexShape.up ℤ) ≅
      ((Stacks.AlgebraicGeometry.Space.modulePullbackDataTopos T.fppfSite S T.fppf_mem).pull f).mapHomotopyCategory
      (ComplexShape.up ℤ) ⋙
        (Stacks.AlgebraicGeometry.Space.toSpacesEtaleRingedToposModules T.fppfSite S T.fppf_mem X).mapHomotopyCategory
        (ComplexShape.up ℤ) :=
  Functor.mapHomotopyCategoryCompIso (Stacks.AlgebraicGeometry.Space.spacesEtalePullbackToSpacesEtaleModulesIso f) _ ≪≫
    (Functor.mapHomotopyCategoryCompIso (Iso.refl _) _).symm

/-- The comparison of `Lf^* ⋙ Φ_X` with the underived functor: the comparison of Stacks 06YY on
the small étale sites, followed by `Φ_X`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.smallEtaleSpacesEtaleDerivedPullCounit {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces T.fppfSite S T.fppf_mem}
    (f : X ⟶ Y) :
    DerivedCategory.Qh ⋙ ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData T.fppfSite S T.fppf_mem).pull f ⋙
        Stacks.AlgebraicGeometry.Space.smallEtaleSpacesEtaleDerivedFunctor T.fppfSite S T.fppf_mem X) ⟶
      (((Stacks.AlgebraicGeometry.Space.modulePullbackDataTopos T.fppfSite S T.fppf_mem).pull f).mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh) ⋙ Stacks.AlgebraicGeometry.Space.smallEtaleSpacesEtaleDerivedFunctor T.fppfSite S T.fppf_mem X :=
  (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight ((Stacks.AlgebraicGeometry.Space.derivedModulePullbackLeftDerived T.fppfSite S T.fppf_mem).α f)
      (Stacks.AlgebraicGeometry.Space.smallEtaleSpacesEtaleDerivedFunctor T.fppfSite S T.fppf_mem X)

/-- **`Lf^* ⋙ Φ_X` is a left derived functor** of degreewise pullback followed by `Φ_X`, with
the comparison `smallEtaleSpacesEtaleDerivedPullCounit`: `Lf^*` is computed on K-flat
complexes, so it stays a left derived functor after composition with any functor. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isLeftDerivedFunctor_smallEtaleSpacesEtaleDerivedPull
    {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces T.fppfSite S T.fppf_mem}
    (f : X ⟶ Y) :
    ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData T.fppfSite S T.fppf_mem).pull f ⋙
        Stacks.AlgebraicGeometry.Space.smallEtaleSpacesEtaleDerivedFunctor T.fppfSite S T.fppf_mem X).IsLeftDerivedFunctor
      (Stacks.AlgebraicGeometry.Space.smallEtaleSpacesEtaleDerivedPullCounit f) (HomotopyCategory.quasiIso _ _) :=
  haveI : ((Stacks.AlgebraicGeometry.Space.derivedModulePullbackLeftDerived T.fppfSite S T.fppf_mem).Q Y).IsLocalization
      (HomotopyCategory.quasiIso _ _) :=
    (Stacks.AlgebraicGeometry.Space.derivedModulePullbackLeftDerived T.fppfSite S T.fppf_mem).isLocalization Y
  haveI : ((Stacks.AlgebraicGeometry.Space.derivedModulePullbackLeftDerived T.fppfSite S T.fppf_mem).L f).IsLeftDerivedFunctor
      ((Stacks.AlgebraicGeometry.Space.derivedModulePullbackLeftDerived T.fppfSite S T.fppf_mem).α f)
      (HomotopyCategory.quasiIso _ _) :=
    (Stacks.AlgebraicGeometry.Space.derivedModulePullbackLeftDerived T.fppfSite S T.fppf_mem).isLeftDerivedFunctor f
  Stacks.CategoryTheory.LeftDerivedByResolutions.isLeftDerivedFunctor_postcomp_of_resolutions
    (HomotopyCategory.quasiIso _ _) ((Stacks.AlgebraicGeometry.Space.derivedModulePullbackLeftDerived T.fppfSite S T.fppf_mem).R Y)
    ((Stacks.AlgebraicGeometry.Space.derivedModulePullbackLeftDerived T.fppfSite S T.fppf_mem).resolves Y) _
    ((Stacks.AlgebraicGeometry.Space.derivedModulePullbackLeftDerived T.fppfSite S T.fppf_mem).inverts f)
    ((Stacks.AlgebraicGeometry.Space.derivedModulePullbackLeftDerived T.fppfSite S T.fppf_mem).Q Y)
    ((Stacks.AlgebraicGeometry.Space.derivedModulePullbackLeftDerived T.fppfSite S T.fppf_mem).L f)
    ((Stacks.AlgebraicGeometry.Space.derivedModulePullbackLeftDerived T.fppfSite S T.fppf_mem).α f)
    (Stacks.AlgebraicGeometry.Space.smallEtaleSpacesEtaleDerivedFunctor T.fppfSite S T.fppf_mem X)

attribute [local instance]
  Stacks.AlgebraicGeometry.Space.isLeftDerivedFunctor_smallEtaleSpacesEtaleDerivedPull

/-- The comparison of `Φ_Y ⋙ Lf_{spaces}^*` with the same underived functor: `Φ_Y` on complexes,
the comparison of Stacks 06YY on the spaces-étale sites, the underived intertwining
`spacesEtalePullbackToSpacesEtaleModulesIso`, and `Φ_X` on complexes. -/
def _root_.Stacks.AlgebraicGeometry.Space.spacesEtaleSmallEtaleDerivedPullCounit {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces T.fppfSite S T.fppf_mem}
    (f : X ⟶ Y) :
    DerivedCategory.Qh ⋙
      (Stacks.AlgebraicGeometry.Space.smallEtaleSpacesEtaleDerivedFunctor T.fppfSite S T.fppf_mem Y ⋙
      Stacks.AlgebraicGeometry.Space.spacesEtaleDerivedPull T.fppfSite S T.fppf_mem f) ⟶
      (((Stacks.AlgebraicGeometry.Space.modulePullbackDataTopos T.fppfSite S T.fppf_mem).pull f).mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh) ⋙ Stacks.AlgebraicGeometry.Space.smallEtaleSpacesEtaleDerivedFunctor T.fppfSite S T.fppf_mem X :=
  (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight
      (Stacks.AlgebraicGeometry.Space.toSpacesEtaleRingedToposModules T.fppfSite S T.fppf_mem Y).mapDerivedCategoryFactorsh.hom _ ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft _ (derivedPullbackComparison
      (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.spacesEtaleRingedToposHom f)) ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (Stacks.AlgebraicGeometry.Space.spacesEtaleMapHomotopyPullbackIso f).hom DerivedCategory.Qh ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft _
      (Stacks.AlgebraicGeometry.Space.toSpacesEtaleRingedToposModules T.fppfSite S T.fppf_mem X).mapDerivedCategoryFactorsh.inv ≫
    (Functor.associator _ _ _).inv

/-- The component of `spacesEtaleSmallEtaleDerivedPullCounit f` at a complex `P` is the
composite of the components of its four constituent comparisons. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.spacesEtaleSmallEtaleDerivedPullCounit_app {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces T.fppfSite S T.fppf_mem}
    (f : X ⟶ Y)
    (P : HomotopyCategory (Stacks.AlgebraicGeometry.Space.Modules.{u, u} T.fppfSite S T.fppf_mem Y.obj Y.property)
        (ComplexShape.up ℤ)) :
    (Stacks.AlgebraicGeometry.Space.spacesEtaleSmallEtaleDerivedPullCounit f).app P =
      𝟙 _ ≫ (Stacks.AlgebraicGeometry.Space.spacesEtaleDerivedPull T.fppfSite S T.fppf_mem f).map
          ((Stacks.AlgebraicGeometry.Space.toSpacesEtaleRingedToposModules T.fppfSite S T.fppf_mem
            Y).mapDerivedCategoryFactorsh.hom.app P) ≫ 𝟙 _ ≫
        (derivedPullbackComparison (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.spacesEtaleRingedToposHom f)).app
          (((Stacks.AlgebraicGeometry.Space.toSpacesEtaleRingedToposModules T.fppfSite S T.fppf_mem Y).mapHomotopyCategory
            (ComplexShape.up ℤ)).obj P) ≫
        𝟙 _ ≫ DerivedCategory.Qh.map ((Stacks.AlgebraicGeometry.Space.spacesEtaleMapHomotopyPullbackIso f).hom.app P) ≫ 𝟙 _ ≫
        (Stacks.AlgebraicGeometry.Space.toSpacesEtaleRingedToposModules T.fppfSite S T.fppf_mem
          X).mapDerivedCategoryFactorsh.inv.app
          ((((Stacks.AlgebraicGeometry.Space.modulePullbackDataTopos T.fppfSite S T.fppf_mem).pull f).mapHomotopyCategory
            (ComplexShape.up ℤ)).obj P) ≫ 𝟙 _ :=
  rfl

/-- **The comparison `ε'_f : Φ_Y ⋙ Lf_{spaces}^* ⟶ Lf^* ⋙ Φ_X` of the two derived pullbacks**,
induced by the universal property of the left derived functor `Lf^* ⋙ Φ_X` from the comparison
`spacesEtaleSmallEtaleDerivedPullCounit`. -/
def _root_.Stacks.AlgebraicGeometry.Space.smallEtaleSpacesEtaleDerivedPullComparison {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces T.fppfSite S T.fppf_mem}
    (f : X ⟶ Y) :
    Stacks.AlgebraicGeometry.Space.smallEtaleSpacesEtaleDerivedFunctor T.fppfSite S T.fppf_mem Y ⋙
      Stacks.AlgebraicGeometry.Space.spacesEtaleDerivedPull T.fppfSite S T.fppf_mem f ⟶
      (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData T.fppfSite S T.fppf_mem).pull f ⋙
        Stacks.AlgebraicGeometry.Space.smallEtaleSpacesEtaleDerivedFunctor T.fppfSite S T.fppf_mem X :=
  ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData T.fppfSite S T.fppf_mem).pull f ⋙
      Stacks.AlgebraicGeometry.Space.smallEtaleSpacesEtaleDerivedFunctor T.fppfSite S T.fppf_mem X).leftDerivedLift
    (Stacks.AlgebraicGeometry.Space.smallEtaleSpacesEtaleDerivedPullCounit f) (HomotopyCategory.quasiIso _ _) _
    (Stacks.AlgebraicGeometry.Space.spacesEtaleSmallEtaleDerivedPullCounit f)

/-- The comparison `smallEtaleSpacesEtaleDerivedPullComparison f`, evaluated at the image of a
complex `P` in the derived category and followed by the component of
`smallEtaleSpacesEtaleDerivedPullCounit f` at `P`, is the component of
`spacesEtaleSmallEtaleDerivedPullCounit f` at `P`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.smallEtaleSpacesEtaleDerivedPullComparison_fac_app
    {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces T.fppfSite S T.fppf_mem}
    (f : X ⟶ Y)
    (P : HomotopyCategory (Stacks.AlgebraicGeometry.Space.Modules.{u, u} T.fppfSite S T.fppf_mem Y.obj Y.property)
        (ComplexShape.up ℤ)) :
    (Stacks.AlgebraicGeometry.Space.smallEtaleSpacesEtaleDerivedPullComparison f).app (DerivedCategory.Qh.obj P) ≫
        (Stacks.AlgebraicGeometry.Space.smallEtaleSpacesEtaleDerivedPullCounit f).app P =
      (Stacks.AlgebraicGeometry.Space.spacesEtaleSmallEtaleDerivedPullCounit f).app P :=
  Functor.leftDerived_fac_app _ _ _ _ _ P

/-- The comparison `spacesEtaleSmallEtaleDerivedPullCounit` is invertible at a complex `P` at
which the comparison of Stacks 06YY on the spaces-étale sites is invertible at `ι(P)`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_spacesEtaleSmallEtaleDerivedPullCounit_app
    {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces T.fppfSite S T.fppf_mem}
    (f : X ⟶ Y)
    (P : HomotopyCategory (Stacks.AlgebraicGeometry.Space.Modules.{u, u} T.fppfSite S T.fppf_mem Y.obj Y.property)
        (ComplexShape.up ℤ))
    (h : IsIso ((derivedPullbackComparison
        (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.spacesEtaleRingedToposHom f)).app
          (((Stacks.AlgebraicGeometry.Space.toSpacesEtaleRingedToposModules T.fppfSite S T.fppf_mem Y).mapHomotopyCategory
            (ComplexShape.up ℤ)).obj P))) :
    IsIso ((Stacks.AlgebraicGeometry.Space.spacesEtaleSmallEtaleDerivedPullCounit f).app P) := by
  have h2 := h
  have h1 : IsIso ((Stacks.AlgebraicGeometry.Space.spacesEtaleDerivedPull T.fppfSite S T.fppf_mem f).map
      ((Stacks.AlgebraicGeometry.Space.toSpacesEtaleRingedToposModules T.fppfSite S T.fppf_mem
        Y).mapDerivedCategoryFactorsh.hom.app P)) := inferInstance
  have h3 : IsIso (DerivedCategory.Qh.map ((Stacks.AlgebraicGeometry.Space.spacesEtaleMapHomotopyPullbackIso f).hom.app P)) :=
    inferInstance
  have h4 : IsIso ((Stacks.AlgebraicGeometry.Space.toSpacesEtaleRingedToposModules T.fppfSite S T.fppf_mem
        X).mapDerivedCategoryFactorsh.inv.app
      ((((Stacks.AlgebraicGeometry.Space.modulePullbackDataTopos T.fppfSite S T.fppf_mem).pull f).mapHomotopyCategory
        (ComplexShape.up ℤ)).obj P)) := inferInstance
  rw [Stacks.AlgebraicGeometry.Space.spacesEtaleSmallEtaleDerivedPullCounit_app]
  exact IsIso.comp_isIso' (IsIso.id _) (IsIso.comp_isIso' h1 (IsIso.comp_isIso' (IsIso.id _)
    (IsIso.comp_isIso' h2 (IsIso.comp_isIso' (IsIso.id _) (IsIso.comp_isIso' h3
      (IsIso.comp_isIso' (IsIso.id _) (IsIso.comp_isIso' h4 (IsIso.id _))))))))

/-- **The comparison of the two derived pullbacks is invertible** as soon as the comparison of
Stacks 06YY on the spaces-étale sites is invertible at the transport `ι(P)` of every K-flat
complex `P` with flat terms: `Φ_Y ⋙ Lf_{spaces}^*` is then a second left derived functor of the
same underived functor. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_smallEtaleSpacesEtaleDerivedPullComparison_of_isIso
    {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces T.fppfSite S T.fppf_mem}
    (f : X ⟶ Y)
    (h : ∀ P :
      HomotopyCategory (Stacks.AlgebraicGeometry.Space.Modules.{u, u} T.fppfSite S T.fppf_mem Y.obj Y.property)
          (ComplexShape.up ℤ),
      (Stacks.AlgebraicGeometry.Space.derivedModulePullbackLeftDerived T.fppfSite S T.fppf_mem).R Y P →
        IsIso ((derivedPullbackComparison
          (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.spacesEtaleRingedToposHom f)).app
            (((Stacks.AlgebraicGeometry.Space.toSpacesEtaleRingedToposModules T.fppfSite S T.fppf_mem Y).mapHomotopyCategory
              (ComplexShape.up ℤ)).obj P))) :
    IsIso (Stacks.AlgebraicGeometry.Space.smallEtaleSpacesEtaleDerivedPullComparison f) := by
  have hF : ∀ {M N : HomotopyCategory (Stacks.AlgebraicGeometry.Space.Modules.{u, u} T.fppfSite S T.fppf_mem Y.obj Y.property)
      (ComplexShape.up ℤ)} (s : M ⟶ N), HomotopyCategory.quasiIso _ _ s →
        (Stacks.AlgebraicGeometry.Space.derivedModulePullbackLeftDerived T.fppfSite S T.fppf_mem).R Y M →
        (Stacks.AlgebraicGeometry.Space.derivedModulePullbackLeftDerived T.fppfSite S T.fppf_mem).R Y N →
        IsIso (((((Stacks.AlgebraicGeometry.Space.modulePullbackDataTopos T.fppfSite S T.fppf_mem).pull f).mapHomotopyCategory
          (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) ⋙
            Stacks.AlgebraicGeometry.Space.smallEtaleSpacesEtaleDerivedFunctor T.fppfSite S T.fppf_mem X).map s) := by
    intro M N s hs hM hN
    have : IsIso ((((Stacks.AlgebraicGeometry.Space.modulePullbackDataTopos T.fppfSite S T.fppf_mem).pull f).mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).map s) :=
      (Stacks.AlgebraicGeometry.Space.derivedModulePullbackLeftDerived T.fppfSite S T.fppf_mem).inverts f s hs hM hN
    exact (inferInstance : IsIso
      ((Stacks.AlgebraicGeometry.Space.smallEtaleSpacesEtaleDerivedFunctor T.fppfSite S T.fppf_mem X).map
      ((((Stacks.AlgebraicGeometry.Space.modulePullbackDataTopos T.fppfSite S T.fppf_mem).pull f).mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).map s)))
  have : (Stacks.AlgebraicGeometry.Space.smallEtaleSpacesEtaleDerivedFunctor T.fppfSite S T.fppf_mem Y ⋙
      Stacks.AlgebraicGeometry.Space.spacesEtaleDerivedPull T.fppfSite S T.fppf_mem f).IsLeftDerivedFunctor
        (Stacks.AlgebraicGeometry.Space.spacesEtaleSmallEtaleDerivedPullCounit f)
        (HomotopyCategory.quasiIso _ _) :=
    Stacks.CategoryTheory.LeftDerivedByResolutions.isLeftDerivedFunctor_of_isIso_on_resolutions
      (HomotopyCategory.quasiIso _ _)
      ((Stacks.AlgebraicGeometry.Space.derivedModulePullbackLeftDerived T.fppfSite S T.fppf_mem).R Y)
      ((Stacks.AlgebraicGeometry.Space.derivedModulePullbackLeftDerived T.fppfSite S T.fppf_mem).resolves Y) _ hF
        DerivedCategory.Qh _ _
      (fun P hP => Stacks.AlgebraicGeometry.Space.isIso_spacesEtaleSmallEtaleDerivedPullCounit_app f P (h P hP))
  exact (Functor.isLeftDerivedFunctor_iff_isIso_leftDerivedLift _
    (Stacks.AlgebraicGeometry.Space.smallEtaleSpacesEtaleDerivedPullCounit f) (HomotopyCategory.quasiIso _ _) _
    (Stacks.AlgebraicGeometry.Space.spacesEtaleSmallEtaleDerivedPullCounit f)).1 inferInstance

/-- **Along a flat morphism the derived pullback on the spaces-étale sites is computed
degreewise**: the pullback of modules is then exact (Stacks 05V5 on stalks), so degreewise pullback
inverts every quasi-isomorphism and every complex resolves itself. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_derivedPullbackComparison_spacesEtaleRingedToposHom_of_isFlat
    {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces T.fppfSite S T.fppf_mem} (f : X ⟶ Y)
    (hf : Stacks.AlgebraicGeometry.Space.IsFlat T.fppfSite S T.fppf_mem f.hom) :
    IsIso (derivedPullbackComparison (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.spacesEtaleRingedToposHom f)) := by
  have := (
  Stacks.AlgebraicGeometry.Space.preservesFiniteLimits_spacesEtaleRingedToposHom_pullbackModules_spacesEtaleModulePullbackFlatExact
    f hf)
  have : PreservesFiniteColimits
      (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.spacesEtaleRingedToposHom f).toModulesHom.pullbackModules :=
    have := (Stacks.AlgebraicGeometry.Space.spacesEtalePullbackAdjunctionOfHom f).leftAdjoint_preservesColimits
    inferInstance
  have hF : ∀ {M N : HomotopyCategory (SheafOfModules.{u + 1}
      (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.spacesEtaleRingedTopos T.fppfSite S T.fppf_mem Y).O))
        (ComplexShape.up ℤ)} (s : M ⟶ N), HomotopyCategory.quasiIso _ _ s →
        (⊤ : ObjectProperty _) M → (⊤ : ObjectProperty _) N →
        IsIso ((pullbackOnHomotopy
          (Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.spacesEtaleRingedToposHom f)).map s) := by
    intro M N s hs _ _
    have : IsIso (DerivedCategory.Qh.map s) := Localization.inverts DerivedCategory.Qh _ s hs
    exact (NatIso.isIso_map_iff ((Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.spacesEtaleRingedToposHom
      f).toModulesHom.pullbackModules.mapDerivedCategoryFactorsh) s).1
        (inferInstance : IsIso (((Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.spacesEtaleRingedToposHom
          f).toModulesHom.pullbackModules.mapDerivedCategory).map (DerivedCategory.Qh.map s)))
  rw [NatTrans.isIso_iff_isIso_app]
  intro P
  exact Stacks.CategoryTheory.LeftDerivedByResolutions.isIso_app_of_resolutions (HomotopyCategory.quasiIso _ _) ⊤
    (fun M => ⟨M, trivial, 𝟙 M, (HomotopyCategory.quasiIso _ _).id_mem M⟩) _ hF
    DerivedCategory.Qh _ _ P trivial

/-- **Along a flat morphism the two derived pullbacks are intertwined by `Φ`**: the comparison
`ε'_f` is invertible. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_smallEtaleSpacesEtaleDerivedPullComparison_of_isFlat
    {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces T.fppfSite S T.fppf_mem} (f : X ⟶ Y)
    (hf : Stacks.AlgebraicGeometry.Space.IsFlat T.fppfSite S T.fppf_mem f.hom) :
    IsIso (Stacks.AlgebraicGeometry.Space.smallEtaleSpacesEtaleDerivedPullComparison f) :=
  have := Stacks.AlgebraicGeometry.Space.isIso_derivedPullbackComparison_spacesEtaleRingedToposHom_of_isFlat f hf
  Stacks.AlgebraicGeometry.Space.isIso_smallEtaleSpacesEtaleDerivedPullComparison_of_isIso f fun _ _ => inferInstance

end Derived

end AlgebraicGeometry.Space

end
