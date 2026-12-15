module

public import StacksFrontier.AlgebraicGeometry.PseudoCoherent.AffinePairComparison
public import StacksFrontier.AlgebraicGeometry.PseudoCoherent.AffinePairs
public import StacksFrontier.AlgebraicGeometry.PseudoCoherent.StandardOpenSideCondition
import StacksCore.Tactic.EgaSgaAttribute

/-!
# Relative pseudo-coherence is tested on every compatible pair of affine opens

Let `f : X ⟶ S` be a morphism of schemes locally of finite type and let `E` be an object of the
derived category of `𝒪_X`-modules. Relative `m`-pseudo-coherence of `E` asks for *some* affine
open cover of `S` and, over each of its members, *some* affine open cover of its inverse image on
which the equivalent conditions of Stacks 09VC hold. This file proves that the conditions then
hold on *every* compatible pair of affine opens, which is Stacks 09UJ, and deduces that relative
`m`-pseudo-coherence is inherited by the restriction of `f` to compatible open subschemes.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isPseudoCoherentFrom_iff_forall_affinePair`: **Stacks 09UJ**, the
  equivalence of relative `m`-pseudo-coherence with the condition at every compatible pair of
  affine opens.
* `AlgebraicGeometry.Scheme.Hom.IsPseudoCoherentFrom.resLE`: the final assertion of Stacks 09UJ,
  that relative `m`-pseudo-coherence survives restriction to compatible open subschemes.
* `AlgebraicGeometry.Scheme.Hom.IsPseudoCoherentFromOnAffinePair.forall_isClosedImmersion`: the
  per-pair condition holds at *every* closed immersion of `U` into an affine space over `V`, by
  Stacks 09VC. This is what lets two objects with separately chosen witnesses be compared at one
  common closed immersion.

## Implementation notes

The implication from the condition at every affine pair is
`AlgebraicGeometry.Scheme.Hom.isPseudoCoherentFrom_of_forall_affinePair`; all the work is in the
other one, and it is organised around the predicate of Stacks 09VD and 09VE on a morphism of
affine schemes: the existence of *some* closed immersion into a finite-dimensional affine space
over the target along which the derived pushforward of the object is `m`-pseudo-coherent. Four
moves on that predicate are needed:

* `AlgebraicGeometry.exists_isPseudoCoherentFromAfterPushforward_restrict_affineOpen`: shrink the
  source to an affine open. This is Stacks 09VD
  (`AlgebraicGeometry.Scheme.Modules.isPseudoCoherentFromAfterPushforward_restrict`) at the
  standard open `⊤ = D(1)` of the base.
* `AlgebraicGeometry.exists_isPseudoCoherentFromAfterPushforward_openSource`: the same along an
  open immersion of the source which need not be the inclusion of an open subscheme, which is
  what lets the moves be chained at a scheme of the form `B ⊆ U` for `B` an affine open of an
  affine open `U` of `X`.
* `AlgebraicGeometry.exists_isPseudoCoherentFromAfterPushforward_shrinkBase`: shrink the base
  along an open immersion through which the structure morphism factors.
* `AlgebraicGeometry.exists_isPseudoCoherentFromAfterPushforward_basicOpenBase`: enlarge the base
  from a standard open back to the whole affine scheme — Stacks 09VD again, this time at the
  affine open `⊤` of the source.

Shrinking the base is where the base change `𝔸ⁿ_W = 𝔸ⁿ_S ×_S W` enters, and it is kept free of
any derived-functor base-change theorem: the closed immersion `i : X ⟶ 𝔸ⁿ_S` factors through the
*open* subscheme `𝔸ⁿ_W ⊆ 𝔸ⁿ_S`, so
`AlgebraicGeometry.Scheme.Modules.IsPseudoCoherentFromAfterPushforward.morphismRestrict` already
restricts the condition to it. That factorisation, together with the transport of the condition,
is `AlgebraicGeometry.Scheme.Modules.exists_isPseudoCoherentFromAfterPushforward_factor`, stated
for an arbitrary open immersion of the target.

The argument itself is the source's. Given an arbitrary affine pair `U ⊆ f ⁻¹ᵁ V`, every point of
`U` lies in a member `P` of the given cover of the inverse image of a member `T` of the given
cover of `S`, and its image in `V` lies in a standard open `D(r) ⊆ V` contained in `ι_V⁻¹T`. On
an affine open `B` of `U` inside `ι_U⁻¹P ∩ (f|_U)⁻¹D(r)` the four moves carry the condition from
`(P ⟶ T, E|_P)` to `(B ⟶ V, E|_B)`: shrink the source from `P` to `B`, shrink the base from `T`
to `D(r)`, enlarge it from `D(r)` to `V`. Finitely many standard opens of `U` of this kind cover
`U`, because `U` is affine hence quasi-compact, and Stacks 09VE
(`AlgebraicGeometry.Scheme.Modules.isPseudoCoherentFrom_some_iff_forall_standardCover`) glues
them.

The derived categories are the ones provided by `CategoryTheory.HasDerivedCategory.standard`,
which is made a local instance; there is no global instance, so a user of these results makes the
same declaration.

## References

* [The Stacks Project, Lemma 36.61.5 (09UJ)](https://stacks.math.columbia.edu/tag/09UJ)
* [The Stacks Project, Definition 36.61.1 (09UI)](https://stacks.math.columbia.edu/tag/09UI)
* [The Stacks Project, Lemma 36.61.2 (09VC)](https://stacks.math.columbia.edu/tag/09VC)
* [The Stacks Project, Lemma 36.61.3 (09VD)](https://stacks.math.columbia.edu/tag/09VD)
* [The Stacks Project, Lemma 36.61.4 (09VE)](https://stacks.math.columbia.edu/tag/09VE)
-/

namespace Stacks
@[expose] public noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.TopologicalSpace

universe u

namespace AlgebraicGeometry
open scoped _root_.AlgebraicGeometry

/-! ### Affine space over an open subscheme is an open subscheme of affine space -/

/-- Affine space over an open subscheme of `T` is an open subscheme of affine space over `T`,
because `𝔸ⁿ_S ⟶ 𝔸ⁿ_T` is the base change of `S ⟶ T` along `𝔸ⁿ_T ⟶ T`
(`AlgebraicGeometry.AffineSpace.isPullback_map`). -/
public instance isOpenImmersion_affineSpace_map {n : Type u} {S T : AlgebraicGeometry.Scheme.{u}} (b : S ⟶ T)
    [AlgebraicGeometry.IsOpenImmersion b] : AlgebraicGeometry.IsOpenImmersion (AlgebraicGeometry.AffineSpace.map n b) :=
  MorphismProperty.of_isPullback (AlgebraicGeometry.AffineSpace.isPullback_map (n := n) b).flip ‹AlgebraicGeometry.IsOpenImmersion b›

/-- Affine space over an isomorphic base is isomorphic, by the same base change. -/
public instance isIso_affineSpace_map {n : Type u} {S T : AlgebraicGeometry.Scheme.{u}} (b : S ⟶ T) [IsIso b] :
    IsIso (AlgebraicGeometry.AffineSpace.map n b) :=
  MorphismProperty.of_isPullback (AlgebraicGeometry.AffineSpace.isPullback_map (n := n) b).flip ‹IsIso b›

/-- The open subscheme of `𝔸ⁿ_T` that affine space over an open subscheme `S ⊆ T` is: the
inverse image of `S` under the structure morphism. -/
public theorem opensRange_affineSpace_map {n : Type u} {S T : AlgebraicGeometry.Scheme.{u}} (b : S ⟶ T)
    [AlgebraicGeometry.IsOpenImmersion b] :
    (AlgebraicGeometry.AffineSpace.map n b).opensRange = (AlgebraicGeometry.AffineSpace.over n T).hom ⁻¹ᵁ b.opensRange := by
  have h : IsPullback (AlgebraicGeometry.AffineSpace.map n b) (AlgebraicGeometry.AffineSpace.over n S).hom
      (AlgebraicGeometry.AffineSpace.over n T).hom b := AlgebraicGeometry.AffineSpace.isPullback_map b
  calc (AlgebraicGeometry.AffineSpace.map n b).opensRange
      = (h.isoPullback.hom ≫ pullback.fst (AlgebraicGeometry.AffineSpace.over n T).hom b).opensRange :=
        Opens.ext (congrArg (fun q : AlgebraicGeometry.AffineSpace n S ⟶ AlgebraicGeometry.AffineSpace n T => Set.range q.base)
          h.isoPullback_hom_fst.symm)
    _ = (pullback.fst (AlgebraicGeometry.AffineSpace.over n T).hom b).opensRange :=
        AlgebraicGeometry.Scheme.Hom.opensRange_comp_of_isIso _ _
    _ = (AlgebraicGeometry.AffineSpace.over n T).hom ⁻¹ᵁ b.opensRange := AlgebraicGeometry.Scheme.Hom.opensRange_pullbackFst _ _

attribute [local instance] HasDerivedCategory.standard

namespace Scheme.Modules
open scoped _root_.AlgebraicGeometry.Scheme _root_.AlgebraicGeometry.Scheme.Modules

/-! ### Moving the local condition of Stacks 09UI across isomorphisms -/

/-- The local condition of Stacks 09UI at a closed immersion out of an open subscheme `U` whose
inclusion happens to be an isomorphism, transported to the ambient scheme.

Pushing forward along `ι_U⁻¹` is restricting along `ι_U`
(`AlgebraicGeometry.Scheme.Modules.pushforwardIsoRestrictInv`), so the object
`AlgebraicGeometry.Scheme.Modules.isPseudoCoherentFromAfterPushforward_precomp_isIso_iff` asks
for is the restriction of `E` to `U` that the hypothesis speaks of. -/
public theorem isPseudoCoherentFromAfterPushforward_precomp_inv_ι {X Y : AlgebraicGeometry.Scheme.{u}}
    (U : X.Opens) [IsIso U.ι] (l : U.toScheme ⟶ Y) [AlgebraicGeometry.IsClosedImmersion l]
    (E : DerivedCategory X.Modules) (m : ℤ)
    (h : IsPseudoCoherentFromAfterPushforward l
      ((AlgebraicGeometry.Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj E) m) :
    IsPseudoCoherentFromAfterPushforward (inv U.ι ≫ l) E m := by
  rw [isPseudoCoherentFromAfterPushforward_precomp_isIso_iff]
  exact IsPseudoCoherentFromAfterPushforward.of_iso l h
    ((CategoryTheory.Functor.mapDerivedCategoryCongr (pushforwardIsoRestrictInv (inv U.ι) ≪≫
      AlgebraicGeometry.Scheme.Modules.restrictFunctorCongr (IsIso.inv_inv (f := U.ι)))).app E).symm

/-- For `a : X' ⟶ X` an open immersion, pushing the restriction of `E` along `a` forward along the
isomorphism `X' ≅ ι_a` of `AlgebraicGeometry.Scheme.Hom.isoOpensRange` gives the restriction of
`E` to the open subscheme `ι_a`.

Pushing forward along an isomorphism is restricting along its inverse
(`AlgebraicGeometry.Scheme.Modules.pushforwardIsoRestrictInv`), and the two restrictions compose
to the restriction along `ι_a` because the inverse isomorphism followed by `a` is the inclusion
of the image. -/
public def derivedRestrictIsoOpensRangeIso {X X' : AlgebraicGeometry.Scheme.{u}} (a : X' ⟶ X) [AlgebraicGeometry.IsOpenImmersion a]
    (E : DerivedCategory X.Modules) :
    (AlgebraicGeometry.Scheme.Modules.pushforward a.isoOpensRange.hom).mapDerivedCategory.obj
        ((AlgebraicGeometry.Scheme.Modules.restrictFunctor a).mapDerivedCategory.obj E) ≅
      (AlgebraicGeometry.Scheme.Modules.restrictFunctor a.opensRange.ι).mapDerivedCategory.obj E :=
  (CategoryTheory.Functor.mapDerivedCategoryCongr (pushforwardIsoRestrictInv a.isoOpensRange.hom)).app
      ((AlgebraicGeometry.Scheme.Modules.restrictFunctor a).mapDerivedCategory.obj E) ≪≫
    (Functor.mapDerivedCategoryCompIso _ _ ≪≫ CategoryTheory.Functor.mapDerivedCategoryCongr
      ((AlgebraicGeometry.Scheme.Modules.restrictFunctorComp (inv a.isoOpensRange.hom) a).symm ≪≫
        AlgebraicGeometry.Scheme.Modules.restrictFunctorCongr ((IsIso.inv_comp_eq _).2 (a.isoOpensRange_hom_ι).symm))).app E

/-- **Factoring a closed immersion through an open subscheme of its target, with the local
condition of Stacks 09UI.** Let `i : X ⟶ Y` be a closed immersion whose image lies in the image
of an open immersion `q : Y' ⟶ Y`. Then `i` factors through `q` by a closed immersion along which
the derived pushforward of `E` is `m`-pseudo-coherent as soon as it is along `i`.

Restricting the target of `i` to the image of `q` keeps the condition, by
`AlgebraicGeometry.Scheme.Modules.IsPseudoCoherentFromAfterPushforward.morphismRestrict`; the
hypothesis makes `ι` of the inverse image an isomorphism, so the restricted closed immersion is
the required factorisation up to isomorphisms on both sides, which
`AlgebraicGeometry.Scheme.Modules.isPseudoCoherentFromAfterPushforward_precomp_inv_ι` and
`AlgebraicGeometry.Scheme.Modules.isPseudoCoherentFromAfterPushforward_postcomp_isIso_iff`
absorb. -/
public theorem exists_isPseudoCoherentFromAfterPushforward_factor {X Y Y' : AlgebraicGeometry.Scheme.{u}}
    (i : X ⟶ Y) [AlgebraicGeometry.IsClosedImmersion i] (q : Y' ⟶ Y) [AlgebraicGeometry.IsOpenImmersion q]
    (hi : i ⁻¹ᵁ q.opensRange = ⊤) (E : DerivedCategory X.Modules) (m : ℤ)
    (h : IsPseudoCoherentFromAfterPushforward i E m) :
    ∃ j : X ⟶ Y', AlgebraicGeometry.IsClosedImmersion j ∧ j ≫ q = i ∧
      IsPseudoCoherentFromAfterPushforward j E m := by
  set O : Y.Opens := q.opensRange
  have htop : (i ⁻¹ᵁ O).ι.opensRange = ⊤ := by rw [AlgebraicGeometry.Scheme.Opens.opensRange_ι]; exact hi
  have hiso : IsIso (i ⁻¹ᵁ O).ι := AlgebraicGeometry.isIso_of_isOpenImmersion_of_opensRange_eq_top _ htop
  have hcl : AlgebraicGeometry.IsClosedImmersion (i ∣_ O) := inferInstance
  set k : X ⟶ O.toScheme := inv (i ⁻¹ᵁ O).ι ≫ (i ∣_ O) with hkdef
  have hk : AlgebraicGeometry.IsClosedImmersion k := inferInstance
  have hkpc : IsPseudoCoherentFromAfterPushforward k E m :=
    isPseudoCoherentFromAfterPushforward_precomp_inv_ι _ _ _ m
      (IsPseudoCoherentFromAfterPushforward.morphismRestrict i O E m h)
  have hkι : k ≫ O.ι = i := by
    rw [hkdef, Category.assoc, AlgebraicGeometry.morphismRestrict_ι, ← Category.assoc, IsIso.inv_hom_id,
      Category.id_comp]
  have hq : q.isoOpensRange.inv ≫ q = O.ι :=
    (Iso.inv_comp_eq _).2 (q.isoOpensRange_hom_ι).symm
  refine ⟨k ≫ q.isoOpensRange.inv, inferInstance, ?_, ?_⟩
  · rw [Category.assoc, hq, hkι]
  · rwa [isPseudoCoherentFromAfterPushforward_postcomp_isIso_iff]

end Scheme.Modules

/-! ### The four moves on the condition of Stacks 09VC -/

/-- **Stacks 09VD at the base `⊤`.** Let `f : X ⟶ S` be a morphism of affine schemes locally of
finite type, let `i : X ⟶ 𝔸ⁿ_S` be a closed immersion over `S` along which the derived pushforward
of `E` is `m`-pseudo-coherent, and let `A` be an affine open of `X`. Then the same holds for
`E|_A` along some closed immersion of `A` into an affine space over `S` factoring `ι_A ≫ f`.

`AlgebraicGeometry.Scheme.Modules.isPseudoCoherentFromAfterPushforward_restrict` is Stacks 09VD
for a *standard* open `V` of the base and a morphism `X ⟶ V`; here `V = ⊤ = D(1)`, and `f` is
turned into a morphism to `(⊤ : S.Opens).toScheme` by composing with the canonical isomorphism
`AlgebraicGeometry.Scheme.topIso`, which moves the closed immersion along the induced isomorphism
of affine spaces. -/
public theorem exists_isPseudoCoherentFromAfterPushforward_restrict_affineOpen
    {X S : AlgebraicGeometry.Scheme.{u}} [AlgebraicGeometry.IsAffine X] [AlgebraicGeometry.IsAffine S] (f : X ⟶ S) [AlgebraicGeometry.LocallyOfFiniteType f]
    {n : ℕ} (i : X ⟶ AlgebraicGeometry.AffineSpace (ULift.{u} (Fin n)) S) [AlgebraicGeometry.IsClosedImmersion i]
    (hi : i ≫ (AlgebraicGeometry.AffineSpace.over (ULift.{u} (Fin n)) S).hom = f)
    (E : DerivedCategory X.Modules) (m : ℤ)
    (h : Scheme.Modules.IsPseudoCoherentFromAfterPushforward i E m) (A : X.affineOpens) :
    ∃ (k : ℕ) (j : (A.val : AlgebraicGeometry.Scheme.{u}) ⟶ AlgebraicGeometry.AffineSpace (ULift.{u} (Fin k)) S),
      AlgebraicGeometry.IsClosedImmersion j ∧
        j ≫ (AlgebraicGeometry.AffineSpace.over (ULift.{u} (Fin k)) S).hom = A.val.ι ≫ f ∧
          Scheme.Modules.IsPseudoCoherentFromAfterPushforward j
            ((AlgebraicGeometry.Scheme.Modules.restrictFunctor A.val.ι).mapDerivedCategory.obj E) m := by
  have hVaff : AlgebraicGeometry.IsAffine ((⊤ : S.Opens) : AlgebraicGeometry.Scheme.{u}) := AlgebraicGeometry.isAffineOpen_top S
  have hgι : (f ≫ S.topIso.inv) ≫ (⊤ : S.Opens).ι = f := by
    rw [Category.assoc, AlgebraicGeometry.Scheme.toIso_inv_ι, Category.comp_id]
  have hft : AlgebraicGeometry.LocallyOfFiniteType (f ≫ S.topIso.inv) := inferInstance
  have hqc : AlgebraicGeometry.QuasiCompact (f ≫ S.topIso.inv) := inferInstance
  have hqover : AlgebraicGeometry.AffineSpace.map (ULift.{u} (Fin n)) S.topIso.inv ≫
      (AlgebraicGeometry.AffineSpace.over (ULift.{u} (Fin n)) ((⊤ : S.Opens) : AlgebraicGeometry.Scheme.{u})).hom =
        (AlgebraicGeometry.AffineSpace.over (ULift.{u} (Fin n)) S).hom ≫ S.topIso.inv := AlgebraicGeometry.AffineSpace.map_over _
  obtain ⟨k, j, hj, hjo, hjpc⟩ := Scheme.Modules.isPseudoCoherentFromAfterPushforward_restrict
    (S := S) ⟨⊤, AlgebraicGeometry.isAffineOpen_top S⟩ ⟨1, by simp⟩ (f ≫ S.topIso.inv) A E m
    ⟨n, i ≫ AlgebraicGeometry.AffineSpace.map (ULift.{u} (Fin n)) S.topIso.inv, inferInstance,
      by rw [Category.assoc, hqover, ← Category.assoc, hi],
      (Scheme.Modules.isPseudoCoherentFromAfterPushforward_postcomp_isIso_iff i
        (AlgebraicGeometry.AffineSpace.map (ULift.{u} (Fin n)) S.topIso.inv) E m).2 h⟩
  refine ⟨k, j, hj, ?_, hjpc⟩
  rw [hjo]
  exact congrArg (fun t : X ⟶ S => A.val.ι ≫ t) hgι

/-- **Stacks 09VD along an open immersion of the source.** The same statement as
`AlgebraicGeometry.exists_isPseudoCoherentFromAfterPushforward_restrict_affineOpen`, for an open
immersion `a : X' ⟶ X` of affine schemes in place of the inclusion of an affine open.

`a` factors as the isomorphism `X' ≅ ι_a` of `AlgebraicGeometry.Scheme.Hom.isoOpensRange` followed
by the inclusion of its image, which is an affine open of `X`, so the affine-open case applies and
only the isomorphism has to be absorbed. -/
public theorem exists_isPseudoCoherentFromAfterPushforward_openSource {X X' S : AlgebraicGeometry.Scheme.{u}}
    [AlgebraicGeometry.IsAffine X] [AlgebraicGeometry.IsAffine X'] [AlgebraicGeometry.IsAffine S] (f : X ⟶ S) [AlgebraicGeometry.LocallyOfFiniteType f]
    (a : X' ⟶ X) [AlgebraicGeometry.IsOpenImmersion a] {n : ℕ} (i : X ⟶ AlgebraicGeometry.AffineSpace (ULift.{u} (Fin n)) S)
    [AlgebraicGeometry.IsClosedImmersion i] (hi : i ≫ (AlgebraicGeometry.AffineSpace.over (ULift.{u} (Fin n)) S).hom = f)
    (E : DerivedCategory X.Modules) (m : ℤ)
    (h : Scheme.Modules.IsPseudoCoherentFromAfterPushforward i E m) :
    ∃ (k : ℕ) (j : X' ⟶ AlgebraicGeometry.AffineSpace (ULift.{u} (Fin k)) S), AlgebraicGeometry.IsClosedImmersion j ∧
      j ≫ (AlgebraicGeometry.AffineSpace.over (ULift.{u} (Fin k)) S).hom = a ≫ f ∧
        Scheme.Modules.IsPseudoCoherentFromAfterPushforward j
          ((AlgebraicGeometry.Scheme.Modules.restrictFunctor a).mapDerivedCategory.obj E) m := by
  obtain ⟨k, l, hl, hlo, hlpc⟩ :=
    exists_isPseudoCoherentFromAfterPushforward_restrict_affineOpen f i hi E m h
      ⟨a.opensRange, AlgebraicGeometry.isAffineOpen_opensRange a⟩
  have := hl
  refine ⟨k, a.isoOpensRange.hom ≫ l, inferInstance, ?_, ?_⟩
  · rw [Category.assoc, hlo, ← Category.assoc, a.isoOpensRange_hom_ι]
  · rw [Scheme.Modules.isPseudoCoherentFromAfterPushforward_precomp_isIso_iff]
    exact Scheme.Modules.IsPseudoCoherentFromAfterPushforward.of_iso l hlpc
      (Scheme.Modules.derivedRestrictIsoOpensRangeIso a E).symm

/-- **Shrinking the base of the condition of Stacks 09VC along an open immersion.** Let
`i : X ⟶ 𝔸ⁿ_S` be a closed immersion along which the derived pushforward of `E` is
`m`-pseudo-coherent, and suppose the composite `X ⟶ 𝔸ⁿ_S ⟶ S` factors as `g ≫ b` for an open
immersion `b : W ⟶ S`. Then the same holds along a closed immersion of `X` into an affine space
over `W` factoring `g`.

`𝔸ⁿ_W` is the open subscheme `(𝔸ⁿ_S ↘ S)⁻¹W` of `𝔸ⁿ_S`
(`AlgebraicGeometry.opensRange_affineSpace_map`), which contains the image of `i` exactly because
`i ≫ (𝔸ⁿ_S ↘ S)` factors through `b`; so this is
`AlgebraicGeometry.Scheme.Modules.exists_isPseudoCoherentFromAfterPushforward_factor`, and the
factorisation lies over `W` because `b` is a monomorphism. -/
public theorem exists_isPseudoCoherentFromAfterPushforward_shrinkBase {X S W : AlgebraicGeometry.Scheme.{u}}
    (b : W ⟶ S) [AlgebraicGeometry.IsOpenImmersion b] {n : ℕ} (i : X ⟶ AlgebraicGeometry.AffineSpace (ULift.{u} (Fin n)) S)
    [AlgebraicGeometry.IsClosedImmersion i] (g : X ⟶ W)
    (hg : g ≫ b = i ≫ (AlgebraicGeometry.AffineSpace.over (ULift.{u} (Fin n)) S).hom)
    (E : DerivedCategory X.Modules) (m : ℤ)
    (h : Scheme.Modules.IsPseudoCoherentFromAfterPushforward i E m) :
    ∃ j : X ⟶ AlgebraicGeometry.AffineSpace (ULift.{u} (Fin n)) W, AlgebraicGeometry.IsClosedImmersion j ∧
      j ≫ (AlgebraicGeometry.AffineSpace.over (ULift.{u} (Fin n)) W).hom = g ∧
        Scheme.Modules.IsPseudoCoherentFromAfterPushforward j E m := by
  have hpre : i ⁻¹ᵁ (AlgebraicGeometry.AffineSpace.map (ULift.{u} (Fin n)) b).opensRange = ⊤ := by
    rw [opensRange_affineSpace_map, ← AlgebraicGeometry.Scheme.Hom.comp_preimage, ← hg,
      AlgebraicGeometry.Scheme.Hom.comp_preimage, AlgebraicGeometry.Scheme.Hom.preimage_opensRange]
    simp
  obtain ⟨j, hj, hjq, hjpc⟩ :=
    Scheme.Modules.exists_isPseudoCoherentFromAfterPushforward_factor i
      (AlgebraicGeometry.AffineSpace.map (ULift.{u} (Fin n)) b) hpre E m h
  refine ⟨j, hj, ?_, hjpc⟩
  apply (cancel_mono b).1
  calc j ≫ (AlgebraicGeometry.AffineSpace.over (ULift.{u} (Fin n)) W).hom ≫ b
      = j ≫ AlgebraicGeometry.AffineSpace.map (ULift.{u} (Fin n)) b ≫
          (AlgebraicGeometry.AffineSpace.over (ULift.{u} (Fin n)) S).hom :=
        congrArg (fun t : AlgebraicGeometry.AffineSpace (ULift.{u} (Fin n)) W ⟶ S => j ≫ t)
          (AlgebraicGeometry.AffineSpace.map_over b).symm
    _ = i ≫ (AlgebraicGeometry.AffineSpace.over (ULift.{u} (Fin n)) S).hom := by rw [← Category.assoc, hjq]
    _ = g ≫ b := hg.symm

/-- **Stacks 09VD at the affine open `⊤` of the source.** Let `S` be affine, let `V` be an affine
open of `S` which is a standard open, let `X` be affine and `g : X ⟶ V` locally of finite type,
and let `i : X ⟶ 𝔸ⁿ_V` be a closed immersion over `V` along which the derived pushforward of `E`
is `m`-pseudo-coherent. Then the same holds along a closed immersion of `X` into an affine space
over `S` factoring `g ≫ ι_V`.

`AlgebraicGeometry.Scheme.Modules.isPseudoCoherentFromAfterPushforward_restrict` is applied at the
affine open `⊤` of `X`, and the closed immersion it produces is moved back from
`(⊤ : X.Opens).toScheme` to `X` by
`AlgebraicGeometry.Scheme.Modules.isPseudoCoherentFromAfterPushforward_precomp_inv_ι`. -/
public theorem exists_isPseudoCoherentFromAfterPushforward_basicOpenBase {X S : AlgebraicGeometry.Scheme.{u}}
    [AlgebraicGeometry.IsAffine X] [AlgebraicGeometry.IsAffine S] (V : S.affineOpens) (hV : ∃ a : Γ(S, ⊤), V.val = S.basicOpen a)
    (g : X ⟶ (V.val : AlgebraicGeometry.Scheme.{u})) [AlgebraicGeometry.LocallyOfFiniteType g] {n : ℕ}
    (i : X ⟶ AlgebraicGeometry.AffineSpace (ULift.{u} (Fin n)) (V.val : AlgebraicGeometry.Scheme.{u})) [AlgebraicGeometry.IsClosedImmersion i]
    (hi : i ≫ (AlgebraicGeometry.AffineSpace.over (ULift.{u} (Fin n)) (V.val : AlgebraicGeometry.Scheme.{u})).hom = g)
    (E : DerivedCategory X.Modules) (m : ℤ)
    (h : Scheme.Modules.IsPseudoCoherentFromAfterPushforward i E m) :
    ∃ (k : ℕ) (j : X ⟶ AlgebraicGeometry.AffineSpace (ULift.{u} (Fin k)) S), AlgebraicGeometry.IsClosedImmersion j ∧
      j ≫ (AlgebraicGeometry.AffineSpace.over (ULift.{u} (Fin k)) S).hom = g ≫ V.val.ι ∧
        Scheme.Modules.IsPseudoCoherentFromAfterPushforward j E m := by
  have hVaff : AlgebraicGeometry.IsAffine (V.val : AlgebraicGeometry.Scheme.{u}) := V.property
  have hqc : AlgebraicGeometry.QuasiCompact g := inferInstance
  have hAiso : IsIso (⊤ : X.Opens).ι :=
    AlgebraicGeometry.isIso_of_isOpenImmersion_of_opensRange_eq_top _ (AlgebraicGeometry.Scheme.Opens.opensRange_ι ⊤)
  obtain ⟨k, l, hl, hlo, hlpc⟩ := Scheme.Modules.isPseudoCoherentFromAfterPushforward_restrict
    V hV g ⟨⊤, AlgebraicGeometry.isAffineOpen_top X⟩ E m ⟨n, i, ‹AlgebraicGeometry.IsClosedImmersion i›, hi, h⟩
  have := hl
  refine ⟨k, inv (⊤ : X.Opens).ι ≫ l, inferInstance, ?_,
    Scheme.Modules.isPseudoCoherentFromAfterPushforward_precomp_inv_ι ⊤ l E m hlpc⟩
  rw [Category.assoc, hlo, ← Category.assoc, ← Category.assoc, IsIso.inv_hom_id,
    Category.id_comp]


/-! ### Refining a cover of an affine scheme by finitely many standard opens -/

/-- An open cover of an affine scheme is refined by a *finite* family of standard opens: each
point lies in a standard open inside some member of the cover
(`AlgebraicGeometry.IsAffineOpen.exists_basicOpen_le`), and the space is quasi-compact. The
conclusion is phrased with `PrimeSpectrum.IsStandardOpenCoverOfSpectrum`, which is the form
Stacks 09VE consumes. -/
public theorem exists_fin_basicOpen_refinement {X : AlgebraicGeometry.Scheme.{u}} [AlgebraicGeometry.IsAffine X] {ι : Type*}
    (O : ι → X.Opens) (hO : (⨆ i, O i) = ⊤) :
    ∃ (N : ℕ) (g : Fin N → Γ(X, ⊤)) (a : Fin N → ι),
      PrimeSpectrum.IsStandardOpenCoverOfSpectrum g ∧ ∀ j, X.basicOpen (g j) ≤ O (a j) := by
  classical
  have hcover : (Set.univ : Set X) ⊆
      ⋃ b : {b : Γ(X, ⊤) × ι // X.basicOpen b.1 ≤ O b.2}, (X.basicOpen b.val.1).carrier := by
    intro x _
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hO ▸ (Opens.mem_top x))
    obtain ⟨b, hbO, hxb⟩ := (AlgebraicGeometry.isAffineOpen_top X).exists_basicOpen_le (V := O i) ⟨x, hi⟩ trivial
    exact Set.mem_iUnion.2 ⟨⟨(b, i), hbO⟩, hxb⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun b : {b : Γ(X, ⊤) × ι // X.basicOpen b.1 ≤ O b.2} => (X.basicOpen b.val.1).carrier)
    (fun b => (X.basicOpen b.val.1).is_open') hcover
  refine ⟨t.card, fun j => (t.equivFin.symm j).val.val.1, fun j => (t.equivFin.symm j).val.val.2,
    (Scheme.isStandardOpenCoverOfSpectrum_iff_iSup_basicOpen_eq_top _).mpr ?_,
    fun j => (t.equivFin.symm j).val.property⟩
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨b, hb, hx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  exact Opens.mem_iSup.mpr ⟨t.equivFin ⟨b, hb⟩, by simpa using hx⟩

/-! ### Factoring a morphism through an open subscheme of its target -/

/-- A morphism of schemes all of whose image lies in an open subscheme `V` of its target,
factored through `V`. -/
public def Scheme.Hom.liftOpens {X Y : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ Y) (V : Y.Opens)
    (h : ∀ x : X, f.base x ∈ V) : X ⟶ (V : AlgebraicGeometry.Scheme.{u}) :=
  AlgebraicGeometry.IsOpenImmersion.lift V.ι f (by rintro _ ⟨x, rfl⟩; exact ⟨⟨f.base x, h x⟩, rfl⟩)

/-- `AlgebraicGeometry.Scheme.Hom.liftOpens` followed by the inclusion of the open subscheme is
the original morphism. -/
@[reassoc (attr := simp)]
public theorem Scheme.Hom.liftOpens_ι {X Y : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ Y) (V : Y.Opens)
    (h : ∀ x : X, f.base x ∈ V) : (Hom.liftOpens f V h) ≫ V.ι = f :=
  AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ _

/-- An open immersion factored through an open subscheme of its target is again an open
immersion, because composing it with the inclusion gives back the open immersion. -/
public theorem Scheme.Hom.isOpenImmersion_liftOpens {X Y : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsOpenImmersion f] (V : Y.Opens) (h : ∀ x : X, f.base x ∈ V) :
    AlgebraicGeometry.IsOpenImmersion ((Hom.liftOpens f V h)) := by
  have : AlgebraicGeometry.IsOpenImmersion ((Hom.liftOpens f V h) ≫ V.ι) := by
    rw [Scheme.Hom.liftOpens_ι]; infer_instance
  exact AlgebraicGeometry.IsOpenImmersion.of_comp _ V.ι

/-- Two ways of restricting `E` twice along a commuting square of open immersions give objects
related by an isomorphism, so the local condition at `j` transfers from one to the other. -/
private theorem isPseudoCoherentFromAfterPushforward_restrict_restrict_of_comm
    {X P U B Y : AlgebraicGeometry.Scheme.{u}} (a : B ⟶ P) (p : P ⟶ X) (b : B ⟶ U) (u : U ⟶ X)
    [AlgebraicGeometry.IsOpenImmersion a] [AlgebraicGeometry.IsOpenImmersion p] [AlgebraicGeometry.IsOpenImmersion b] [AlgebraicGeometry.IsOpenImmersion u]
    (h : a ≫ p = b ≫ u) (j : B ⟶ Y) [AlgebraicGeometry.IsClosedImmersion j] (E : DerivedCategory X.Modules) (m : ℤ)
    (hj : Scheme.Modules.IsPseudoCoherentFromAfterPushforward j
      ((AlgebraicGeometry.Scheme.Modules.restrictFunctor a).mapDerivedCategory.obj
        ((AlgebraicGeometry.Scheme.Modules.restrictFunctor p).mapDerivedCategory.obj E)) m) :
    Scheme.Modules.IsPseudoCoherentFromAfterPushforward j
      ((AlgebraicGeometry.Scheme.Modules.restrictFunctor b).mapDerivedCategory.obj
        ((AlgebraicGeometry.Scheme.Modules.restrictFunctor u).mapDerivedCategory.obj E)) m := by
  refine Scheme.Modules.IsPseudoCoherentFromAfterPushforward.of_iso j hj ?_
  exact (Functor.mapDerivedCategoryCompIso _ _ ≪≫
      CategoryTheory.Functor.mapDerivedCategoryCongr (AlgebraicGeometry.Scheme.Modules.restrictFunctorComp a p).symm).app E ≪≫
    (CategoryTheory.Functor.mapDerivedCategoryCongr (AlgebraicGeometry.Scheme.Modules.restrictFunctorCongr h)).app E ≪≫
    (Functor.mapDerivedCategoryCompIso _ _ ≪≫
      CategoryTheory.Functor.mapDerivedCategoryCongr (AlgebraicGeometry.Scheme.Modules.restrictFunctorComp b u).symm).symm.app E

/-! ### Stacks 09UJ -/

namespace Scheme.Hom
open scoped _root_.AlgebraicGeometry.Scheme _root_.AlgebraicGeometry.Scheme.Hom

variable {X S : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ S)

/-- **The local step of Stacks 09UJ.** Suppose the local condition of Stacks 09UI holds at a
compatible pair of affine opens `P ⊆ f ⁻¹ᵁ T`, let `U ⊆ f ⁻¹ᵁ V` be another compatible pair of
affine opens, let `D(r) ⊆ V` be a standard open of `V` contained in `ι_V⁻¹T`, and let `B` be an
affine open of `U` inside `ι_U⁻¹P ∩ (f|_U)⁻¹D(r)`. Then the local condition holds for
`B ⟶ V` and the restriction of `E` to `B`.

The three moves of this file are applied in turn: `B ⟶ P` is an open immersion of affine schemes,
so the condition passes from `P ⟶ T` to `B ⟶ T`; the composite `B ⟶ T` factors through the open
immersion `D(r) ⟶ T`, so it passes to `B ⟶ D(r)`; and `D(r)` is a standard open of `V`, so it
passes to `B ⟶ V`. -/
public theorem isPseudoCoherentFromAfterPushforward_overlap [AlgebraicGeometry.LocallyOfFiniteType f]
    (E : DerivedCategory X.Modules) (m : ℤ) (P U : X.affineOpens) (T V : S.affineOpens)
    (hPT : P.val ≤ f ⁻¹ᵁ T.val) (hUV : U.val ≤ f ⁻¹ᵁ V.val)
    (hP : (IsPseudoCoherentFromOnAffinePair f E m P T hPT))
    (r : Γ((V.val : AlgebraicGeometry.Scheme.{u}), ⊤)) (hr : (V.val : AlgebraicGeometry.Scheme.{u}).basicOpen r ≤ V.val.ι ⁻¹ᵁ T.val)
    (B : (U.val : AlgebraicGeometry.Scheme.{u}).affineOpens)
    (hB : B.val ≤ (U.val.ι ⁻¹ᵁ P.val) ⊓
        (f.resLE V.val U.val hUV ⁻¹ᵁ (V.val : AlgebraicGeometry.Scheme.{u}).basicOpen r)) :
    ∃ (k : ℕ) (j : (B.val : AlgebraicGeometry.Scheme.{u}) ⟶ AlgebraicGeometry.AffineSpace (ULift.{u} (Fin k)) (V.val : AlgebraicGeometry.Scheme.{u})),
      AlgebraicGeometry.IsClosedImmersion j ∧
        j ≫ (AlgebraicGeometry.AffineSpace.over (ULift.{u} (Fin k)) (V.val : AlgebraicGeometry.Scheme.{u})).hom =
          B.val.ι ≫ f.resLE V.val U.val hUV ∧
          Scheme.Modules.IsPseudoCoherentFromAfterPushforward j
            ((AlgebraicGeometry.Scheme.Modules.restrictFunctor B.val.ι).mapDerivedCategory.obj
              ((AlgebraicGeometry.Scheme.Modules.restrictFunctor U.val.ι).mapDerivedCategory.obj E)) m := by
  obtain ⟨n, i, hi, hio, hipc⟩ := hP
  have := hi
  have hPaff : AlgebraicGeometry.IsAffine (P.val : AlgebraicGeometry.Scheme.{u}) := P.property
  have hTaff : AlgebraicGeometry.IsAffine (T.val : AlgebraicGeometry.Scheme.{u}) := T.property
  have hVaff : AlgebraicGeometry.IsAffine (V.val : AlgebraicGeometry.Scheme.{u}) := V.property
  have hBaff : AlgebraicGeometry.IsAffine (B.val : AlgebraicGeometry.Scheme.{u}) := B.property
  have hWaffOpen : AlgebraicGeometry.IsAffineOpen ((V.val : AlgebraicGeometry.Scheme.{u}).basicOpen r) :=
    (AlgebraicGeometry.isAffineOpen_top (V.val : AlgebraicGeometry.Scheme.{u})).basicOpen r
  have hWaff : AlgebraicGeometry.IsAffine (((V.val : AlgebraicGeometry.Scheme.{u}).basicOpen r : (V.val : AlgebraicGeometry.Scheme.{u}).Opens) :
    AlgebraicGeometry.Scheme.{u}) := hWaffOpen
  set a : (B.val : AlgebraicGeometry.Scheme.{u}) ⟶ (P.val : AlgebraicGeometry.Scheme.{u}) :=
    (Hom.liftOpens (B.val.ι ≫ U.val.ι) P.val (fun x => (hB x.property).1))
  set b : (((V.val : AlgebraicGeometry.Scheme.{u}).basicOpen r : (V.val : AlgebraicGeometry.Scheme.{u}).Opens) : AlgebraicGeometry.Scheme.{u}) ⟶
      (T.val : AlgebraicGeometry.Scheme.{u}) :=
    (Hom.liftOpens (((V.val : AlgebraicGeometry.Scheme.{u}).basicOpen r).ι ≫ V.val.ι) T.val (fun x => hr x.property))
  set g : (B.val : AlgebraicGeometry.Scheme.{u}) ⟶
      (((V.val : AlgebraicGeometry.Scheme.{u}).basicOpen r : (V.val : AlgebraicGeometry.Scheme.{u}).Opens) : AlgebraicGeometry.Scheme.{u}) :=
    (Hom.liftOpens (B.val.ι ≫ f.resLE V.val U.val hUV) ((V.val : AlgebraicGeometry.Scheme.{u}).basicOpen r)
      (fun x => (hB x.property).2))
  have haι : a ≫ P.val.ι = B.val.ι ≫ U.val.ι := Scheme.Hom.liftOpens_ι _ _ _
  have hbι : b ≫ T.val.ι = ((V.val : AlgebraicGeometry.Scheme.{u}).basicOpen r).ι ≫ V.val.ι :=
    Scheme.Hom.liftOpens_ι _ _ _
  have hgι : g ≫ ((V.val : AlgebraicGeometry.Scheme.{u}).basicOpen r).ι = B.val.ι ≫ f.resLE V.val U.val hUV :=
    Scheme.Hom.liftOpens_ι _ _ _
  have hao : AlgebraicGeometry.IsOpenImmersion a := Scheme.Hom.isOpenImmersion_liftOpens _ _ _
  have hbo : AlgebraicGeometry.IsOpenImmersion b := Scheme.Hom.isOpenImmersion_liftOpens _ _ _
  have e1 : (g ≫ b) ≫ T.val.ι = (B.val.ι ≫ U.val.ι) ≫ f := by
    rw [Category.assoc, hbι, ← Category.assoc, hgι, Category.assoc,
      AlgebraicGeometry.Scheme.Hom.resLE_comp_ι, ← Category.assoc]
  have e2 : (a ≫ f.resLE T.val P.val hPT) ≫ T.val.ι = (B.val.ι ≫ U.val.ι) ≫ f := by
    rw [Category.assoc, AlgebraicGeometry.Scheme.Hom.resLE_comp_ι, ← Category.assoc, haι]
  have hcomm : g ≫ b = a ≫ f.resLE T.val P.val hPT :=
    (cancel_mono T.val.ι).1 (e1.trans e2.symm)
  obtain ⟨k₁, j₁, hj₁, hj₁o, hj₁pc⟩ :=
    exists_isPseudoCoherentFromAfterPushforward_openSource (f.resLE T.val P.val
        hPT) a i hio _ m hipc
  have := hj₁
  obtain ⟨j₂, hj₂, hj₂o, hj₂pc⟩ :=
    exists_isPseudoCoherentFromAfterPushforward_shrinkBase b j₁ g (by rw [hcomm, hj₁o]) _ m hj₁pc
  have := hj₂
  have hgft : AlgebraicGeometry.LocallyOfFiniteType g := by
    rw [← hj₂o]
    exact MorphismProperty.comp_mem _ _ _ inferInstance (by
      rw [AffineSpace.over_hom_eq]
      infer_instance)
  obtain ⟨k₃, j₃, hj₃, hj₃o, hj₃pc⟩ :=
    exists_isPseudoCoherentFromAfterPushforward_basicOpenBase
      ⟨(V.val : AlgebraicGeometry.Scheme.{u}).basicOpen r, hWaffOpen⟩ ⟨r, rfl⟩ g j₂ hj₂o _ m hj₂pc
  refine ⟨k₃, j₃, hj₃, by rw [hj₃o, hgι], ?_⟩
  exact isPseudoCoherentFromAfterPushforward_restrict_restrict_of_comm a P.val.ι B.val.ι U.val.ι
    haι j₃
    E m hj₃pc

/-- **Stacks 09UJ.** For `f : X ⟶ S` locally of finite type, `E` an object of the derived
category of `𝒪_X`-modules and `m` an integer, `E` is relatively `m`-pseudo-coherent if and only
if the local condition of Stacks 09UI holds at every compatible pair of affine opens
`U ⊆ f ⁻¹ᵁ V`.

The two implications are
`AlgebraicGeometry.Scheme.Hom.isPseudoCoherentFrom_of_forall_affinePair` and
`AlgebraicGeometry.Scheme.Hom.isPseudoCoherentFromOnAffinePair_of_isPseudoCoherentFrom`. -/
@[stacks 09UJ "affine-open characterization"]
public theorem isPseudoCoherentFrom_iff_forall_affinePair [AlgebraicGeometry.LocallyOfFiniteType f]
    (E : DerivedCategory X.Modules) (m : ℤ) : AffinePairComparison f E m :=
  ⟨fun hE => isPseudoCoherentFromOnAffinePair_of_isPseudoCoherentFrom f hE,
    isPseudoCoherentFrom_of_forall_affinePair f E m⟩

/-- The local condition of Stacks 09UI at a compatible pair of affine opens holds at *every*
closed immersion of `U` into an affine space over `V` factoring `f|_U`, not just at the one it
asserts the existence of. This is the equivalence of Stacks 09VC
(`AlgebraicGeometry.Scheme.Modules.isPseudoCoherentFrom_some_iff_forall_fin`), and it is what lets
two objects with separately chosen witnesses be compared at one common closed immersion. -/
public theorem IsPseudoCoherentFromOnAffinePair.forall_isClosedImmersion [AlgebraicGeometry.LocallyOfFiniteType f]
    {E : DerivedCategory X.Modules} {m : ℤ} {U : X.affineOpens} {V : S.affineOpens}
    {hUV : U.val ≤ f ⁻¹ᵁ V.val} (h : (IsPseudoCoherentFromOnAffinePair f E m U V hUV)) (n : ℕ)
    (i : (U.val : AlgebraicGeometry.Scheme.{u}) ⟶ AlgebraicGeometry.AffineSpace (ULift.{u} (Fin n)) (V.val : AlgebraicGeometry.Scheme.{u}))
    (hi : AlgebraicGeometry.IsClosedImmersion i)
    (hio : i ≫ (AlgebraicGeometry.AffineSpace.over (ULift.{u} (Fin n)) (V.val : AlgebraicGeometry.Scheme.{u})).hom =
      f.resLE V.val U.val hUV) :
    Scheme.Modules.IsPseudoCoherentFromAfterPushforward i
      ((AlgebraicGeometry.Scheme.Modules.restrictFunctor U.val.ι).mapDerivedCategory.obj E) m :=
  have : AlgebraicGeometry.IsAffine (U.val : AlgebraicGeometry.Scheme.{u}) := U.property
  have : AlgebraicGeometry.IsAffine (V.val : AlgebraicGeometry.Scheme.{u}) := V.property
  (Scheme.Modules.isPseudoCoherentFrom_some_iff_forall_fin (f.resLE V.val U.val hUV) _ m).1 h n i
    hi hio

/-- **Stacks 09UJ, the final assertion.** If `E` is `m`-pseudo-coherent relative to `S`, then for
every pair of open subschemes `U ⊆ X` and `V ⊆ S` with `f(U) ⊆ V` the restriction `E|_U` is
`m`-pseudo-coherent relative to `V`.

By `AlgebraicGeometry.Scheme.Hom.isPseudoCoherentFrom_iff_forall_affinePair` it is enough to
check the local condition at a compatible pair of affine opens `A ⊆ U`, `B ⊆ V`; their images in
`X` and `S` are a compatible pair of affine opens there, the same lemma supplies the condition at
that pair, and the two canonical isomorphisms `A ≅ ι_U(A)` and `B ≅ ι_V(B)` are absorbed by
`AlgebraicGeometry.exists_isPseudoCoherentFromAfterPushforward_openSource` and
`AlgebraicGeometry.exists_isPseudoCoherentFromAfterPushforward_shrinkBase`. -/
@[stacks 09UJ "restriction to open subschemes", sga "6 III 1.1" "(i)"]
public theorem IsPseudoCoherentFrom.resLE [AlgebraicGeometry.LocallyOfFiniteType f]
    (E : DerivedCategory X.Modules) (m : ℤ) (U : X.Opens) (V : S.Opens) (hUV : U ≤ f ⁻¹ᵁ V)
    (hE : IsPseudoCoherentFrom f E m) :
    IsPseudoCoherentFrom (f.resLE V U hUV)
      ((AlgebraicGeometry.Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj E) m := by
  refine isPseudoCoherentFrom_of_forall_affinePair _ _ m fun A B hAB => ?_
  set A' : X.affineOpens := ⟨U.ι ''ᵁ A.val, A.property.image_of_isOpenImmersion U.ι⟩
  set B' : S.affineOpens := ⟨V.ι ''ᵁ B.val, B.property.image_of_isOpenImmersion V.ι⟩
  have hA'aff : AlgebraicGeometry.IsAffine (A'.val : AlgebraicGeometry.Scheme.{u}) := A'.property
  have hB'aff : AlgebraicGeometry.IsAffine (B'.val : AlgebraicGeometry.Scheme.{u}) := B'.property
  have hAaff : AlgebraicGeometry.IsAffine (A.val : AlgebraicGeometry.Scheme.{u}) := A.property
  have haι : (U.ι.isoImage A.val).hom ≫ A'.val.ι = A.val.ι ≫ U.ι := U.ι.isoImage_hom_ι A.val
  have hbι : (V.ι.isoImage B.val).hom ≫ B'.val.ι = B.val.ι ≫ V.ι := V.ι.isoImage_hom_ι B.val
  have hA'B' : A'.val ≤ f ⁻¹ᵁ B'.val := by
    rintro x ⟨y, hy, rfl⟩
    exact ⟨(f.resLE V U hUV).base y, hAB hy,
      congrArg (fun k : (U : AlgebraicGeometry.Scheme.{u}) ⟶ S => k.base y) (AlgebraicGeometry.Scheme.Hom.resLE_comp_ι f hUV)⟩
  obtain ⟨n, i, hi, hio, hipc⟩ :=
    isPseudoCoherentFromOnAffinePair_of_isPseudoCoherentFrom f hE A' B' hA'B'
  have := hi
  have e1 : ((U.ι.isoImage A.val).hom ≫ f.resLE B'.val A'.val hA'B') ≫ B'.val.ι =
      (A.val.ι ≫ U.ι) ≫ f := by
    rw [Category.assoc, AlgebraicGeometry.Scheme.Hom.resLE_comp_ι, ← Category.assoc, haι]
  have e2 : (((f.resLE V U hUV).resLE B.val A.val hAB) ≫ (V.ι.isoImage B.val).hom) ≫ B'.val.ι =
      (A.val.ι ≫ U.ι) ≫ f := by
    rw [Category.assoc, hbι, AlgebraicGeometry.Scheme.Hom.resLE_comp_ι_assoc, AlgebraicGeometry.Scheme.Hom.resLE_comp_ι,
      ← Category.assoc]
  obtain ⟨k₁, j₁, hj₁, hj₁o, hj₁pc⟩ :=
    exists_isPseudoCoherentFromAfterPushforward_openSource (f.resLE B'.val A'.val hA'B')
      (U.ι.isoImage A.val).hom i hio _ m hipc
  have := hj₁
  have hcomm : (f.resLE V U hUV).resLE B.val A.val hAB ≫ (V.ι.isoImage B.val).hom =
      j₁ ≫ (AlgebraicGeometry.AffineSpace.over (ULift.{u} (Fin k₁)) (B'.val : AlgebraicGeometry.Scheme.{u})).hom := by
    rw [hj₁o]
    exact (cancel_mono B'.val.ι).1 (e2.trans e1.symm)
  obtain ⟨j₂, hj₂, hj₂o, hj₂pc⟩ :=
    exists_isPseudoCoherentFromAfterPushforward_shrinkBase (V.ι.isoImage B.val).hom j₁
      ((f.resLE V U hUV).resLE B.val A.val hAB) hcomm _ m hj₁pc
  refine ⟨k₁, j₂, hj₂, hj₂o, ?_⟩
  exact isPseudoCoherentFromAfterPushforward_restrict_restrict_of_comm (U.ι.isoImage A.val).hom
    A'.val.ι A.val.ι U.ι haι j₂ E m hj₂pc

end Scheme.Hom

end AlgebraicGeometry

end
end Stacks
