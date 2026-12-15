module

public import StacksFrontier.AlgebraicGeometry.AffinePushforward.Basic
public import StacksFrontier.AlgebraicGeometry.AmpleTransport.Basic
public import StacksFrontier.AlgebraicGeometry.ProjectiveBundleQuotients.Basic

/-!
# Direct images and ampleness over the charts of a scheme

Two transport statements used to build and test an invertible module on a scheme assembled from
open charts, as in the proof of [Stacks, Tag 0C2N].

* `AlgebraicGeometry.Scheme.Modules.nonempty_restrict_pushforward_iso`: if `b : X ⟶ X'`
  restricts, over the image of an open immersion `j : V' ⟶ X'`, to `c : U ⟶ V'` with
  `U = b⁻¹(j(V'))`, then the restriction of `b_* F` along `j` is `c_*(F|_U)`. This is
  `Stacks.AlgebraicGeometry.AffinePushforward.restrictPushforwardIso` with the open subscheme
  `j(V')` replaced by the chart `j` itself.
* `AlgebraicGeometry.Scheme.Modules.isAmple_pullback_of_range_eq`: ampleness of the restriction
  of an invertible module to an open subscheme may be read through any open immersion with the
  same image.

## References

* [Stacks Project, Tag 0C2N](https://stacks.math.columbia.edu/tag/0C2N)
-/

namespace Stacks
@[expose] public noncomputable section

open _root_.CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules
open scoped _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme _root_.AlgebraicGeometry.Scheme.Modules

/-- **The direct image along a morphism, restricted to a chart of the target.** Let
`b : X ⟶ X'`, let `j : V' ⟶ X'` be an open immersion and `U ⊆ X` the open `b⁻¹(j(V'))`, and let
`c : U ⟶ V'` be the morphism through which `b` restricts, `U.ι ≫ b = c ≫ j`. Then for every
`𝒪_X`-module `F` the restriction of `b_* F` along `j` is `c_* (F|_U)`. -/
theorem nonempty_restrict_pushforward_iso {X X' V' : AlgebraicGeometry.Scheme.{u}} (b : X ⟶ X') (U₀ : X.Opens)
    (c : U₀.toScheme ⟶ V') (j : V' ⟶ X') [AlgebraicGeometry.IsOpenImmersion j] (hjc : U₀.ι ≫ b = c ≫ j)
    (hpre : b ⁻¹ᵁ j.opensRange = U₀) (F : X.Modules) :
    Nonempty (((AlgebraicGeometry.Scheme.Modules.pushforward b).obj F).restrict j ≅ (AlgebraicGeometry.Scheme.Modules.pushforward c).obj (F.restrict U₀.ι)) := by
  set R := j.opensRange
  let e₁ : (b ⁻¹ᵁ R).toScheme ≅ U₀.toScheme := X.isoOfEq hpre
  let φ : V' ≅ R.toScheme := j.isoOpensRange
  have hres : b ∣_ R = e₁.hom ≫ c ≫ φ.hom := by
    rw [← cancel_mono R.ι, AlgebraicGeometry.morphismRestrict_ι, Category.assoc, Category.assoc,
      AlgebraicGeometry.Scheme.Hom.isoOpensRange_hom_ι, ← hjc, ← Category.assoc, AlgebraicGeometry.Scheme.isoOfEq_hom_ι]
  have hj : j = φ.hom ≫ R.ι := (AlgebraicGeometry.Scheme.Hom.isoOpensRange_hom_ι j).symm
  let N : (b ⁻¹ᵁ R).toScheme.Modules := F.restrict (b ⁻¹ᵁ R).ι
  have i₁ : ((AlgebraicGeometry.Scheme.Modules.pushforward b).obj F).restrict j ≅
      (((AlgebraicGeometry.Scheme.Modules.pushforward b).obj F).restrict R.ι).restrict φ.hom :=
    (AlgebraicGeometry.Scheme.Modules.restrictFunctorCongr hj).app _ ≪≫ (AlgebraicGeometry.Scheme.Modules.restrictFunctorComp φ.hom R.ι).app _
  have i₂ : ((AlgebraicGeometry.Scheme.Modules.pushforward b).obj F).restrict R.ι ≅ (AlgebraicGeometry.Scheme.Modules.pushforward (b ∣_ R)).obj N :=
    (Stacks.AlgebraicGeometry.AffinePushforward.restrictPushforwardIso b R).app F
  have i₃ : (AlgebraicGeometry.Scheme.Modules.pushforward (b ∣_ R)).obj N ≅
      (AlgebraicGeometry.Scheme.Modules.pushforward φ.hom).obj ((AlgebraicGeometry.Scheme.Modules.pushforward c).obj ((AlgebraicGeometry.Scheme.Modules.pushforward e₁.hom).obj N)) :=
    (AlgebraicGeometry.Scheme.Modules.pushforwardCongr hres).app N ≪≫ ((AlgebraicGeometry.Scheme.Modules.pushforwardComp e₁.hom (c ≫ φ.hom)).app N).symm ≪≫
      ((AlgebraicGeometry.Scheme.Modules.pushforwardComp c φ.hom).app _).symm
  have i₄ : ((AlgebraicGeometry.Scheme.Modules.pushforward φ.hom).obj ((AlgebraicGeometry.Scheme.Modules.pushforward c).obj ((AlgebraicGeometry.Scheme.Modules.pushforward e₁.hom).obj N))).restrict
      φ.hom ≅ (AlgebraicGeometry.Scheme.Modules.pushforward c).obj ((AlgebraicGeometry.Scheme.Modules.pushforward e₁.hom).obj N) :=
    (AlgebraicGeometry.Scheme.Modules.restrictFunctorAdjCounitIso φ.hom).app _
  have i₅ : (AlgebraicGeometry.Scheme.Modules.pushforward e₁.hom).obj N ≅ F.restrict U₀.ι := by
    have k₁ : (AlgebraicGeometry.Scheme.Modules.pushforward e₁.inv).obj ((AlgebraicGeometry.Scheme.Modules.pushforward e₁.hom).obj N) ≅ N :=
      (AlgebraicGeometry.Scheme.Modules.pushforwardComp e₁.hom e₁.inv).app N ≪≫ (AlgebraicGeometry.Scheme.Modules.pushforwardCongr e₁.hom_inv_id).app N ≪≫
        (AlgebraicGeometry.Scheme.Modules.pushforwardId _).app N
    have k₂ : N.restrict e₁.inv ≅ (AlgebraicGeometry.Scheme.Modules.pushforward e₁.hom).obj N :=
      ((AlgebraicGeometry.Scheme.Modules.restrictFunctor e₁.inv).mapIso k₁).symm ≪≫ (AlgebraicGeometry.Scheme.Modules.restrictFunctorAdjCounitIso e₁.inv).app _
    exact k₂.symm ≪≫ ((AlgebraicGeometry.Scheme.Modules.restrictFunctorComp e₁.inv (b ⁻¹ᵁ R).ι).app F).symm ≪≫
      (AlgebraicGeometry.Scheme.Modules.restrictFunctorCongr (AlgebraicGeometry.Scheme.isoOfEq_inv_ι X hpre)).app F
  exact ⟨i₁ ≪≫ (AlgebraicGeometry.Scheme.Modules.restrictFunctor φ.hom).mapIso (i₂ ≪≫ i₃) ≪≫ i₄ ≪≫ (AlgebraicGeometry.Scheme.Modules.pushforward c).mapIso i₅⟩

variable {A B Z : AlgebraicGeometry.Scheme.{u}}

/-- The pullback of an invertible module along a morphism of schemes is invertible, in the
spelling `Stacks.Ample.IsInvertibleModule` that ampleness is stated with. -/
theorem isInvertibleModule_pullback_obj (g : A ⟶ Z) (F : Z.Modules)
    [Stacks.Ample.IsInvertibleModule Z F] :
    Stacks.Ample.IsInvertibleModule A ((AlgebraicGeometry.Scheme.Modules.pullback g).obj F) :=
  have : Stacks.SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.property F :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ ‹_›
  (Stacks.ProjectiveBundleQuotients.isInvertible_pullback_obj g F).toAlgebraicGeometry

/-- **Ampleness read through two open immersions with the same image.** If `p : A ⟶ Z` and
`q : B ⟶ Z` are open immersions with the same image, an invertible `𝒪_Z`-module pulls back to an
ample module along `p` as soon as it does along `q`: the two pullbacks are identified along the
isomorphism `A ≅ B` over `Z`. -/
theorem isAmple_pullback_of_range_eq (p : A ⟶ Z) (q : B ⟶ Z) [AlgebraicGeometry.IsOpenImmersion p]
    [AlgebraicGeometry.IsOpenImmersion q] (h : Set.range p.base = Set.range q.base) (F : Z.Modules)
    [Stacks.Ample.IsInvertibleModule Z F]
    (hq : haveI := isInvertibleModule_pullback_obj q F; IsAmple B ((AlgebraicGeometry.Scheme.Modules.pullback q).obj F)) :
    haveI := isInvertibleModule_pullback_obj p F; IsAmple A ((AlgebraicGeometry.Scheme.Modules.pullback p).obj F) := by
  have := isInvertibleModule_pullback_obj q F
  have := isInvertibleModule_pullback_obj p F
  let φ := AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq p q h
  have := isInvertibleModule_pullback_obj φ.hom ((AlgebraicGeometry.Scheme.Modules.pullback q).obj F)
  have e : (AlgebraicGeometry.Scheme.Modules.pullback φ.hom).obj ((AlgebraicGeometry.Scheme.Modules.pullback q).obj F) ≅ (AlgebraicGeometry.Scheme.Modules.pullback p).obj F :=
    (AlgebraicGeometry.Scheme.Modules.pullbackComp φ.hom q).app F ≪≫
      (AlgebraicGeometry.Scheme.Modules.pullbackCongr (AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq_hom_fac p q h)).app F
  exact isAmple_of_iso e (isAmple_pullback_of_isIso φ.hom _ hq)

end AlgebraicGeometry.Scheme.Modules

end
end Stacks
