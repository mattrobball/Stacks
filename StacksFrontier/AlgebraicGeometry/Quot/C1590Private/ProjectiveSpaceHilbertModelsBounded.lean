module

public import StacksFrontier.AlgebraicGeometry.Quot.C1590Private.OpenCoverAtlas
public import StacksFrontier.AlgebraicGeometry.Quot.C1590Private.ProjectiveMorFunctorsBounded
public import StacksFrontier.AlgebraicGeometry.Quot.C1590Private.ProjectiveSpaceHilbertModels
public import StacksFrontier.AlgebraicGeometry.Spaces.AtlasSizeBound
public import StacksFrontier.AlgebraicGeometry.Spaces.PresentationSizeBounds

/-!
# The Hilbert models of `ℙⁿ_U ⟶ U` have atlases of bounded size

The model of the Hilbert presheaf of `ℙⁿ_U ⟶ U` built in
`StacksFrontier/AlgebraicGeometry/Quot/C1590Private/ProjectiveSpaceHilbertModels.lean` is glued from
the open subspaces `Quot^P`, `P ∈ ℚ[t]`, each represented by `U × X_P`, where
`X_P = Quot^P_{𝒪/ℙⁿ_ℤ/ℤ}` (`AlgebraicGeometry.C1590Private.hilbertQuotScheme`) does not depend on
`U`. So `Quot^P` has the identity atlas of `U × X_P`, of size at most `max |U| |X_P|`. The
coproduct of these atlases, indexed by the countable `ℚ[t]`, is an atlas of `∐ Quot^P` of size
at most `κ = max ℵ₀ (max μ (sup_P |X_P|))` (bounded Stacks 02WQ,
`AlgebraicGeometry.Space.isAlgebraicSpaceAtlasSizeLE_coproduct`), and followed by the open covering
`∐ Quot^P ⟶ Quot` it is an atlas of the model
(`AlgebraicGeometry.C1590Private.atlas_comp_of_open_cover`). The cutoff of the site has
uncountable cofinality, so `κ` is below the cutoff.

## Main results

* `AlgebraicGeometry.C1590Private.projectiveSpaceHilbertModelsBounded`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Cardinal

namespace AlgebraicGeometry.C1590Private

open _root_.Stacks.AlgebraicGeometry.ProjectiveQuot _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace

universe u

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} (n : ℕ) (U : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase)

local notation "𝒯" => Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase

/-- The site over `Spec ℤ` has binary products. -/
local instance _root_.Stacks.AlgebraicGeometry.C1590Private.instHasBinaryProductsBigFppfOverIntegerBase_1 : HasBinaryProducts (Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase) :=
  hasBinaryProducts_of_hasTerminal_and_pullbacks _

/-- The underlying scheme of a product in the site over `Spec ℤ` is no larger than the larger of
the two factors. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.size_prod_le (X Y : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase) :
    (Stacks.AlgebraicGeometry.Scheme.size ((𝒯).obj (X ⨯ Y))) ≤ max (Stacks.AlgebraicGeometry.Scheme.size ((𝒯).obj X)) (Stacks.AlgebraicGeometry.Scheme.size ((𝒯).obj Y)) := by
  rw [Stacks.AlgebraicGeometry.Scheme.size_congr ((𝒯).mapIso (prodIsoPullback X Y))]
  exact Stacks.AlgebraicGeometry.Space.size_pullback_le B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase _ _

/-- A representable presheaf is an algebraic space with the identity atlas. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.isAlgebraicSpaceAtlasSizeLE_yoneda (V : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase) :
    Stacks.AlgebraicGeometry.Space.IsAlgebraicSpaceAtlasSizeLE B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (yoneda.obj V)
      (Stacks.AlgebraicGeometry.Scheme.size ((𝒯).obj V)) :=
  ⟨Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase V, V, 𝟙 _,
    Stacks.AlgebraicGeometry.presheaf_id_of_iso B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase _ (fun _ _ f hf => by
      have : IsIso f := hf
      change Surjective ((𝒯).map f)
      infer_instance) V,
    Stacks.AlgebraicGeometry.presheaf_id_of_iso B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase _ (fun _ _ f hf => by
      have : IsIso f := hf
      change Etale ((𝒯).map f)
      infer_instance) V, le_rfl⟩

/-- **`Quot^P` has an atlas of size at most `max |U| |X_P|`**, namely the identity of
`U × X_P`. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.isAlgebraicSpaceAtlasSizeLE_hilbertModelSubfunctor (P : Polynomial ℚ) :
    Stacks.AlgebraicGeometry.Space.IsAlgebraicSpaceAtlasSizeLE B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
      (Stacks.AlgebraicGeometry.C1590Private.hilbertModelSubfunctor n U P).toFunctor
      (max (Stacks.AlgebraicGeometry.Scheme.size ((𝒯).obj U)) (Stacks.AlgebraicGeometry.Scheme.size (Stacks.AlgebraicGeometry.C1590Private.hilbertQuotScheme.{u} n P))) := by
  have e' := ((Functor.FullyFaithful.ofFullyFaithful uliftFunctor.{u + 1, u}).whiskeringRight
    (Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase)ᵒᵖ).preimageIso
      (Stacks.AlgebraicGeometry.C1590Private.hilbertModelSubfunctorIso n U P ≪≫ Stacks.AlgebraicGeometry.C1590Private.hilbertSubfunctorReprIso P)
  exact ((Stacks.AlgebraicGeometry.C1590Private.isAlgebraicSpaceAtlasSizeLE_yoneda _).of_iso e').mono (Stacks.AlgebraicGeometry.C1590Private.size_prod_le _ _)

/-- The supremum over `P` of the sizes of `X_P = Quot^P_{𝒪/ℙⁿ_ℤ/ℤ}` is below the cutoff. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.iSup_size_hilbertQuotScheme_lt (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) :
    ⨆ P : ULift.{u} (Polynomial ℚ), (Stacks.AlgebraicGeometry.Scheme.size (Stacks.AlgebraicGeometry.C1590Private.hilbertQuotScheme.{u} n P.down)) < B.cutoff :=
  Cardinal.iSup_lt_of_lt_cof_ord (lt_of_le_of_lt Cardinal.mk_le_aleph0 B.aleph0_lt_cutoff_cof)
    fun P => Stacks.AlgebraicGeometry.C1590Private.contains_hilbertQuotScheme B n P.down

/-- **The Hilbert model of `ℙⁿ_U ⟶ U` has an atlas of size at most `κ`**, for every infinite
cardinal `κ` below the cutoff bounding `U` and every `X_P`. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.exists_atlas_projectiveSpaceHilbertModel {κ : Cardinal.{u}} (hℵ : ℵ₀ ≤ κ)
    (hκ : κ < B.cutoff) (hU : (Stacks.AlgebraicGeometry.Scheme.size ((𝒯).obj U)) ≤ κ)
    (hX : ∀ P : Polynomial ℚ, (Stacks.AlgebraicGeometry.Scheme.size (Stacks.AlgebraicGeometry.C1590Private.hilbertQuotScheme.{u} n P)) ≤ κ) :
    ∃ (A : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase)
      (a : yoneda.obj A ⟶ (Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceHilbertModel n U).presheaf),
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Surjective.{u} : MorphismProperty Scheme.{u}) (𝒯))) a ∧
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Etale.{u} : MorphismProperty Scheme.{u}) (𝒯))) a ∧
      (Stacks.AlgebraicGeometry.Scheme.size ((𝒯).obj A)) ≤ κ := by
  have hF : ∀ P : ULift.{u} (Polynomial ℚ),
      Stacks.AlgebraicGeometry.Space.IsAlgebraicSpaceAtlasSizeLE B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
        (Stacks.AlgebraicGeometry.C1590Private.hilbertModelSubfunctor n U P.down).toFunctor κ := fun P =>
    (Stacks.AlgebraicGeometry.C1590Private.isAlgebraicSpaceAtlasSizeLE_hilbertModelSubfunctor n U P.down).mono (max_le hU (hX P.down))
  obtain ⟨-, W, v, hvs, hve, hW⟩ := Stacks.AlgebraicGeometry.Space.isAlgebraicSpaceAtlasSizeLE_coproduct B Stacks.AlgebraicGeometry.integerBase
    B.contains_integerBase
    (fun P : ULift.{u} (Polynomial ℚ) => (Stacks.AlgebraicGeometry.C1590Private.hilbertModelSubfunctor n U P.down).toFunctor)
    hℵ hκ (Cardinal.mk_le_aleph0.trans hℵ) hF (∐ Stacks.AlgebraicGeometry.C1590Private.hilbertModelSheaves n U)
    (Sigma.ι (Stacks.AlgebraicGeometry.C1590Private.hilbertModelSheaves n U)) (coproductIsCoproduct _)
  obtain ⟨hs, he⟩ := Stacks.AlgebraicGeometry.C1590Private.atlas_comp_of_open_cover B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase _
    (Stacks.AlgebraicGeometry.C1590Private.isAlgebraicSpace_projectiveSpaceQuotModel n U) (ULift.{u} (Polynomial ℚ))
    (Stacks.AlgebraicGeometry.C1590Private.hilbertModelSheaves n U) _ (Sigma.ι (Stacks.AlgebraicGeometry.C1590Private.hilbertModelSheaves n U)) (coproductIsCoproduct _)
    (Stacks.AlgebraicGeometry.C1590Private.hilbertModelCoproductDesc n U).hom (fun P => by
      rw [Stacks.AlgebraicGeometry.C1590Private.ι_hilbertModelCoproductDesc]
      exact Stacks.AlgebraicGeometry.C1590Private.isOpenImmersion_hilbertModelSubfunctor_ι n U P.down)
    (Stacks.AlgebraicGeometry.C1590Private.isLocallySurjective_hilbertModelCoproductDesc n U) v hvs hve
  exact ⟨W, v ≫ (Stacks.AlgebraicGeometry.C1590Private.hilbertModelCoproductDesc n U).hom, hs, he, hW⟩

variable (B) in
/-- **Hilbert models of projective spaces with atlases of bounded size.** For `U` of size at most
`μ`, the model of the Hilbert presheaf of `ℙⁿ_U ⟶ U` has an atlas of size at most
`max ℵ₀ (max μ (sup_P |Quot^P_{𝒪/ℙⁿ_ℤ/ℤ}|))`, which is below the cutoff. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceHilbertModelsBounded (hZ : B.Contains Stacks.AlgebraicGeometry.integerBase) :
    Stacks.AlgebraicGeometry.C1590Private.ProjectiveSpaceHilbertModelsBounded B hZ := by
  intro n μ hμ
  have hκ := max_lt B.aleph0_lt_cutoff (max_lt hμ (Stacks.AlgebraicGeometry.C1590Private.iSup_size_hilbertQuotScheme_lt n B))
  refine ⟨_, hκ, fun U _ hU => ?_⟩
  obtain ⟨A, a, hs, he, hA⟩ := Stacks.AlgebraicGeometry.C1590Private.exists_atlas_projectiveSpaceHilbertModel n U (le_max_left _ _) hκ
    (hU.trans ((le_max_left _ _).trans (le_max_right _ _))) fun P =>
      (le_ciSup Cardinal.bddAbove_of_small (ULift.up P : ULift.{u} (Polynomial ℚ))).trans
        ((le_max_right _ _).trans (le_max_right _ _))
  exact ⟨Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceHilbertModel n U, A, a, Stacks.AlgebraicGeometry.C1590Private.isAlgebraicSpace_projectiveSpaceHilbertModel n U,
    hs, he, hA⟩

end AlgebraicGeometry.C1590Private

end
