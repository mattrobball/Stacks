module

public import StacksFrontier.AlgebraicGeometry.Crystalline.FirstOrderAmbientSplitting
public import StacksFrontier.AlgebraicGeometry.Crystalline.FirstOrderProjectionFormulaIso

/-!
# The kernel of `F_{T'} ⟶ i_* F_T` and `F_T ⊗_{𝒪_T} Ω_{T/S,δ}`

Fix a global crystalline situation `(p, (S, I, γ), X)` of [Stacks, Tag 07MF], let `F` be a sheaf
of `𝒪_{X/S}`-modules on the big crystalline site and let `(U, T, δ)` be an object of `CRIS(X/S)`
with first-order universal thickening `(U, T', δ')` of [Stacks, Tag 07J2] and projection
`p₀ : T' ⟶ T`.

[Stacks, Tag 07J6] reads the connection `∇(s) = p₁^* s - p₀^* s` inside `F_T ⊗_{𝒪_T} Ω_{T/S,δ}`,
as the kernel of `p₁^* F_T ⟶ F_T`.  The sheaf `F_T ⊗_{𝒪_T} p₀_* 𝒪_{T'}` splits as
`(F_T ⊗_{𝒪_T} Ω_{T/S,δ}) ⊞ F_T` (`Crystalline.firstOrderThickeningStructureTensorSplitting`), and
`p₀_* F_{T'}` splits as `ker(i^* : p₀_* F_{T'} ⟶ F_T) ⊞ F_T`
(`Crystalline.GlobalCrystallineSituation.firstOrderAmbientSplitting`).  This module builds the
morphism comparing the two first summands out of a comparison of the two middle terms, and shows
that it is an isomorphism when the comparison map of [Stacks, Tag 07IQ] at `p₀` is one and the
comparison of the middle terms carries one section to the other.

## Main definitions

* `Crystalline.GlobalCrystallineSituation.ambientSchemeCrystalComparison`: the comparison map
  `p₀^* F_T ⟶ F_{T'}` of [Stacks, Tag 07IQ] between sheaves of modules on the ambient schemes.
* `Crystalline.GlobalCrystallineSituation.firstOrderTensorToAmbient`: the comparison
  `F_T ⊗_{𝒪_T} p₀_* 𝒪_{T'} ⟶ p₀_* F_{T'}` of the two middle terms.
* `Crystalline.GlobalCrystallineSituation.firstOrderKernelComparison`: the morphism
  `F_T ⊗_{𝒪_T} Ω_{T/S,δ} ⟶ ker(i^*)` it induces.
* `Crystalline.GlobalCrystallineSituation.firstOrderKernelIso`: that morphism as an isomorphism.

## Main results

* `Stacks.ShortComplex.isIso_of_splitting_of_section_eq`: for two split short complexes, an
  isomorphism of the middle terms carrying the section of one splitting to the section of the
  other induces an isomorphism of the first terms.
* `Crystalline.GlobalCrystallineSituation.isIso_firstOrderTensorToAmbient`: the comparison of the
  middle terms is an isomorphism as soon as
  `Crystalline.GlobalCrystallineSituation.ambientSchemeCrystalComparison` is one.
* `Crystalline.GlobalCrystallineSituation.isIso_firstOrderKernelComparison`: the comparison
  `F_T ⊗_{𝒪_T} Ω_{T/S,δ} ⟶ ker(i^*)` is an isomorphism under those two hypotheses.
* `Crystalline.GlobalCrystallineSituation.firstOrderTensorToAmbient_whiskerLeft_inlSheaf`: the
  second hypothesis follows from a statement about the projection-formula map alone.

## References

* [Stacks Project, Tag 07J6](https://stacks.math.columbia.edu/tag/07J6)
* [Stacks Project, Tag 07J2](https://stacks.math.columbia.edu/tag/07J2)
* [Stacks Project, Tag 07IQ](https://stacks.math.columbia.edu/tag/07IQ)
* [Stacks Project, Tag 0FZE](https://stacks.math.columbia.edu/tag/0FZE)
* [Stacks Project, Tag 07MF](https://stacks.math.columbia.edu/tag/07MF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
  MonoidalCategory

universe v u

noncomputable section

namespace Stacks.ShortComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Round trip through the first terms of two split short complexes, when the sections match. -/
private theorem round_trip_eq_id {S₁ S₂ : ShortComplex C}
    (h₁ : S₁.Splitting) (h₂ : S₂.Splitting) (e : S₁.X₂ ⟶ S₂.X₂) (e' : S₂.X₂ ⟶ S₁.X₂)
    (he : e ≫ e' = 𝟙 _) (k : S₂.X₃ ⟶ S₁.X₃) (hs : h₂.s ≫ e' = k ≫ h₁.s) :
    (S₁.f ≫ e ≫ h₂.r) ≫ S₂.f ≫ e' ≫ h₁.r = 𝟙 S₁.X₁ := by
  have key : (S₁.f ≫ e ≫ h₂.r) ≫ S₂.f ≫ e' ≫ h₁.r =
      S₁.f ≫ e ≫ (h₂.r ≫ S₂.f) ≫ e' ≫ h₁.r := by
    simp only [Category.assoc]
  rw [key, h₂.r_f]
  simp only [Preadditive.sub_comp, Category.id_comp, Preadditive.comp_sub, Category.assoc]
  rw [← Category.assoc h₂.s e' h₁.r, hs]
  simp [reassoc_of% he, h₁.s_r]

/-- **An isomorphism of the middle terms of two split short complexes which carries one section
to the other induces an isomorphism of the first terms.** -/
theorem isIso_of_splitting_of_section_eq {S₁ S₂ : ShortComplex C}
    (h₁ : S₁.Splitting) (h₂ : S₂.Splitting) (e : S₁.X₂ ≅ S₂.X₂) (w : S₁.X₃ ≅ S₂.X₃)
    (hse : h₁.s ≫ e.hom = w.hom ≫ h₂.s) :
    IsIso (S₁.f ≫ e.hom ≫ h₂.r) := by
  have hsei : h₂.s ≫ e.inv = w.inv ≫ h₁.s := by
    rw [Iso.comp_inv_eq, Category.assoc, hse, Iso.inv_hom_id_assoc]
  exact ⟨S₂.f ≫ e.inv ≫ h₁.r, round_trip_eq_id h₁ h₂ _ _ e.hom_inv_id _ hsei,
    round_trip_eq_id h₂ h₁ _ _ e.inv_hom_id _ hse⟩

end Stacks.ShortComplex

namespace Crystalline

attribute [local instance] Stacks.Crystalline.monoidalCategorySchemeModules

namespace GlobalCrystallineSituation

variable {S : Stacks.Crystalline.GlobalCrystallineSituation.{u}}
  (M : SheafOfModules.{u} (Stacks.Crystalline.GlobalCrystallineSituation.crystallineStructureSheaf S)) (A : Stacks.Crystalline.GlobalCrystallineSituation.Thickening S)

/-! ### The comparison map of [Stacks, Tag 07IQ] on the ambient schemes -/

/-- **The comparison map `p₀^* F_T ⟶ F_{T'}` of [Stacks, Tag 07IQ], between sheaves of modules
on the ambient schemes.**  It is the adjoint transpose of the `f`-map
`Crystalline.GlobalCrystallineSituation.firstOrderAmbientInclMap` along the adjunction between
`AlgebraicGeometry.Scheme.Modules.pullback` and `AlgebraicGeometry.Scheme.Modules.pushforward`
at the morphism of schemes `p₀ : T' ⟶ T`. -/
def _root_.Stacks.Crystalline.GlobalCrystallineSituation.ambientSchemeCrystalComparison :
    (Scheme.Modules.pullback (Stacks.Crystalline.GlobalCrystallineSituation.firstOrderThickeningSiteP₀ S A).targetHom.hom).obj
        (Stacks.Crystalline.GlobalCrystallineSituation.Thickening.ambientSchemeModule M A) ⟶
      Stacks.Crystalline.GlobalCrystallineSituation.Thickening.ambientSchemeModule M (Stacks.Crystalline.GlobalCrystallineSituation.firstOrderThickeningObject S A) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction
    (Stacks.Crystalline.GlobalCrystallineSituation.firstOrderThickeningSiteP₀ S A).targetHom.hom).homEquiv _ _).symm
      (Stacks.Crystalline.GlobalCrystallineSituation.firstOrderAmbientInclMap M A)

/-- **The comparison map recovers the `f`-map** when composed with the unit of the
adjunction. -/
theorem _root_.Stacks.Crystalline.GlobalCrystallineSituation.unit_comp_map_ambientSchemeCrystalComparison :
    (Scheme.Modules.pullbackPushforwardAdjunction
          (Stacks.Crystalline.GlobalCrystallineSituation.firstOrderThickeningSiteP₀ S A).targetHom.hom).unit.app
        (Stacks.Crystalline.GlobalCrystallineSituation.Thickening.ambientSchemeModule M A) ≫
      (Scheme.Modules.pushforward (Stacks.Crystalline.GlobalCrystallineSituation.firstOrderThickeningSiteP₀ S A).targetHom.hom).map
        (Stacks.Crystalline.GlobalCrystallineSituation.ambientSchemeCrystalComparison M A) =
    Stacks.Crystalline.GlobalCrystallineSituation.firstOrderAmbientInclMap M A := by
  have h : (Scheme.Modules.pullbackPushforwardAdjunction
      (Stacks.Crystalline.GlobalCrystallineSituation.firstOrderThickeningSiteP₀ S A).targetHom.hom).homEquiv _ _
        (Stacks.Crystalline.GlobalCrystallineSituation.ambientSchemeCrystalComparison M A) = Stacks.Crystalline.GlobalCrystallineSituation.firstOrderAmbientInclMap M A :=
    Equiv.apply_symm_apply _ _
  rwa [Adjunction.homEquiv_unit] at h

/-! ### The comparison of the two middle terms -/

/-- **The comparison `F_T ⊗_{𝒪_T} p₀_* 𝒪_{T'} ⟶ p₀_* F_{T'}` of the middle terms of the two
splittings.**  It is the projection-formula map
`Crystalline.firstOrderThickeningProjectionFormulaMap` followed by the direct image along `p₀`
of the comparison map
`Crystalline.GlobalCrystallineSituation.ambientSchemeCrystalComparison`. -/
def _root_.Stacks.Crystalline.GlobalCrystallineSituation.firstOrderTensorToAmbient :
    Stacks.Crystalline.firstOrderThickeningTensorUnitRestriction A.thickening.target S.S.scheme A.toBase.hom
        (Stacks.Crystalline.GlobalCrystallineSituation.Thickening.ambientSchemeModule M A) ⟶
      (Scheme.Modules.pushforward (Stacks.Crystalline.GlobalCrystallineSituation.firstOrderThickeningSiteP₀ S A).targetHom.hom).obj
        (Stacks.Crystalline.GlobalCrystallineSituation.Thickening.ambientSchemeModule M (Stacks.Crystalline.GlobalCrystallineSituation.firstOrderThickeningObject S A)) :=
  Stacks.Crystalline.firstOrderThickeningProjectionFormulaMap A.thickening.target S.S.scheme A.toBase.hom
      (Stacks.Crystalline.GlobalCrystallineSituation.Thickening.ambientSchemeModule M A) ≫
    (Scheme.Modules.pushforward (Stacks.Crystalline.GlobalCrystallineSituation.firstOrderThickeningSiteP₀ S A).targetHom.hom).map
      (Stacks.Crystalline.GlobalCrystallineSituation.ambientSchemeCrystalComparison M A)

/-- **The comparison of the middle terms is an isomorphism** as soon as the comparison map of
[Stacks, Tag 07IQ] at `p₀` is one. -/
theorem _root_.Stacks.Crystalline.GlobalCrystallineSituation.isIso_firstOrderTensorToAmbient
    (M : SheafOfModules.{u} (Stacks.Crystalline.GlobalCrystallineSituation.crystallineStructureSheaf S)) (A : Stacks.Crystalline.GlobalCrystallineSituation.Thickening S)
    (hc : IsIso (Stacks.Crystalline.GlobalCrystallineSituation.ambientSchemeCrystalComparison M A)) :
    IsIso (Stacks.Crystalline.GlobalCrystallineSituation.firstOrderTensorToAmbient M A) :=
  IsIso.comp_isIso' (Stacks.Crystalline.isIso_firstOrderThickeningProjectionFormulaMap _ _ _ _)
    (((Scheme.Modules.pushforward (Stacks.Crystalline.GlobalCrystallineSituation.firstOrderThickeningSiteP₀ S A).targetHom.hom).mapIso
      (@asIso _ _ _ _ _ hc)).isIso_hom)

/-! ### The comparison of the kernel with `F_T ⊗ Ω` -/

/-- **The canonical morphism `F_T ⊗_{𝒪_T} Ω_{T/S,δ} ⟶ ker(i^* : p₀_* F_{T'} ⟶ F_T)`**: the
inclusion `Crystalline.firstOrderThickeningTensorInr` of `F_T ⊗_{𝒪_T} Ω_{T/S,δ}` into
`F_T ⊗_{𝒪_T} p₀_* 𝒪_{T'}`, followed by the comparison
`Crystalline.GlobalCrystallineSituation.firstOrderTensorToAmbient` of the middle terms and by
the retraction `Crystalline.GlobalCrystallineSituation.firstOrderAmbientRetraction` of the
kernel inclusion. -/
def _root_.Stacks.Crystalline.GlobalCrystallineSituation.firstOrderKernelComparison :
    Stacks.Crystalline.firstOrderThickeningTensorDifferentials A.thickening.target S.S.scheme A.toBase.hom
        (Stacks.Crystalline.GlobalCrystallineSituation.Thickening.ambientSchemeModule M A) ⟶
      Stacks.Crystalline.GlobalCrystallineSituation.firstOrderAmbientKernel M A :=
  Stacks.Crystalline.firstOrderThickeningTensorInr A.thickening.target S.S.scheme A.toBase.hom
      (Stacks.Crystalline.GlobalCrystallineSituation.Thickening.ambientSchemeModule M A) ≫
    Stacks.Crystalline.GlobalCrystallineSituation.firstOrderTensorToAmbient M A ≫ Stacks.Crystalline.GlobalCrystallineSituation.firstOrderAmbientRetraction M A

/-- **The comparison of the middle terms carries one section to the other as soon as the
projection-formula map does**: if the comorphism `g ↦ (g, 0)` of `p₀` tensored with `F_T`, read
through the right unitor, composes with `Crystalline.firstOrderThickeningProjectionFormulaMap` to
the unit of the adjunction between `p₀^*` and `p₀_*`, then it composes with
`Crystalline.GlobalCrystallineSituation.firstOrderTensorToAmbient` to
`Crystalline.GlobalCrystallineSituation.firstOrderAmbientInclMap`. -/
theorem _root_.Stacks.Crystalline.GlobalCrystallineSituation.firstOrderTensorToAmbient_whiskerLeft_inlSheaf
    (h : (Stacks.Crystalline.GlobalCrystallineSituation.Thickening.ambientSchemeModule M A ◁
        Stacks.Crystalline.firstOrderThickeningInlSheaf A.thickening.target S.S.scheme A.toBase.hom) ≫
          Stacks.Crystalline.firstOrderThickeningProjectionFormulaMap A.thickening.target S.S.scheme A.toBase.hom
            (Stacks.Crystalline.GlobalCrystallineSituation.Thickening.ambientSchemeModule M A) =
        (ρ_ (Stacks.Crystalline.GlobalCrystallineSituation.Thickening.ambientSchemeModule M A)).hom ≫
          (Scheme.Modules.pullbackPushforwardAdjunction
              (Stacks.Crystalline.GlobalCrystallineSituation.firstOrderThickeningSiteP₀ S A).targetHom.hom).unit.app
            (Stacks.Crystalline.GlobalCrystallineSituation.Thickening.ambientSchemeModule M A)) :
    (Stacks.Crystalline.GlobalCrystallineSituation.Thickening.ambientSchemeModule M A ◁
        Stacks.Crystalline.firstOrderThickeningInlSheaf A.thickening.target S.S.scheme A.toBase.hom) ≫
          Stacks.Crystalline.GlobalCrystallineSituation.firstOrderTensorToAmbient M A =
      (ρ_ (Stacks.Crystalline.GlobalCrystallineSituation.Thickening.ambientSchemeModule M A)).hom ≫ Stacks.Crystalline.GlobalCrystallineSituation.firstOrderAmbientInclMap M A := by
  have e1 : (Stacks.Crystalline.GlobalCrystallineSituation.Thickening.ambientSchemeModule M A ◁
        Stacks.Crystalline.firstOrderThickeningInlSheaf A.thickening.target S.S.scheme A.toBase.hom) ≫
          Stacks.Crystalline.GlobalCrystallineSituation.firstOrderTensorToAmbient M A =
      ((Stacks.Crystalline.GlobalCrystallineSituation.Thickening.ambientSchemeModule M A ◁
        Stacks.Crystalline.firstOrderThickeningInlSheaf A.thickening.target S.S.scheme A.toBase.hom) ≫
          Stacks.Crystalline.firstOrderThickeningProjectionFormulaMap A.thickening.target S.S.scheme A.toBase.hom
            (Stacks.Crystalline.GlobalCrystallineSituation.Thickening.ambientSchemeModule M A)) ≫
        (Scheme.Modules.pushforward (Stacks.Crystalline.GlobalCrystallineSituation.firstOrderThickeningSiteP₀ S A).targetHom.hom).map
          (Stacks.Crystalline.GlobalCrystallineSituation.ambientSchemeCrystalComparison M A) :=
    (Category.assoc _ _ _).symm
  rw [e1, h]
  exact (Category.assoc _ _ _).trans
    (congrArg (fun k ↦ (ρ_ (Stacks.Crystalline.GlobalCrystallineSituation.Thickening.ambientSchemeModule M A)).hom ≫ k)
      (Stacks.Crystalline.GlobalCrystallineSituation.unit_comp_map_ambientSchemeCrystalComparison M A))

/-- **The canonical morphism `F_T ⊗_{𝒪_T} Ω_{T/S,δ} ⟶ ker(i^*)` is an isomorphism**, the
identification of [Stacks, Tag 07J6] at the level of sheaves of `𝒪_T`-modules, provided the
comparison map `Crystalline.GlobalCrystallineSituation.ambientSchemeCrystalComparison` is an
isomorphism (`hc`) and `Crystalline.GlobalCrystallineSituation.firstOrderTensorToAmbient` carries
the section `p₀^♯ ⊗ F_T` of one splitting to the section `p₀^*` of the other (`hnorm`). -/
theorem _root_.Stacks.Crystalline.GlobalCrystallineSituation.isIso_firstOrderKernelComparison
    (hc : IsIso (Stacks.Crystalline.GlobalCrystallineSituation.ambientSchemeCrystalComparison M A))
    (hnorm : (Stacks.Crystalline.GlobalCrystallineSituation.Thickening.ambientSchemeModule M A ◁
        Stacks.Crystalline.firstOrderThickeningInlSheaf A.thickening.target S.S.scheme A.toBase.hom) ≫
          Stacks.Crystalline.GlobalCrystallineSituation.firstOrderTensorToAmbient M A =
        (ρ_ (Stacks.Crystalline.GlobalCrystallineSituation.Thickening.ambientSchemeModule M A)).hom ≫ Stacks.Crystalline.GlobalCrystallineSituation.firstOrderAmbientInclMap M A) :
    IsIso (Stacks.Crystalline.GlobalCrystallineSituation.firstOrderKernelComparison M A) :=
  Stacks.ShortComplex.isIso_of_splitting_of_section_eq
    (Stacks.Crystalline.firstOrderThickeningStructureTensorSplitting A.thickening.target S.S.scheme A.toBase.hom
      (Stacks.Crystalline.GlobalCrystallineSituation.Thickening.ambientSchemeModule M A))
    (Stacks.Crystalline.GlobalCrystallineSituation.firstOrderAmbientSplitting M A)
    (@asIso _ _ _ _ _ (Stacks.Crystalline.GlobalCrystallineSituation.isIso_firstOrderTensorToAmbient M A hc))
    (ρ_ (Stacks.Crystalline.GlobalCrystallineSituation.Thickening.ambientSchemeModule M A)) hnorm

/-- **The identification of [Stacks, Tag 07J6] as an isomorphism**, under the hypotheses of
`Crystalline.GlobalCrystallineSituation.isIso_firstOrderKernelComparison`:

`F_T ⊗_{𝒪_T} Ω_{T/S,δ} ≅ ker(i^* : p₀_* F_{T'} ⟶ F_T)`,

whose underlying morphism is the canonical one
`Crystalline.GlobalCrystallineSituation.firstOrderKernelComparison`. -/
def _root_.Stacks.Crystalline.GlobalCrystallineSituation.firstOrderKernelIso
    (hc : IsIso (Stacks.Crystalline.GlobalCrystallineSituation.ambientSchemeCrystalComparison M A))
    (hnorm : (Stacks.Crystalline.GlobalCrystallineSituation.Thickening.ambientSchemeModule M A ◁
        Stacks.Crystalline.firstOrderThickeningInlSheaf A.thickening.target S.S.scheme A.toBase.hom) ≫
          Stacks.Crystalline.GlobalCrystallineSituation.firstOrderTensorToAmbient M A =
        (ρ_ (Stacks.Crystalline.GlobalCrystallineSituation.Thickening.ambientSchemeModule M A)).hom ≫ Stacks.Crystalline.GlobalCrystallineSituation.firstOrderAmbientInclMap M A) :
    Stacks.Crystalline.firstOrderThickeningTensorDifferentials A.thickening.target S.S.scheme A.toBase.hom
        (Stacks.Crystalline.GlobalCrystallineSituation.Thickening.ambientSchemeModule M A) ≅
      Stacks.Crystalline.GlobalCrystallineSituation.firstOrderAmbientKernel M A :=
  @asIso _ _ _ _ _ (Stacks.Crystalline.GlobalCrystallineSituation.isIso_firstOrderKernelComparison M A hc hnorm)

/-- The isomorphism of
`Crystalline.GlobalCrystallineSituation.firstOrderKernelIso` is the canonical morphism. -/
theorem _root_.Stacks.Crystalline.GlobalCrystallineSituation.firstOrderKernelIso_hom
    (hc : IsIso (Stacks.Crystalline.GlobalCrystallineSituation.ambientSchemeCrystalComparison M A))
    (hnorm : (Stacks.Crystalline.GlobalCrystallineSituation.Thickening.ambientSchemeModule M A ◁
        Stacks.Crystalline.firstOrderThickeningInlSheaf A.thickening.target S.S.scheme A.toBase.hom) ≫
          Stacks.Crystalline.GlobalCrystallineSituation.firstOrderTensorToAmbient M A =
        (ρ_ (Stacks.Crystalline.GlobalCrystallineSituation.Thickening.ambientSchemeModule M A)).hom ≫ Stacks.Crystalline.GlobalCrystallineSituation.firstOrderAmbientInclMap M A) :
    (Stacks.Crystalline.GlobalCrystallineSituation.firstOrderKernelIso M A hc hnorm).hom = Stacks.Crystalline.GlobalCrystallineSituation.firstOrderKernelComparison M A := rfl

end GlobalCrystallineSituation

end Crystalline

end

end
