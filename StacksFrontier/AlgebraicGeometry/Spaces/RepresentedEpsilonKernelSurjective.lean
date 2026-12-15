module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleLocalDual
public import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedEpsilonKernelLocal

/-!
# Stacks 0D0X: local surjectivity of the comparison of degree `-1` cohomology sheaves

Step M4 of the proof of Stacks 0D0X shows that the adjunct `ε^*𝒦₀ ⟶ 𝒦` of
`κ_{-1} : 𝒦₀ ⟶ ε_*𝒦` is an isomorphism by checking that its concrete model
`V ↦ (𝒪_X(V) ⊗_{𝒪_{X₀}(L V)} 𝒦₀(L V) ⟶ 𝒦(V))` is locally bijective.  This file provides the
Zariski half of the generators: over an affine Zariski square `Z ⊆ f_0^{-1}W`, every chart class
`h ∈ H₁(L_{𝒪_X(ε Z)/𝒪_Y(ε W)})` gives a section `m_h` of `𝒦₀` over `Z` whose image under
`κ_{-1}` is the section of `𝒦` attached to `h`.

## Main results

* `AlgebraicGeometry.Space.representedZariskiKernelSection`: the section `m_h` of `𝒦₀` over `Z`.
* `AlgebraicGeometry.Space.isAffine_representedEpsilonFunctor_obj`: the étale chart `ε(Z)` of an
  affine Zariski open is affine.
* `AlgebraicGeometry.Space.representedEpsilonKernelHom_app_representedZariskiKernelSection`:
  `κ_{-1}(m_h)` is the section of `𝒦` over `ε Z` attached to `h`.
* `AlgebraicGeometry.Space.representedEpsilonKernelModel_isLocallySurjective`: **the model
  `AlgebraicGeometry.Space.representedEpsilonKernelModel` of the adjunct of `κ_{-1}` is locally
  surjective.**  The charts `ε Z` of the affine Zariski squares cover `X_ét`; over such a chart a
  section of `𝒦` is locally `Σ sⱼ · (k_{hⱼ})|` (`chartKernelPresheafHom_imageSieve_mem`), and
  `s · (k_h)| = s • κ_{-1}(m_h)|` is the image of `s ⊗ m_h|`.

## Implementation notes

The three spellings of the sheaves involved (the chart files', the one of `NL_{X/Y}`, and the
transport to the lifted rings) are crossed only in small lemmas whose crossing is generic:
`Stacks.UniverseLift.ringTransportEquivalence_eq_map_of_eq` and
`Stacks.PresheafOfModules.imageSieve_whiskerLeft_over_arrows`.  Stating the same equations
directly at the concrete sheaves exhausts the elaborator's budget.
-/

attribute [local instance] Stacks.AlgebraicGeometry.Space.hasSheafify_representedZariski_addCommGrpCat
attribute [local instance] Stacks.AlgebraicGeometry.Space.isContinuous_representedEpsilonFunctor

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Stacks.Sheaves.ToposPushforward

universe u

namespace Stacks.SheafOfModules

universe v₁ u₁ w₁ z₁

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
  {_ : HasWeakSheafify J CommRingCat.{w₁}}
  {_ : J.HasSheafCompose (forget₂ CommRingCat.{w₁} RingCat.{w₁})}

/-- **A class of `H₁` of the sections gives a section of the degree `-1` cohomology sheaf**: the
kernel of the differential of `NL_{B/A}` has a section over `U` whose image in `NL^{-1}` is the
image of `z`. -/
theorem exists_kernel_section_sectionsH1NaiveCotangent
    (_ : HasSheafify J AddCommGrpCat.{max u₁ v₁ w₁ z₁}) (A B : Sheaf J CommRingCat.{w₁})
    (a : A ⟶ B) (U : Cᵒᵖ)
    (z : @Algebra.H1Cotangent (ToType (A.obj.obj U)) (ToType (B.obj.obj U)) _ _
      (algebraSections J A B a U)) :
    ∃ m : ToType ((kernel ((naiveCotangentComplex.{v₁, u₁, w₁, z₁} J A B a).d (-1) 0)).val.obj U),
      (kernel.ι ((naiveCotangentComplex.{v₁, u₁, w₁, z₁} J A B a).d (-1) 0)).val.app U m =
        sectionsH1NaiveCotangent.{v₁, u₁, w₁, z₁} J A B a U z := by
  obtain ⟨k, hk⟩ := exists_kernel_section _ U _
    (sectionsH1Comparison_d.{v₁, u₁, w₁, z₁} J A B a U z)
  exact ⟨(canonicalConormalKernelIso.{v₁, u₁, w₁, z₁} J A B a).hom.val.app U k,
    canonicalConormalKernelIso_hom_app_ι.{v₁, u₁, w₁, z₁} J A B a U k z hk⟩

end Stacks.SheafOfModules

namespace Stacks.UniverseLift

universe v₃ u₃ r₃ m₃ z₃

variable {C : Type u₃} [Category.{v₃} C] {J : GrothendieckTopology C}

/-- **An equation of sections read in the transport of a sheaf of modules to the universe lift
of its ring**: the transport keeps the sections and the restriction maps. -/
theorem ringTransportEquivalence_eq_map_of_eq (O : Sheaf J CommRingCat.{r₃})
    (N : _root_.SheafOfModules.{m₃} (Stacks.SheafOfModules.Tensor.ringSheaf O)) {X X' : Cᵒᵖ}
    (f : X ⟶ X') (y : ToType (N.val.obj X)) (a : ToType (N.val.obj X'))
    (h : a = N.val.map f y) :
    (show ToType (((ringTransportEquivalence.{m₃, z₃} O).functor.obj N).val.obj X') from a) =
      ((ringTransportEquivalence.{m₃, z₃} O).functor.obj N).val.map f y :=
  h

end Stacks.UniverseLift

namespace Stacks.PresheafOfModules

universe v₂ u₂ w₂

variable {C : Type u₂} [Category.{v₂} C] {R : Cᵒᵖ ⥤ RingCat.{w₂}}

/-- A preimage over `V ⟶ U` in a slice puts `V ⟶ U` in the image sieve of the restriction of a
morphism of presheaves of modules to the slice. -/
theorem imageSieve_whiskerLeft_over_arrows {M N : _root_.PresheafOfModules.{w₂} R} (c : M ⟶ N)
    {Y : C} {U V : Over Y} (g : V ⟶ U) (y : N.obj (op U.left)) (t : M.obj (op V.left))
    (h : c.app (op V.left) t = N.map g.left.op y) :
    (Presheaf.imageSieve (Functor.whiskerLeft (Over.forget Y).op
      ((_root_.PresheafOfModules.toPresheaf R).map c)) y).arrows g :=
  ⟨t, h⟩

end Stacks.PresheafOfModules

namespace AlgebraicGeometry.Space

section Chart

attribute [local instance 1] Stacks.CategoryTheory.Sheaf.hasWeakSheafifyCommRingCat

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (f : X ⟶ Y) (d : Stacks.AlgebraicGeometry.Space.ChartDiagram B S hS X.obj Y.obj f.hom)

/-- **The comparison of a chart on a pure tensor**: `s ⊗ m ↦ s · 𝒦(U ⟶ V)(k_m)`, read in the
sections of `𝒦` over the étale chart `U`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartKernelPresheafHom_app_tmul (V : Over d.U)
    (s : ToType ((Stacks.AlgebraicGeometry.Space.chartSliceRing B S hS f d).obj.obj (op V))) (m : Stacks.AlgebraicGeometry.Space.chartH1GlobalModule B S hS f d) :
    ((Stacks.AlgebraicGeometry.Space.chartKernelPresheafHom B S hS f d).app (op V)).hom
        (s ⊗ₜ[Stacks.AlgebraicGeometry.Space.chartGlobalRing B S hS f d] m) =
      (show ToType ((Stacks.SheafOfModules.Tensor.ringSheaf
          (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS X).O).obj.obj (op V.left)) from s) •
        (Stacks.AlgebraicGeometry.Space.naiveCotangentKernel B S hS f).val.map V.hom.op
          (Stacks.AlgebraicGeometry.Space.chartKernelSection B S hS f d (Stacks.AlgebraicGeometry.Space.chartH1Down B S hS f d m)) :=
  Stacks.Cohomology.SiteModules.sectionTensorPresheafHomOfSections_app_tmul.{u + 1, u, u, u}
    (O := Stacks.AlgebraicGeometry.Space.chartSliceRing B S hS f d) (Stacks.AlgebraicGeometry.Space.chartKernelTheta B S hS f d) (op V) s m


end Chart

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {U V : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
  (φ : U ⟶ V) {Z : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U).Opens}
  {W : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V).Opens}

/-- A chart class `h` gives a section of `𝒦₀` over `Z` whose image in `NL^{-1}_{X₀/Y₀}` is the
image of `h` carried to `H₁` of the Zariski sections over `Z`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.exists_representedZariskiKernelSection
    (hZW : Z ≤ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map φ ⁻¹ᵁ W)
    (h : Stacks.AlgebraicGeometry.Space.chartH1 B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS φ)
      (Stacks.AlgebraicGeometry.Space.representedEpsilonChartDiagram B S hS φ hZW)) :
    ∃ m : ToType
        ((kernel ((Stacks.AlgebraicGeometry.Space.representedZariskiToposNaiveCotangentComplex B S hS φ).d (-1) 0)).val.obj
          (op Z)),
      (kernel.ι ((Stacks.AlgebraicGeometry.Space.representedZariskiToposNaiveCotangentComplex B S hS φ).d (-1) 0)).val.app
          (op Z) m =
        Stacks.SheafOfModules.sectionsH1NaiveCotangent.{u, u, u, u + 1} _ _ _
          (Stacks.AlgebraicGeometry.Space.representedZariskiSchemeHom B S hS φ).fSharpInverseImage (op Z)
          (Stacks.AlgebraicGeometry.Space.representedChartToZariskiH1 B S hS φ hZW h) :=
  Stacks.SheafOfModules.exists_kernel_section_sectionsH1NaiveCotangent.{u, u, u, u + 1}
    _ (Stacks.AlgebraicGeometry.Space.hasSheafify_representedZariski_addCommGrpCat B S hS U) _ _ _ (op Z) _

/-- **The section `m_h` of `𝒦₀` over `Z` attached to a chart class `h`**: its image in
`NL^{-1}_{X₀/Y₀}` is the image of `h` carried to `H₁` of the Zariski sections over `Z`. -/
def _root_.Stacks.AlgebraicGeometry.Space.representedZariskiKernelSection (hZW : Z ≤ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map φ ⁻¹ᵁ W)
    (h : Stacks.AlgebraicGeometry.Space.chartH1 B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS φ)
      (Stacks.AlgebraicGeometry.Space.representedEpsilonChartDiagram B S hS φ hZW)) :
    ToType ((kernel ((Stacks.AlgebraicGeometry.Space.representedZariskiToposNaiveCotangentComplex B S hS φ).d (-1) 0)).val.obj
      (op Z)) :=
  (Stacks.AlgebraicGeometry.Space.exists_representedZariskiKernelSection B S hS φ hZW h).choose

/-- The image of `representedZariskiKernelSection` in `NL^{-1}_{X₀/Y₀}` is the image of the
chart class carried to `H₁` of the Zariski sections over `Z`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.kernel_ι_representedZariskiKernelSection
    (hZW : Z ≤ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map φ ⁻¹ᵁ W)
    (h : Stacks.AlgebraicGeometry.Space.chartH1 B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS φ)
      (Stacks.AlgebraicGeometry.Space.representedEpsilonChartDiagram B S hS φ hZW)) :
    (kernel.ι ((Stacks.AlgebraicGeometry.Space.representedZariskiToposNaiveCotangentComplex B S hS φ).d (-1) 0)).val.app (op Z)
        (Stacks.AlgebraicGeometry.Space.representedZariskiKernelSection B S hS φ hZW h) =
      Stacks.SheafOfModules.sectionsH1NaiveCotangent.{u, u, u, u + 1} _ _ _
        (Stacks.AlgebraicGeometry.Space.representedZariskiSchemeHom B S hS φ).fSharpInverseImage (op Z)
        (Stacks.AlgebraicGeometry.Space.representedChartToZariskiH1 B S hS φ hZW h) :=
  (Stacks.AlgebraicGeometry.Space.exists_representedZariskiKernelSection B S hS φ hZW h).choose_spec

/-- **The étale chart of an affine Zariski open is affine**: the scheme underlying `ε(Z)` is the
open subscheme `Z`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isAffine_representedEpsilonFunctor_obj (T : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    {Z : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T).Opens} (hZ : IsAffineOpen Z) :
    IsAffine ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS (yoneda.obj T) ⋙ Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj
      ((Stacks.AlgebraicGeometry.Space.representedEpsilonFunctor B S hS T).obj Z)) :=
  hZ

/-- **`κ_{-1}(m_h)` is the section of `𝒦` attached to `h`.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedEpsilonKernelHom_app_representedZariskiKernelSection
    (hZW : Z ≤ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map φ ⁻¹ᵁ W)
    (h : Stacks.AlgebraicGeometry.Space.chartH1 B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS φ)
      (Stacks.AlgebraicGeometry.Space.representedEpsilonChartDiagram B S hS φ hZW)) :
    (Stacks.AlgebraicGeometry.Space.representedEpsilonKernelHom B S hS φ).val.app (op Z)
        (Stacks.AlgebraicGeometry.Space.representedZariskiKernelSection B S hS φ hZW h) =
      (Stacks.AlgebraicGeometry.Space.representedNaiveCotangentKernelIso B S hS φ).hom.val.app
        (op ((Stacks.AlgebraicGeometry.Space.representedToZariskiRingedToposSiteHom B S hS U).u.obj Z))
        (Stacks.AlgebraicGeometry.Space.chartKernelSection B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS φ)
          (Stacks.AlgebraicGeometry.Space.representedEpsilonChartDiagram B S hS φ hZW) h) :=
  Stacks.AlgebraicGeometry.Space.representedEpsilonKernelHom_app_chartKernelSection B S hS φ hZW h _
    (Stacks.AlgebraicGeometry.Space.kernel_ι_representedZariskiKernelSection B S hS φ hZW h)

attribute [local instance] Stacks.AlgebraicGeometry.Space.isContinuous_representedToZariskiRingedToposSiteHom_u

/-- **The concrete model of the adjunct of `κ_{-1}`**: the map of presheaves
`V ↦ (𝒪_X(V) ⊗_{𝒪_{X₀}(L V)} 𝒦₀(L V) ⟶ 𝒦(V))`, `s ⊗ m ↦ s • 𝒦(V ⟶ ε(L V))(κ_{-1} m)`, over
the universe lifts of the structure rings. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.representedEpsilonKernelModel :=
  ((Stacks.PullbackLeftAdjoint.modelAdjunction (Stacks.AlgebraicGeometry.Space.representedImageOpenEpsilonAdjunction B S hS U)
    (Stacks.PullbackLeftAdjoint.commRingHom (Stacks.UniverseLift.liftedRingHom.{u + 1}
      (Stacks.AlgebraicGeometry.Space.representedToZariskiRingedToposSiteHom B S hS U).fSharpRing))
    (Stacks.UniverseLift.liftedRingHom.{u + 1}
      (Stacks.AlgebraicGeometry.Space.representedToZariskiRingedToposSiteHom B S hS U).fSharpRing).hom
    (Stacks.PullbackLeftAdjoint.ringHom_commRingHom _)).homEquiv _ _).symm
      (Stacks.UniverseLift.liftedPushforwardHom.{u + 1, u + 1}
        (Stacks.AlgebraicGeometry.Space.representedToZariskiRingedToposSiteHom B S hS U).fSharpRing
        (Stacks.AlgebraicGeometry.Space.representedEpsilonKernelHom B S hS φ)).val

/-- **The model map on the generator `1 ⊗ m|`**, in the spelling of the lifted rings: for a
section `m` of `𝒦₀` over `Z` and a morphism `g : A ⟶ ε Z`, the tensor `1 ⊗ m|_{L A}` is sent to
`κ_{-1}(m)|_A`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedEpsilonKernelModel_app_tmul_one_map
    (Z : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U).Opens)
    (m : ToType ((kernel ((Stacks.AlgebraicGeometry.Space.representedZariskiToposNaiveCotangentComplex B S hS φ).d (-1) 0)).val.obj
      (op Z)))
    (A : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj U)) (g : A ⟶ (Stacks.AlgebraicGeometry.Space.representedEpsilonFunctor B S hS U).obj Z) :
    (Stacks.AlgebraicGeometry.Space.representedEpsilonKernelModel B S hS φ).app (op A)
        (Stacks.PullbackModel.tmul
          ((Stacks.PullbackLeftAdjoint.transposeRingHom
            (Stacks.AlgebraicGeometry.Space.representedImageOpenEpsilonAdjunction B S hS U)
            (Stacks.PullbackLeftAdjoint.commRingHom (Stacks.UniverseLift.liftedRingHom.{u + 1}
              (Stacks.AlgebraicGeometry.Space.representedToZariskiRingedToposSiteHom B S hS U).fSharpRing))).app (op A)).hom 1
          (((Stacks.UniverseLift.ringTransportEquivalence.{u + 1, u + 1}
              (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U)).O).functor.obj
              (kernel ((Stacks.AlgebraicGeometry.Space.representedZariskiToposNaiveCotangentComplex B S hS φ).d (-1) 0))).val.map
            (((Stacks.AlgebraicGeometry.Space.representedImageOpenEpsilonAdjunction B S hS U).homEquiv A Z).symm g).op m)) =
      ((Stacks.UniverseLift.ringTransportEquivalence.{u + 1, u + 1}
          (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS (Stacks.AlgebraicGeometry.Space.representedAlgebraicSpace B S hS U)).O).functor.obj
          (kernel ((Stacks.AlgebraicGeometry.Space.representedSpaceNaiveCotangentComplex B S hS φ).d (-1) 0))).val.map g.op
        ((Stacks.UniverseLift.liftedPushforwardHom.{u + 1, u + 1}
          (Stacks.AlgebraicGeometry.Space.representedToZariskiRingedToposSiteHom B S hS U).fSharpRing
          (Stacks.AlgebraicGeometry.Space.representedEpsilonKernelHom B S hS φ)).val.app (op Z) m) :=
  Stacks.PullbackLeftAdjoint.modelAdjunction_homEquiv_symm_app_tmul_one_map
    (Stacks.AlgebraicGeometry.Space.representedImageOpenEpsilonAdjunction B S hS U)
    (Stacks.PullbackLeftAdjoint.commRingHom (Stacks.UniverseLift.liftedRingHom.{u + 1}
      (Stacks.AlgebraicGeometry.Space.representedToZariskiRingedToposSiteHom B S hS U).fSharpRing))
    (Stacks.UniverseLift.liftedRingHom.{u + 1}
      (Stacks.AlgebraicGeometry.Space.representedToZariskiRingedToposSiteHom B S hS U).fSharpRing).hom
    (Stacks.PullbackLeftAdjoint.ringHom_commRingHom _)
    (Stacks.UniverseLift.liftedPushforwardHom.{u + 1, u + 1}
        (Stacks.AlgebraicGeometry.Space.representedToZariskiRingedToposSiteHom B S hS U).fSharpRing
        (Stacks.AlgebraicGeometry.Space.representedEpsilonKernelHom B S hS φ)).val g m

/-- The model map on `1 ⊗ m_h|`, `m_h` the section of `𝒦₀` attached to a chart class `h`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedEpsilonKernelModel_app_tmul_one_representedZariskiKernelSection
    (hZW : Z ≤ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map φ ⁻¹ᵁ W)
    (h : Stacks.AlgebraicGeometry.Space.chartH1 B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS φ)
      (Stacks.AlgebraicGeometry.Space.representedEpsilonChartDiagram B S hS φ hZW))
    (A : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj U)) (g : A ⟶ (Stacks.AlgebraicGeometry.Space.representedEpsilonFunctor B S hS U).obj Z) :
    (Stacks.AlgebraicGeometry.Space.representedEpsilonKernelModel B S hS φ).app (op A)
        (Stacks.PullbackModel.tmul
          ((Stacks.PullbackLeftAdjoint.transposeRingHom
            (Stacks.AlgebraicGeometry.Space.representedImageOpenEpsilonAdjunction B S hS U)
            (Stacks.PullbackLeftAdjoint.commRingHom (Stacks.UniverseLift.liftedRingHom.{u + 1}
              (Stacks.AlgebraicGeometry.Space.representedToZariskiRingedToposSiteHom B S hS U).fSharpRing))).app (op A)).hom 1
          (((Stacks.UniverseLift.ringTransportEquivalence.{u + 1, u + 1}
              (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U)).O).functor.obj
              (kernel ((Stacks.AlgebraicGeometry.Space.representedZariskiToposNaiveCotangentComplex B S hS φ).d (-1) 0))).val.map
            (((Stacks.AlgebraicGeometry.Space.representedImageOpenEpsilonAdjunction B S hS U).homEquiv A Z).symm g).op
            (Stacks.AlgebraicGeometry.Space.representedZariskiKernelSection B S hS φ hZW h))) =
      ((Stacks.UniverseLift.ringTransportEquivalence.{u + 1, u + 1}
          (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS (Stacks.AlgebraicGeometry.Space.representedAlgebraicSpace B S hS U)).O).functor.obj
          (kernel ((Stacks.AlgebraicGeometry.Space.representedSpaceNaiveCotangentComplex B S hS φ).d (-1) 0))).val.map g.op
        ((Stacks.AlgebraicGeometry.Space.representedNaiveCotangentKernelIso B S hS φ).hom.val.app
          (op ((Stacks.AlgebraicGeometry.Space.representedToZariskiRingedToposSiteHom B S hS U).u.obj Z))
          (Stacks.AlgebraicGeometry.Space.chartKernelSection B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS φ)
            (Stacks.AlgebraicGeometry.Space.representedEpsilonChartDiagram B S hS φ hZW) h)) :=
  (Stacks.AlgebraicGeometry.Space.representedEpsilonKernelModel_app_tmul_one_map B S hS φ Z _ A g).trans
    (congrArg _ (Stacks.AlgebraicGeometry.Space.representedEpsilonKernelHom_app_representedZariskiKernelSection B S hS φ hZW h))

/-- **The comparison of the chart on a pure tensor, through `e`, is in the image of the model
map**: `e(s · (θ m)|_V) = s • (1 ⊗ m_h|)` is the image of `s ⊗ (1 ⊗ m_h|)`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.exists_representedEpsilonKernelModel_app_eq_chartKernelPresheafHom_tmul
    (hZW : Z ≤ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map φ ⁻¹ᵁ W)
    (V : Over (Stacks.AlgebraicGeometry.Space.representedEpsilonChartDiagram B S hS φ hZW).U)
    (s : ToType ((Stacks.AlgebraicGeometry.Space.chartSliceRing B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS φ)
      (Stacks.AlgebraicGeometry.Space.representedEpsilonChartDiagram B S hS φ hZW)).obj.obj (op V)))
    (m : Stacks.AlgebraicGeometry.Space.chartH1GlobalModule B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS φ)
      (Stacks.AlgebraicGeometry.Space.representedEpsilonChartDiagram B S hS φ hZW)) :
    ∃ t, (Stacks.AlgebraicGeometry.Space.representedEpsilonKernelModel B S hS φ).app (op V.left) t =
      (Stacks.AlgebraicGeometry.Space.representedNaiveCotangentKernelIso B S hS φ).hom.val.app (op V.left)
        (((Stacks.AlgebraicGeometry.Space.chartKernelPresheafHom B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS φ)
          (Stacks.AlgebraicGeometry.Space.representedEpsilonChartDiagram B S hS φ hZW)).app (op V)).hom
          (s ⊗ₜ[Stacks.AlgebraicGeometry.Space.chartGlobalRing B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS φ)
            (Stacks.AlgebraicGeometry.Space.representedEpsilonChartDiagram B S hS φ hZW)] m)) := by
  let T := ((Stacks.PullbackLeftAdjoint.transposeRingHom
    (Stacks.AlgebraicGeometry.Space.representedImageOpenEpsilonAdjunction B S hS U)
    (Stacks.PullbackLeftAdjoint.commRingHom (Stacks.UniverseLift.liftedRingHom.{u + 1}
      (Stacks.AlgebraicGeometry.Space.representedToZariskiRingedToposSiteHom B S hS U).fSharpRing))).app (op V.left)).hom
  let x := ((Stacks.UniverseLift.ringTransportEquivalence.{u + 1, u + 1}
      (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U)).O).functor.obj
      (kernel ((Stacks.AlgebraicGeometry.Space.representedZariskiToposNaiveCotangentComplex B S hS φ).d (-1) 0))).val.map
    (((Stacks.AlgebraicGeometry.Space.representedImageOpenEpsilonAdjunction B S hS U).homEquiv V.left Z).symm V.hom).op
    (Stacks.AlgebraicGeometry.Space.representedZariskiKernelSection B S hS φ hZW (Stacks.AlgebraicGeometry.Space.chartH1Down B S hS _ _ m))
  refine ⟨Stacks.PullbackModel.tmul T (ULift.up.{u + 1} s) x, ?_⟩
  refine (congrArg ((Stacks.AlgebraicGeometry.Space.representedEpsilonKernelModel B S hS φ).app (op V.left))
    ((congrArg (Stacks.PullbackModel.tmul T · x) (mul_one _).symm).trans
      (Stacks.PullbackModel.smul_tmul T _ 1 x).symm)).trans ?_
  refine (((Stacks.AlgebraicGeometry.Space.representedEpsilonKernelModel B S hS φ).app (op V.left)).hom.map_smul _ _).trans ?_
  refine (congrArg (@HSMul.hSMul _ _ _ _ _)
    (Stacks.AlgebraicGeometry.Space.representedEpsilonKernelModel_app_tmul_one_representedZariskiKernelSection B S hS φ hZW
      (Stacks.AlgebraicGeometry.Space.chartH1Down B S hS _ _ m) V.left V.hom)).trans ?_
  refine Eq.trans ?_ (congrArg ((Stacks.AlgebraicGeometry.Space.representedNaiveCotangentKernelIso B S hS φ).hom.val.app
    (op V.left)).hom (Stacks.AlgebraicGeometry.Space.chartKernelPresheafHom_app_tmul B S hS
      (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS φ) (Stacks.AlgebraicGeometry.Space.representedEpsilonChartDiagram B S hS φ hZW) V s m).symm)
  refine Eq.trans ?_ (((Stacks.AlgebraicGeometry.Space.representedNaiveCotangentKernelIso B S hS φ).hom.val.app
    (op V.left)).hom.map_smul _ _).symm
  exact congrArg (@HSMul.hSMul _ _ _ _ _) (PresheafOfModules.naturality_apply
    (Stacks.AlgebraicGeometry.Space.representedNaiveCotangentKernelIso B S hS φ).hom.val V.hom.op _).symm

/-- **The comparison of the chart, through `e`, lands in the image of the model map.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.exists_representedEpsilonKernelModel_app_eq_chartKernelPresheafHom
    (hZW : Z ≤ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map φ ⁻¹ᵁ W)
    (V : Over (Stacks.AlgebraicGeometry.Space.representedEpsilonChartDiagram B S hS φ hZW).U)
    (x : Stacks.AlgebraicGeometry.Space.chartGlobalTensor B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS φ)
      (Stacks.AlgebraicGeometry.Space.representedEpsilonChartDiagram B S hS φ hZW) V) :
    ∃ t, (Stacks.AlgebraicGeometry.Space.representedEpsilonKernelModel B S hS φ).app (op V.left) t =
      (Stacks.AlgebraicGeometry.Space.representedNaiveCotangentKernelIso B S hS φ).hom.val.app (op V.left)
        (((Stacks.AlgebraicGeometry.Space.chartKernelPresheafHom B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS φ)
          (Stacks.AlgebraicGeometry.Space.representedEpsilonChartDiagram B S hS φ hZW)).app (op V)).hom x) := by
  let c := ((Stacks.AlgebraicGeometry.Space.representedEpsilonKernelModel B S hS φ).app (op V.left)).hom
  let k := ((Stacks.AlgebraicGeometry.Space.chartKernelPresheafHom B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS φ)
    (Stacks.AlgebraicGeometry.Space.representedEpsilonChartDiagram B S hS φ hZW)).app (op V)).hom
  let e := ((Stacks.AlgebraicGeometry.Space.representedNaiveCotangentKernelIso B S hS φ).hom.val.app (op V.left)).hom
  induction x using TensorProduct.inductionOn with
  | tmul s m =>
    exact Stacks.AlgebraicGeometry.Space.exists_representedEpsilonKernelModel_app_eq_chartKernelPresheafHom_tmul B S hS φ hZW V s m
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, (c.map_add a b).trans ((congrArg₂ (· + ·) ha hb).trans
      ((congrArg e (k.map_add x y)).trans (e.map_add _ _)).symm)⟩

/-- **The last step of local surjectivity**: through `e`, the comparison of the chart on a
preimage of `e⁻¹(y)|` is `y|`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedNaiveCotangentKernelIso_hom_app_chartKernelPresheafHom_of_eq
    (hZW : Z ≤ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map φ ⁻¹ᵁ W)
    {V' U'' : Over (Stacks.AlgebraicGeometry.Space.representedEpsilonChartDiagram B S hS φ hZW).U} (g : V' ⟶ U'')
    (y : ToType ((kernel ((Stacks.AlgebraicGeometry.Space.representedSpaceNaiveCotangentComplex B S hS φ).d (-1) 0)).val.obj
      (op U''.left)))
    (x : Stacks.AlgebraicGeometry.Space.chartGlobalTensor B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS φ)
      (Stacks.AlgebraicGeometry.Space.representedEpsilonChartDiagram B S hS φ hZW) V')
    (hx : ((Stacks.AlgebraicGeometry.Space.chartKernelPresheafHom B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS φ)
      (Stacks.AlgebraicGeometry.Space.representedEpsilonChartDiagram B S hS φ hZW)).app (op V')).hom x =
      (Stacks.AlgebraicGeometry.Space.naiveCotangentKernel B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS φ)).val.map g.left.op
        ((Stacks.AlgebraicGeometry.Space.representedNaiveCotangentKernelIso B S hS φ).inv.val.app (op U''.left) y)) :
    (Stacks.AlgebraicGeometry.Space.representedNaiveCotangentKernelIso B S hS φ).hom.val.app (op V'.left)
        (((Stacks.AlgebraicGeometry.Space.chartKernelPresheafHom B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS φ)
          (Stacks.AlgebraicGeometry.Space.representedEpsilonChartDiagram B S hS φ hZW)).app (op V')).hom x) =
      (kernel ((Stacks.AlgebraicGeometry.Space.representedSpaceNaiveCotangentComplex B S hS φ).d (-1) 0)).val.map g.left.op y := by
  refine (congrArg ((Stacks.AlgebraicGeometry.Space.representedNaiveCotangentKernelIso B S hS φ).hom.val.app (op V'.left)).hom
    hx).trans ?_
  refine (PresheafOfModules.naturality_apply (Stacks.AlgebraicGeometry.Space.representedNaiveCotangentKernelIso B S hS φ).hom.val
    g.left.op _).trans ?_
  exact congrArg _ (ConcreteCategory.congr_hom (congrArg (fun a => a.val.app (op U''.left))
    (Stacks.AlgebraicGeometry.Space.representedNaiveCotangentKernelIso B S hS φ).inv_hom_id) y)

/-- **Local surjectivity of the model of the adjunct of `κ_{-1}`.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedEpsilonKernelModel_isLocallySurjective :
    PresheafOfModules.IsLocallySurjective
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS (Stacks.AlgebraicGeometry.Space.representedAlgebraicSpace B S hS U)).J
      (Stacks.AlgebraicGeometry.Space.representedEpsilonKernelModel B S hS φ) := by
  refine Stacks.CategoryTheory.Presheaf.isLocallySurjective_of_coversTop _ _
    (Stacks.AlgebraicGeometry.Space.coversTop_representedEpsilonFunctor_affineSquare B S hS φ) fun i => ⟨fun {U''} y => ?_⟩
  obtain ⟨⟨Z, W⟩, hZ, hW, hZW⟩ := i
  have hmem := Stacks.AlgebraicGeometry.Space.chartKernelPresheafHom_imageSieve_mem B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS φ)
    (Stacks.AlgebraicGeometry.Space.representedEpsilonChartDiagram B S hS φ hZW)
    (Stacks.AlgebraicGeometry.Space.isAffine_representedEpsilonFunctor_obj B S hS U hZ)
    (Stacks.AlgebraicGeometry.Space.isAffine_representedEpsilonFunctor_obj B S hS V hW) U''
    ((Stacks.AlgebraicGeometry.Space.representedNaiveCotangentKernelIso B S hS φ).inv.val.app (op U''.left) y)
  refine GrothendieckTopology.superset_covering _ ?_ hmem
  rintro V' g ⟨x, hx⟩
  obtain ⟨t, ht⟩ :=
    Stacks.AlgebraicGeometry.Space.exists_representedEpsilonKernelModel_app_eq_chartKernelPresheafHom B S hS φ hZW V' x
  refine Stacks.PresheafOfModules.imageSieve_whiskerLeft_over_arrows _ g y t ?_
  rw [ht]
  exact Stacks.UniverseLift.ringTransportEquivalence_eq_map_of_eq _ _ _ _ _
    (Stacks.AlgebraicGeometry.Space.representedNaiveCotangentKernelIso_hom_app_chartKernelPresheafHom_of_eq B S hS φ hZW g y x hx)

end AlgebraicGeometry.Space
