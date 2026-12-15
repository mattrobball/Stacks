module

public import StacksFrontier.AlgebraicGeometry.FormalSpace.SmallerBaseModification

/-!
# Formal modifications are carried to a smaller base

Let `g : V ⟶ S` be a morphism of a big fppf site `B`, and let
`AlgebraicGeometry.FormalSpace.smallerBaseSheafFunctor` attach to an fppf sheaf on the big fppf
site of `V` the fppf sheaf on the big fppf site of `S` with the same sections (the change of base
of Stacks 04SG). `StacksFrontier.AlgebraicGeometry.FormalSpace.SmallerBaseModification` shows that
being a formal modification (Stacks 0GDK) of the attached morphism over `S` implies being one over
`V`. This file proves the converse direction: the attached morphism of a formal modification over
`V` is a formal modification over `S`. Together, being a formal modification does not see the
change of base.

Every test object of a condition over `S` that maps to an attached sheaf is itself attached, up to
isomorphism, to a test object over `V`
(`AlgebraicGeometry.FormalSpace.exists_smallerBaseSheafFunctor_lift`),
and a quotient system over `S` presenting an attached sheaf comes from one over `V`
(`AlgebraicGeometry.FormalSpace.exists_quotientSystem_iso_of_smallerBaseSheafFunctor`). The
conditions over `S` are thereby read off the conditions over `V`.

## Main results

* `AlgebraicGeometry.FormalSpace.isLocallyNoetherian_smallerBaseSheafFunctor`: locally Noetherian
  formal algebraic spaces (Stacks 0AKY).
* `AlgebraicGeometry.FormalSpace.isRigEtale_smallerBaseSheafFunctor`: rig-étale morphisms
  (Stacks 0AQM).
* `AlgebraicGeometry.FormalSpace.isRigSurjective_smallerBaseSheafFunctor`: rig-surjective
  morphisms (Stacks 0AQQ).
* `AlgebraicGeometry.FormalSpace.isFormalModification_smallerBaseSheafFunctor`: formal
  modifications (Stacks 0GDK).

## References

* [Stacks Project, Tag 04SG](https://stacks.math.columbia.edu/tag/04SG)
* [Stacks Project, Tag 0AKY](https://stacks.math.columbia.edu/tag/0AKY)
* [Stacks Project, Tag 0AQM](https://stacks.math.columbia.edu/tag/0AQM)
* [Stacks Project, Tag 0AQQ](https://stacks.math.columbia.edu/tag/0AQQ)
* [Stacks Project, Tag 0GDK](https://stacks.math.columbia.edu/tag/0GDK)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.FormalSpace

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (V S : Scheme.{u}) (hV : B.Contains V) (hS : B.Contains S)
  (g : B.obj hV ⟶ B.obj hS)

attribute [local instance] Stacks.AlgebraicGeometry.bigFppfOver_subcanonical

local notation "Ψ" => Stacks.AlgebraicGeometry.FormalSpace.smallerBaseSheafFunctor B V S hV hS g

/-! ### Locally Noetherian formal algebraic spaces -/

/-- An affine étale atlas over `V` is carried to an affine étale atlas of the attached sheaf, and
a property of its members is carried along when the property over `V` implies the property of
the attached sheaves. -/
theorem _root_.Stacks.AlgebraicGeometry.FormalSpace.hasAffineEtaleAtlasWithProperty_smallerBaseSheafFunctor (G : Stacks.AlgebraicGeometry.FormalSpace.FppfSheaf B V hV)
    (P' : Stacks.AlgebraicGeometry.FormalSpace.FppfSheaf B V hV → Prop) (P : Stacks.AlgebraicGeometry.FormalSpace.FppfSheaf B S hS → Prop)
    (hP : ∀ G' : Stacks.AlgebraicGeometry.FormalSpace.FppfSheaf B V hV, P' G' → P ((Stacks.AlgebraicGeometry.FormalSpace.smallerBaseSheafFunctor B V S hV hS g).obj G'))
    (h : Stacks.AlgebraicGeometry.FormalSpace.HasAffineEtaleAtlasWithProperty B V hV G P') :
    Stacks.AlgebraicGeometry.FormalSpace.HasAffineEtaleAtlasWithProperty B S hS ((Stacks.AlgebraicGeometry.FormalSpace.smallerBaseSheafFunctor B V S hV hS g).obj G) P := by
  let _ : HasColimitsOfSize.{u + 1, u + 1} (Stacks.AlgebraicGeometry.FormalSpace.FppfSheaf B S hS) := Sheaf.instHasColimitsOfSize
  let _ : HasColimitsOfSize.{u + 1, u + 1} (Stacks.AlgebraicGeometry.FormalSpace.FppfSheaf B V hV) := Sheaf.instHasColimitsOfSize
  obtain ⟨I, Xi, f, haff, het, hsurj, hPi⟩ := h
  refine ⟨I, fun i => (Ψ).obj (Xi i), fun i => (Ψ).map (f i), fun i => ?_, fun i => ?_, ?_,
    fun i => hP _ (hPi i)⟩
  · exact (Stacks.AlgebraicGeometry.FormalSpace.isAffineFormalAlgebraicSpace_smallerBaseSheafFunctor_iff B V S hV hS g _).mpr (haff i)
  · exact (Stacks.AlgebraicGeometry.FormalSpace.isRepresentableEtale_smallerBaseSheafFunctor_map_iff B V S hV hS g (f i)).mpr (het i)
  · have : Epi (Limits.Sigma.desc f) := (Sheaf.isLocallySurjective_iff_epi _).mp hsurj
    have h1 : sigmaComparison Ψ Xi ≫ (Ψ).map (Limits.Sigma.desc f) = Limits.Sigma.desc fun i => (Ψ).map (f i) :=
      sigmaComparison_map_desc Ψ Xi G f
    rw [Sheaf.isLocallySurjective_iff_epi, ← h1]
    infer_instance

/-- **Formal algebraic spaces are carried to the smaller base.** The sheaf on the big fppf site of
`S` attached to a formal algebraic space over `V` (Stacks 0AIM) is a formal algebraic space over
`S`. -/
theorem _root_.Stacks.AlgebraicGeometry.FormalSpace.isFormalAlgebraicSpace_smallerBaseSheafFunctor (G : Stacks.AlgebraicGeometry.FormalSpace.FppfSheaf B V hV)
    (h : Stacks.AlgebraicGeometry.FormalSpace.IsFormalAlgebraicSpace B V hV G) :
    Stacks.AlgebraicGeometry.FormalSpace.IsFormalAlgebraicSpace B S hS ((Stacks.AlgebraicGeometry.FormalSpace.smallerBaseSheafFunctor B V S hV hS g).obj G) := by
  obtain ⟨hset, I, Xi, f, haff, het, hsurj⟩ := h
  obtain ⟨I', Xi', f', haff', het', hsurj', -⟩ :=
    Stacks.AlgebraicGeometry.FormalSpace.hasAffineEtaleAtlasWithProperty_smallerBaseSheafFunctor B V S hV hS g G (fun _ => True)
      (fun _ => True) (fun _ _ => trivial) ⟨I, Xi, f, haff, het, hsurj, fun _ => trivial⟩
  exact ⟨(Stacks.AlgebraicGeometry.FormalSpace.satisfiesSetTheoreticCondition_smallerBaseSheafFunctor_iff B V S hV hS g G).mpr hset,
    I', Xi', f', haff', het', hsurj'⟩

/-- **Surjective presentations (Stacks 0AIC (4)) are carried to the smaller base.** -/
theorem _root_.Stacks.AlgebraicGeometry.FormalSpace.hasSomeSurjectivePresentation_smallerBaseSheafFunctor (G : Stacks.AlgebraicGeometry.FormalSpace.FppfSheaf B V hV)
    (h : Stacks.AlgebraicGeometry.FormalSpace.HasSomeSurjectivePresentation B V hV G) :
    Stacks.AlgebraicGeometry.FormalSpace.HasSomeSurjectivePresentation B S hS ((Stacks.AlgebraicGeometry.FormalSpace.smallerBaseSheafFunctor B V S hV hS g).obj G) := by
  obtain ⟨hAff, I, pre, hne, hdir, D, hD, ⟨eX⟩, hsurj⟩ := h
  let := pre
  exact ⟨(Stacks.AlgebraicGeometry.FormalSpace.isAffineFormalAlgebraicSpace_smallerBaseSheafFunctor_iff B V S hV hS g G).mpr hAff, I,
    pre, hne, hdir, D ⋙ Stacks.AlgebraicGeometry.FormalSpace.smallerBaseAffineFunctor B V S hV hS g, fun _ _ f => hD f,
    ⟨Stacks.AlgebraicGeometry.FormalSpace.smallerBaseColimitIso B V S hV hS g D G eX⟩, hsurj⟩

/-- **Presenting rings are carried to the smaller base.** A weakly admissible topological ring
presenting `G` presents the attached sheaf of `G`, by the same quotients. -/
theorem _root_.Stacks.AlgebraicGeometry.FormalSpace.isPresentingRing_smallerBaseSheafFunctor (A : Type u) [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsLinearTopology A A] (G : Stacks.AlgebraicGeometry.FormalSpace.FppfSheaf B V hV)
    (h : Stacks.AlgebraicGeometry.FormalSpace.IsPresentingRing B V hV A G) :
    Stacks.AlgebraicGeometry.FormalSpace.IsPresentingRing B S hS A ((Stacks.AlgebraicGeometry.FormalSpace.smallerBaseSheafFunctor B V S hV hS g).obj G) := by
  obtain ⟨hwa, ⟨P⟩⟩ := h
  exact ⟨hwa, ⟨{ diagram := P.diagram ⋙ Stacks.AlgebraicGeometry.FormalSpace.smallerBaseAffineFunctor B V S hV hS g
                 quotientIso := P.quotientIso
                 quotientIso_natural := P.quotientIso_natural
                 colimitIso := Stacks.AlgebraicGeometry.FormalSpace.smallerBaseColimitIso B V S hV hS g P.diagram G P.colimitIso }⟩⟩

/-- **Noetherian affine formal algebraic spaces (Stacks 0AID (5)) are carried to the smaller
base.** -/
theorem _root_.Stacks.AlgebraicGeometry.FormalSpace.isNoetherian_smallerBaseSheafFunctor (G : Stacks.AlgebraicGeometry.FormalSpace.FppfSheaf B V hV)
    (h : Stacks.AlgebraicGeometry.FormalSpace.IsNoetherian B V hV G) :
    Stacks.AlgebraicGeometry.FormalSpace.IsNoetherian B S hS ((Stacks.AlgebraicGeometry.FormalSpace.smallerBaseSheafFunctor B V S hV hS g).obj G) := by
  obtain ⟨hpres, A, instCR, instTS, instTR, instLT, hpr, hN, hA⟩ := h
  exact ⟨Stacks.AlgebraicGeometry.FormalSpace.hasSomeSurjectivePresentation_smallerBaseSheafFunctor B V S hV hS g G hpres, A,
    instCR, instTS, instTR, instLT, Stacks.AlgebraicGeometry.FormalSpace.isPresentingRing_smallerBaseSheafFunctor B V S hV hS g A G hpr,
    hN, hA⟩

/-- **Locally Noetherian formal algebraic spaces (Stacks 0AKY) are carried to the smaller
base.** -/
theorem _root_.Stacks.AlgebraicGeometry.FormalSpace.isLocallyNoetherian_smallerBaseSheafFunctor (G : Stacks.AlgebraicGeometry.FormalSpace.FppfSheaf B V hV)
    (h : Stacks.AlgebraicGeometry.FormalSpace.IsLocallyNoetherian B V hV G) :
    Stacks.AlgebraicGeometry.FormalSpace.IsLocallyNoetherian B S hS ((Stacks.AlgebraicGeometry.FormalSpace.smallerBaseSheafFunctor B V S hV hS g).obj G) :=
  ⟨Stacks.AlgebraicGeometry.FormalSpace.isFormalAlgebraicSpace_smallerBaseSheafFunctor B V S hV hS g G h.1,
    Stacks.AlgebraicGeometry.FormalSpace.hasAffineEtaleAtlasWithProperty_smallerBaseSheafFunctor B V S hV hS g G _ _
      (Stacks.AlgebraicGeometry.FormalSpace.isNoetherian_smallerBaseSheafFunctor B V S hV hS g) h.2⟩

/-! ### Quotient systems presenting attached sheaves -/

section QuotientSystem

variable {A C : Type u} [CommRing A] [TopologicalSpace A] [CommRing C] [TopologicalSpace C]

/-- The isomorphism of an fppf sheaf over `V` with a formal spectrum over `V`, read from an
isomorphism of attached sheaves with structure morphisms. -/
private theorem _root_.Stacks.AlgebraicGeometry.FormalSpace.smallerBaseSheafFunctor_map_smallerBaseLiftIso_hom {G G' : Stacks.AlgebraicGeometry.FormalSpace.FppfSheaf B V hV}
    (e : (Stacks.AlgebraicGeometry.FormalSpace.smallerBaseSheafFunctor B V S hV hS g).obj G ≅
      (Stacks.AlgebraicGeometry.FormalSpace.smallerBaseSheafFunctor B V S hV hS g).obj G')
    (he : e.hom ≫ Stacks.AlgebraicGeometry.FormalSpace.smallerBaseStr B V S hV hS g G' = Stacks.AlgebraicGeometry.FormalSpace.smallerBaseStr B V S hV hS g G) :
    (Stacks.AlgebraicGeometry.FormalSpace.smallerBaseSheafFunctor B V S hV hS g).map (Stacks.AlgebraicGeometry.FormalSpace.smallerBaseLiftIso B V S hV hS g e he).hom =
      e.hom := by
  change ((Stacks.AlgebraicGeometry.FormalSpace.smallerBaseOverEquivalence B V S hV hS g).functor.map
    ((Stacks.AlgebraicGeometry.FormalSpace.smallerBaseOverEquivalence B V S hV hS g).fullyFaithfulFunctor.preimage
      (Over.isoMk e he).hom)).left = e.hom
  rw [Functor.FullyFaithful.map_preimage]
  rfl

/-- The inverse of an isomorphism with a formal spectrum over `V`, whose attached morphism is read
from an isomorphism of attached sheaves, is read from the inverse isomorphism. -/
private theorem _root_.Stacks.AlgebraicGeometry.FormalSpace.smallerBaseSheafFunctor_map_inv_of_formalSpectrum {G : Stacks.AlgebraicGeometry.FormalSpace.FppfSheaf B V hV}
    {A : Type u} [CommRing A] [TopologicalSpace A] {D : Stacks.AlgebraicGeometry.FormalSpace.QuotientSystem B S hS A}
    {D₀ : Stacks.AlgebraicGeometry.FormalSpace.QuotientSystem B V hV A} (hD₀ : ∀ J, D₀.overS J ≫ g.hom = D.overS J)
    (e : (Stacks.AlgebraicGeometry.FormalSpace.smallerBaseSheafFunctor B V S hV hS g).obj G ≅ Stacks.AlgebraicGeometry.FormalSpace.formalSpectrum D)
    (e₀ : G ≅ Stacks.AlgebraicGeometry.FormalSpace.formalSpectrum D₀)
    (he₀ : (Stacks.AlgebraicGeometry.FormalSpace.smallerBaseSheafFunctor B V S hV hS g).map e₀.hom =
      e.hom ≫ (Stacks.AlgebraicGeometry.FormalSpace.smallerBaseFormalSpectrumIsoOfCompatible B V S hV hS g D₀ D hD₀).inv) :
    (Stacks.AlgebraicGeometry.FormalSpace.smallerBaseSheafFunctor B V S hV hS g).map e₀.inv =
      (Stacks.AlgebraicGeometry.FormalSpace.smallerBaseFormalSpectrumIsoOfCompatible B V S hV hS g D₀ D hD₀).hom ≫ e.inv := by
  rw [← cancel_epi ((Ψ).map e₀.hom), ← (Ψ).map_comp, Iso.hom_inv_id, (Ψ).map_id, he₀]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]

/-- The structure morphism of a formal spectrum over `V` presenting an attached sheaf agrees, via
the comparison of formal spectra, with that of the sheaf. -/
private theorem _root_.Stacks.AlgebraicGeometry.FormalSpace.smallerBaseFormalSpectrumIsoOfCompatible_inv_str_of_iso {G : Stacks.AlgebraicGeometry.FormalSpace.FppfSheaf B V hV}
    {A : Type u} [CommRing A] [TopologicalSpace A] {D : Stacks.AlgebraicGeometry.FormalSpace.QuotientSystem B S hS A}
    {D₀ : Stacks.AlgebraicGeometry.FormalSpace.QuotientSystem B V hV A} (hD₀ : ∀ J, D₀.overS J ≫ g.hom = D.overS J)
    (e : (Stacks.AlgebraicGeometry.FormalSpace.smallerBaseSheafFunctor B V S hV hS g).obj G ≅ Stacks.AlgebraicGeometry.FormalSpace.formalSpectrum D)
    (e₀ : G ≅ Stacks.AlgebraicGeometry.FormalSpace.formalSpectrum D₀)
    (he₀ : (Stacks.AlgebraicGeometry.FormalSpace.smallerBaseSheafFunctor B V S hV hS g).map e₀.hom =
      e.hom ≫ (Stacks.AlgebraicGeometry.FormalSpace.smallerBaseFormalSpectrumIsoOfCompatible B V S hV hS g D₀ D hD₀).inv) :
    (Stacks.AlgebraicGeometry.FormalSpace.smallerBaseFormalSpectrumIsoOfCompatible B V S hV hS g D₀ D hD₀).inv ≫
      Stacks.AlgebraicGeometry.FormalSpace.smallerBaseStr B V S hV hS g (Stacks.AlgebraicGeometry.FormalSpace.formalSpectrum D₀) =
      e.inv ≫ Stacks.AlgebraicGeometry.FormalSpace.smallerBaseStr B V S hV hS g G := by
  rw [← Stacks.AlgebraicGeometry.FormalSpace.smallerBaseSheafFunctor_map_comp_str B V S hV hS g e₀.hom, he₀]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- **A quotient system presenting an attached sheaf comes from the larger base.** If the sheaf
on the big fppf site of `S` attached to `G` is the formal spectrum over `S` of a quotient system
`D`, then the structure morphism of `G` to `V` makes `D` a quotient system over `V` whose formal
spectrum is `G`, compatibly with the comparison of formal spectra. -/
theorem _root_.Stacks.AlgebraicGeometry.FormalSpace.exists_quotientSystem_iso_of_smallerBaseSheafFunctor (G : Stacks.AlgebraicGeometry.FormalSpace.FppfSheaf B V hV)
    (D : Stacks.AlgebraicGeometry.FormalSpace.QuotientSystem B S hS A)
    (e : (Stacks.AlgebraicGeometry.FormalSpace.smallerBaseSheafFunctor B V S hV hS g).obj G ≅ Stacks.AlgebraicGeometry.FormalSpace.formalSpectrum D) :
    ∃ (D₀ : Stacks.AlgebraicGeometry.FormalSpace.QuotientSystem B V hV A) (hD₀ : ∀ J, D₀.overS J ≫ g.hom = D.overS J)
      (e₀ : G ≅ Stacks.AlgebraicGeometry.FormalSpace.formalSpectrum D₀),
      (Stacks.AlgebraicGeometry.FormalSpace.smallerBaseSheafFunctor B V S hV hS g).map e₀.hom =
        e.hom ≫ (Stacks.AlgebraicGeometry.FormalSpace.smallerBaseFormalSpectrumIsoOfCompatible B V S hV hS g D₀ D hD₀).inv := by
  obtain ⟨ψ, hψ, hψx⟩ := Stacks.AlgebraicGeometry.FormalSpace.exists_smallerBaseHom_of_colimit B V S hV hS g
    (D.diagram ⋙ Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B S hS) (e.inv ≫ Stacks.AlgebraicGeometry.FormalSpace.smallerBaseStr B V S hV hS g G)
  let D₀ : Stacks.AlgebraicGeometry.FormalSpace.QuotientSystem B V hV A :=
    { inSite := D.inSite
      overS := fun J => (ψ (OrderDual.toDual J)).left.hom
      compatible := fun J L hJL => congrArg (fun k => k.left.hom)
        (hψ (homOfLE hJL : OrderDual.toDual L ⟶ OrderDual.toDual J)) }
  have hD₀ : ∀ J, D₀.overS J ≫ g.hom = D.overS J := fun J =>
    congrArg (fun k => k.hom) (Over.w (ψ (OrderDual.toDual J)))
  let iD := Stacks.AlgebraicGeometry.FormalSpace.smallerBaseFormalSpectrumIsoOfCompatible B V S hV hS g D₀ D hD₀
  have hK : ∀ K, ψ K = (Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B S hS).map
        (Stacks.AlgebraicGeometry.FormalSpace.smallerBaseStageIso B V S hV hS g D₀ D hD₀ (OrderDual.ofDual K)).inv ≫
      (Over.homMk ((Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B V hV).obj (D₀.diagram.obj K)).hom rfl :
        (Over.map g).obj ((Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B V hV).obj (D₀.diagram.obj K)) ⟶
          Over.mk g) := by
    intro K
    apply Over.OverMorphism.ext
    apply ObjectProperty.hom_ext
    change (ψ K).left.hom = 𝟙 _ ≫ (ψ K).left.hom
    rw [Category.id_comp]
  have hstr : e.inv ≫ Stacks.AlgebraicGeometry.FormalSpace.smallerBaseStr B V S hV hS g G =
      iD.inv ≫ Stacks.AlgebraicGeometry.FormalSpace.smallerBaseStr B V S hV hS g (Stacks.AlgebraicGeometry.FormalSpace.formalSpectrum D₀) :=
    colimit.hom_ext fun K => (hψx K).trans <|
      (congrArg (fun k => (Stacks.CategoryTheory.Sheaf.sheafifiedYoneda (Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS)).map k ≫
        ((Stacks.CategoryTheory.Sheaf.uliftYonedaIsoSheafifiedYoneda (Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS)).app
          (Over.mk g)).inv) (hK K)).trans
      (Stacks.AlgebraicGeometry.FormalSpace.formalSpectrumInclusion_smallerBaseFormalSpectrumIsoOfCompatible_inv_str B V S hV hS g D₀
        D hD₀ K).symm
  have he : (e ≪≫ iD.symm).hom ≫ Stacks.AlgebraicGeometry.FormalSpace.smallerBaseStr B V S hV hS g (Stacks.AlgebraicGeometry.FormalSpace.formalSpectrum D₀) =
      Stacks.AlgebraicGeometry.FormalSpace.smallerBaseStr B V S hV hS g G := by
    rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, ← hstr, Iso.hom_inv_id_assoc]
  exact ⟨D₀, hD₀, Stacks.AlgebraicGeometry.FormalSpace.smallerBaseLiftIso B V S hV hS g (e ≪≫ iD.symm) he,
    Stacks.AlgebraicGeometry.FormalSpace.smallerBaseSheafFunctor_map_smallerBaseLiftIso_hom B V S hV hS g _ he⟩

/-- The comparisons of quotient stages over `V` and over `S` of compatible quotient systems are
compatible with the stage maps of continuous homomorphisms with the same ring map. -/
theorem _root_.Stacks.AlgebraicGeometry.FormalSpace.smallerBaseStageIso_hom_naturality {D : Stacks.AlgebraicGeometry.FormalSpace.QuotientSystem B V hV A}
    {D' : Stacks.AlgebraicGeometry.FormalSpace.QuotientSystem B S hS A} (hD : ∀ J, D.overS J ≫ g.hom = D'.overS J)
    {E : Stacks.AlgebraicGeometry.FormalSpace.QuotientSystem B V hV C} {E' : Stacks.AlgebraicGeometry.FormalSpace.QuotientSystem B S hS C}
    (hE : ∀ J, E.overS J ≫ g.hom = E'.overS J) (fV : Stacks.AlgebraicGeometry.FormalSpace.ContinuousHom D E)
    (f : Stacks.AlgebraicGeometry.FormalSpace.ContinuousHom D' E') (hf : f.toRingHom = fV.toRingHom)
    (J : { I : Ideal A // Stacks.TopologicalRing.IsWeakIdealOfDefinition I })
    (K : { I : Ideal C // Stacks.TopologicalRing.IsWeakIdealOfDefinition I })
    (hJK : J.val ≤ Ideal.comap fV.toRingHom K.val) (hJK' : J.val ≤ Ideal.comap f.toRingHom K.val) :
    (Over.map g).map ((Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B V hV).map (fV.stageMap J K hJK)) ≫
        (Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B S hS).map (Stacks.AlgebraicGeometry.FormalSpace.smallerBaseStageIso B V S hV hS g D D' hD J).hom =
      (Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B S hS).map (Stacks.AlgebraicGeometry.FormalSpace.smallerBaseStageIso B V S hV hS g E E' hE K).hom ≫
        (Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B S hS).map (f.stageMap J K hJK') := by
  have hq : ∀ (φ₁ φ₂ : A →+* C) (_ : φ₁ = φ₂) (h₁ : J.val ≤ Ideal.comap φ₁ K.val)
      (h₂ : J.val ≤ Ideal.comap φ₂ K.val),
      Ideal.quotientMap K.val φ₁ h₁ = Ideal.quotientMap K.val φ₂ h₂ := by
    rintro _ _ rfl _ _
    rfl
  apply Over.OverMorphism.ext
  apply ObjectProperty.hom_ext
  change Spec.map _ ≫ 𝟙 _ = 𝟙 _ ≫ Spec.map _
  rw [Category.comp_id, Category.id_comp, hq _ _ hf.symm]

/-- The comparisons of formal spectra over `V` and over `S` of compatible quotient systems are
compatible with the maps of formal spectra. -/
theorem _root_.Stacks.AlgebraicGeometry.FormalSpace.smallerBaseFormalSpectrumIsoOfCompatible_naturality_of_compatible
    [IsTopologicalRing A] [IsLinearTopology A A]
    (hA : Stacks.TopologicalRing.IsWeaklyAdmissible A) {D : Stacks.AlgebraicGeometry.FormalSpace.QuotientSystem B V hV A}
    {D' : Stacks.AlgebraicGeometry.FormalSpace.QuotientSystem B S hS A} (hD : ∀ J, D.overS J ≫ g.hom = D'.overS J)
    {E : Stacks.AlgebraicGeometry.FormalSpace.QuotientSystem B V hV C} {E' : Stacks.AlgebraicGeometry.FormalSpace.QuotientSystem B S hS C}
    (hE : ∀ J, E.overS J ≫ g.hom = E'.overS J) (fV : Stacks.AlgebraicGeometry.FormalSpace.ContinuousHom D E)
    (f : Stacks.AlgebraicGeometry.FormalSpace.ContinuousHom D' E') (hf : f.toRingHom = fV.toRingHom) :
    (Stacks.AlgebraicGeometry.FormalSpace.smallerBaseSheafFunctor B V S hV hS g).map (Stacks.AlgebraicGeometry.FormalSpace.formalSpectrumMap hA fV) ≫
        (Stacks.AlgebraicGeometry.FormalSpace.smallerBaseFormalSpectrumIsoOfCompatible B V S hV hS g D D' hD).hom =
      (Stacks.AlgebraicGeometry.FormalSpace.smallerBaseFormalSpectrumIsoOfCompatible B V S hV hS g E E' hE).hom ≫
        Stacks.AlgebraicGeometry.FormalSpace.formalSpectrumMap hA f := by
  apply (isColimitOfPreserves (Stacks.AlgebraicGeometry.FormalSpace.smallerBaseSheafFunctor B V S hV hS g)
    (colimit.isColimit (Stacks.AlgebraicGeometry.FormalSpace.formalSpectrumDiagram E))).hom_ext
  intro K
  obtain ⟨I, hI⟩ := hA.1
  let K' := OrderDual.ofDual K
  let J : { I : Ideal A // Stacks.TopologicalRing.IsWeakIdealOfDefinition I } :=
    ⟨I ⊓ Ideal.comap fV.toRingHom K'.val, ⟨by
      change IsOpen ((I : Set A) ∩ fV.toRingHom ⁻¹' (K'.val : Set C))
      exact hI.1.inter (K'.property.1.preimage fV.continuous),
      fun x hx => hI.2 x (Ideal.mem_inf.mp hx).1⟩⟩
  have hJK : J.val ≤ Ideal.comap fV.toRingHom K'.val := inf_le_right
  have hJK' : J.val ≤ Ideal.comap f.toRingHom K'.val := by rwa [hf]
  let m := (Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B V hV).map (fV.stageMap J K' hJK)
  let N := (Stacks.AlgebraicGeometry.FormalSpace.smallerBaseSheafifiedYonedaIso B V S hV hS g).hom
  let sY := Stacks.CategoryTheory.Sheaf.sheafifiedYoneda (Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS)
  have h1 := (((Ψ).map_comp _ _).symm.trans
    (congrArg (Ψ).map (Stacks.AlgebraicGeometry.FormalSpace.formalSpectrumMap_spec hA fV J K' hJK))).trans ((Ψ).map_comp _ _)
  have hN := N.naturality m
  have h2 := Stacks.AlgebraicGeometry.FormalSpace.formalSpectrumMap_spec hA f J K' hJK'
  have hD' := Stacks.AlgebraicGeometry.FormalSpace.smallerBaseFormalSpectrumIsoOfCompatible_ι B V S hV hS g D D' hD (OrderDual.toDual J)
  have hE' := Stacks.AlgebraicGeometry.FormalSpace.smallerBaseFormalSpectrumIsoOfCompatible_ι B V S hV hS g E E' hE K
  have h3 : sY.map ((Over.map g).map m) ≫ sY.map ((Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B S hS).map
      (Stacks.AlgebraicGeometry.FormalSpace.smallerBaseStageIso B V S hV hS g D D' hD J).hom) =
      sY.map ((Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B S hS).map
        (Stacks.AlgebraicGeometry.FormalSpace.smallerBaseStageIso B V S hV hS g E E' hE K').hom) ≫
        sY.map ((Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B S hS).map (f.stageMap J K' hJK')) :=
    (sY.map_comp _ _).symm.trans ((congrArg sY.map
      (Stacks.AlgebraicGeometry.FormalSpace.smallerBaseStageIso_hom_naturality B V S hV hS g hD hE fV f hf J K' hJK hJK')).trans
        (sY.map_comp _ _))
  exact (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ (Stacks.AlgebraicGeometry.FormalSpace.smallerBaseFormalSpectrumIsoOfCompatible B V S hV hS g D D' hD).hom)
      h1).trans <|
    (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) hD').trans <|
    (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) hN).trans <|
    (Category.assoc _ _ _).trans <|
    (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h3).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h2.symm))))).trans <|
    (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans <|
    (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) hE'.symm).trans
      (Category.assoc _ _ _)

/-- A continuous homomorphism of quotient systems over `S` whose formal spectrum map respects the
structure morphisms of the formal spectra of compatible quotient systems over `V` respects the
quotient systems over `V`. -/
theorem _root_.Stacks.AlgebraicGeometry.FormalSpace.quotientMap_comp_overS_of_formalSpectrumMap [IsTopologicalRing A] [IsLinearTopology A A]
    (hA : Stacks.TopologicalRing.IsWeaklyAdmissible A) {D : Stacks.AlgebraicGeometry.FormalSpace.QuotientSystem B S hS A}
    {E : Stacks.AlgebraicGeometry.FormalSpace.QuotientSystem B S hS C} {D₀ : Stacks.AlgebraicGeometry.FormalSpace.QuotientSystem B V hV A} {E₀ : Stacks.AlgebraicGeometry.FormalSpace.QuotientSystem B V hV C}
    (hD₀ : ∀ J, D₀.overS J ≫ g.hom = D.overS J) (hE₀ : ∀ J, E₀.overS J ≫ g.hom = E.overS J)
    (k : Stacks.AlgebraicGeometry.FormalSpace.ContinuousHom D E)
    (hk : Stacks.AlgebraicGeometry.FormalSpace.formalSpectrumMap hA k ≫
        (Stacks.AlgebraicGeometry.FormalSpace.smallerBaseFormalSpectrumIsoOfCompatible B V S hV hS g D₀ D hD₀).inv ≫
          Stacks.AlgebraicGeometry.FormalSpace.smallerBaseStr B V S hV hS g (Stacks.AlgebraicGeometry.FormalSpace.formalSpectrum D₀) =
      (Stacks.AlgebraicGeometry.FormalSpace.smallerBaseFormalSpectrumIsoOfCompatible B V S hV hS g E₀ E hE₀).inv ≫
        Stacks.AlgebraicGeometry.FormalSpace.smallerBaseStr B V S hV hS g (Stacks.AlgebraicGeometry.FormalSpace.formalSpectrum E₀))
    (J : { I : Ideal A // Stacks.TopologicalRing.IsWeakIdealOfDefinition I })
    (K : { I : Ideal C // Stacks.TopologicalRing.IsWeakIdealOfDefinition I })
    (hJK : J.val ≤ Ideal.comap k.toRingHom K.val) :
    Spec.map (CommRingCat.ofHom (Ideal.quotientMap K.val k.toRingHom hJK)) ≫ D₀.overS J =
      E₀.overS K := by
  have e2 : (Stacks.CategoryTheory.Sheaf.sheafifiedYoneda (Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS)).map
        ((Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B S hS).map (k.stageMap J K hJK)) ≫
      Stacks.AlgebraicGeometry.FormalSpace.formalSpectrumInclusion D (OrderDual.toDual J) ≫
        (Stacks.AlgebraicGeometry.FormalSpace.smallerBaseFormalSpectrumIsoOfCompatible B V S hV hS g D₀ D hD₀).inv ≫
        Stacks.AlgebraicGeometry.FormalSpace.smallerBaseStr B V S hV hS g (Stacks.AlgebraicGeometry.FormalSpace.formalSpectrum D₀) =
      Stacks.AlgebraicGeometry.FormalSpace.formalSpectrumInclusion E (OrderDual.toDual K) ≫
        (Stacks.AlgebraicGeometry.FormalSpace.smallerBaseFormalSpectrumIsoOfCompatible B V S hV hS g E₀ E hE₀).inv ≫
        Stacks.AlgebraicGeometry.FormalSpace.smallerBaseStr B V S hV hS g (Stacks.AlgebraicGeometry.FormalSpace.formalSpectrum E₀) :=
    (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ _) (Stacks.AlgebraicGeometry.FormalSpace.formalSpectrumMap_spec hA k J K hJK).symm).trans <|
      (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hk)
  have e3 : (Stacks.CategoryTheory.Sheaf.sheafifiedYoneda (Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS)).map
        ((Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B S hS).map (k.stageMap J K hJK) ≫
        ((Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B S hS).map
          (Stacks.AlgebraicGeometry.FormalSpace.smallerBaseStageIso B V S hV hS g D₀ D hD₀ J).inv ≫
        (Over.homMk ((Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B V hV).obj (D₀.diagram.obj
          (OrderDual.toDual J))).hom rfl :
          (Over.map g).obj ((Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B V hV).obj
            (D₀.diagram.obj (OrderDual.toDual J))) ⟶ Over.mk g))) ≫
        ((Stacks.CategoryTheory.Sheaf.uliftYonedaIsoSheafifiedYoneda (Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS)).app
          (Over.mk g)).inv =
      (Stacks.CategoryTheory.Sheaf.sheafifiedYoneda (Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS)).map
        ((Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B S hS).map
          (Stacks.AlgebraicGeometry.FormalSpace.smallerBaseStageIso B V S hV hS g E₀ E hE₀ K).inv ≫
        (Over.homMk ((Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B V hV).obj (E₀.diagram.obj
          (OrderDual.toDual K))).hom rfl :
          (Over.map g).obj ((Stacks.AlgebraicGeometry.BigAffineFppf.inclusion B V hV).obj
            (E₀.diagram.obj (OrderDual.toDual K))) ⟶ Over.mk g)) ≫
        ((Stacks.CategoryTheory.Sheaf.uliftYonedaIsoSheafifiedYoneda (Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS)).app
          (Over.mk g)).inv :=
    (congrArg (· ≫ ((Stacks.CategoryTheory.Sheaf.uliftYonedaIsoSheafifiedYoneda
        (Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS)).app (Over.mk g)).inv)
      ((Stacks.CategoryTheory.Sheaf.sheafifiedYoneda (Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS)).map_comp _ _)).trans <|
      (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·)
        (Stacks.AlgebraicGeometry.FormalSpace.formalSpectrumInclusion_smallerBaseFormalSpectrumIsoOfCompatible_inv_str B V S hV hS g
          D₀ D hD₀ (OrderDual.toDual J)).symm).trans (e2.trans
        (Stacks.AlgebraicGeometry.FormalSpace.formalSpectrumInclusion_smallerBaseFormalSpectrumIsoOfCompatible_inv_str B V S hV hS g
          E₀ E hE₀ (OrderDual.toDual K)))
  have e4 := (Stacks.CategoryTheory.Sheaf.sheafifiedYoneda (Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS)).map_injective
    ((cancel_mono ((Stacks.CategoryTheory.Sheaf.uliftYonedaIsoSheafifiedYoneda
      (Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS)).app (Over.mk g)).inv).mp e3)
  have e5 : Spec.map (CommRingCat.ofHom (Ideal.quotientMap K.val k.toRingHom hJK)) ≫
      (𝟙 _ ≫ D₀.overS J) = 𝟙 _ ≫ E₀.overS K := congrArg (fun k => k.left.hom) e4
  simpa using e5

/-- **A formal spectrum map of attached sheaves comes from the larger base.** A morphism over `V`
whose attached morphism is the formal spectrum map of a continuous homomorphism of quotient
systems over `S` is the formal spectrum map of a continuous homomorphism, with the same ring map,
of quotient systems over `V`. -/
theorem _root_.Stacks.AlgebraicGeometry.FormalSpace.exists_formalSpectrumMap_of_smallerBaseSheafFunctor [IsTopologicalRing A]
    [IsLinearTopology A A] (hA : Stacks.TopologicalRing.IsWeaklyAdmissible A) {U₀ U₀' : Stacks.AlgebraicGeometry.FormalSpace.FppfSheaf B V hV}
    (t₀ : U₀ ⟶ U₀') {D : Stacks.AlgebraicGeometry.FormalSpace.QuotientSystem B S hS A} {E : Stacks.AlgebraicGeometry.FormalSpace.QuotientSystem B S hS C}
    (eU : (Stacks.AlgebraicGeometry.FormalSpace.smallerBaseSheafFunctor B V S hV hS g).obj U₀ ≅ Stacks.AlgebraicGeometry.FormalSpace.formalSpectrum E)
    (eU' : (Stacks.AlgebraicGeometry.FormalSpace.smallerBaseSheafFunctor B V S hV hS g).obj U₀' ≅ Stacks.AlgebraicGeometry.FormalSpace.formalSpectrum D)
    (k : Stacks.AlgebraicGeometry.FormalSpace.ContinuousHom D E)
    (hk : (Stacks.AlgebraicGeometry.FormalSpace.smallerBaseSheafFunctor B V S hV hS g).map t₀ =
      eU.hom ≫ Stacks.AlgebraicGeometry.FormalSpace.formalSpectrumMap hA k ≫ eU'.inv) :
    ∃ (D₀ : Stacks.AlgebraicGeometry.FormalSpace.QuotientSystem B V hV A) (E₀ : Stacks.AlgebraicGeometry.FormalSpace.QuotientSystem B V hV C)
      (eU₀ : U₀ ≅ Stacks.AlgebraicGeometry.FormalSpace.formalSpectrum E₀) (eU₀' : U₀' ≅ Stacks.AlgebraicGeometry.FormalSpace.formalSpectrum D₀) (k₀ : Stacks.AlgebraicGeometry.FormalSpace.ContinuousHom D₀ E₀),
      k₀.toRingHom = k.toRingHom ∧ t₀ = eU₀.hom ≫ Stacks.AlgebraicGeometry.FormalSpace.formalSpectrumMap hA k₀ ≫ eU₀'.inv := by
  obtain ⟨E₀, hE₀, eU₀, heU₀⟩ :=
    Stacks.AlgebraicGeometry.FormalSpace.exists_quotientSystem_iso_of_smallerBaseSheafFunctor B V S hV hS g U₀ E eU
  obtain ⟨D₀, hD₀, eU₀', heU₀'⟩ :=
    Stacks.AlgebraicGeometry.FormalSpace.exists_quotientSystem_iso_of_smallerBaseSheafFunctor B V S hV hS g U₀' D eU'
  have hD := Stacks.AlgebraicGeometry.FormalSpace.smallerBaseFormalSpectrumIsoOfCompatible_inv_str_of_iso B V S hV hS g hD₀ eU' eU₀'
    heU₀'
  have hE := Stacks.AlgebraicGeometry.FormalSpace.smallerBaseFormalSpectrumIsoOfCompatible_inv_str_of_iso B V S hV hS g hE₀ eU eU₀ heU₀
  have ht : Stacks.AlgebraicGeometry.FormalSpace.formalSpectrumMap hA k ≫ eU'.inv ≫ Stacks.AlgebraicGeometry.FormalSpace.smallerBaseStr B V S hV hS g U₀' =
      eU.inv ≫ Stacks.AlgebraicGeometry.FormalSpace.smallerBaseStr B V S hV hS g U₀ := by
    rw [← Stacks.AlgebraicGeometry.FormalSpace.smallerBaseSheafFunctor_map_comp_str B V S hV hS g t₀, hk]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  let k₀ : Stacks.AlgebraicGeometry.FormalSpace.ContinuousHom D₀ E₀ :=
    { toRingHom := k.toRingHom
      continuous := k.continuous
      overS := Stacks.AlgebraicGeometry.FormalSpace.quotientMap_comp_overS_of_formalSpectrumMap B V S hV hS g hA hD₀ hE₀ k
        (by rw [hD, hE, ht]) }
  have hinv := Stacks.AlgebraicGeometry.FormalSpace.smallerBaseSheafFunctor_map_inv_of_formalSpectrum B V S hV hS g hD₀ eU' eU₀' heU₀'
  refine ⟨D₀, E₀, eU₀, eU₀', k₀, rfl, (Ψ).map_injective ?_⟩
  rw [(Ψ).map_comp, (Ψ).map_comp, heU₀, hinv, hk, ← (Iso.inv_comp_eq _).mpr
    (Stacks.AlgebraicGeometry.FormalSpace.smallerBaseFormalSpectrumIsoOfCompatible_naturality_of_compatible B V S hV hS g hA hD₀ hE₀ k₀
      k rfl)]
  simp only [Category.assoc]

end QuotientSystem

/-! ### Rig-étale and rig-surjective morphisms -/

/-- **Rig-étaleness (Stacks 0AQM) is carried to the smaller base.** A morphism of affine étale
charts of the attached morphism, presented by formal spectra over `S`, is attached to a morphism
of affine étale charts over `V`: the charts are attached sheaves
(`AlgebraicGeometry.FormalSpace.exists_smallerBaseSheafFunctor_lift`), their presenting quotient
systems come from quotient systems over `V`
(`AlgebraicGeometry.FormalSpace.exists_quotientSystem_iso_of_smallerBaseSheafFunctor`), and the
continuous homomorphism of the presentations is one over `V`, with the same ring map. -/
theorem _root_.Stacks.AlgebraicGeometry.FormalSpace.isRigEtale_smallerBaseSheafFunctor {G G' : Stacks.AlgebraicGeometry.FormalSpace.FppfSheaf B V hV} (f : G ⟶ G')
    (h : Stacks.AlgebraicGeometry.FormalSpace.IsRigEtale B V hV f) :
    Stacks.AlgebraicGeometry.FormalSpace.IsRigEtale B S hS ((Stacks.AlgebraicGeometry.FormalSpace.smallerBaseSheafFunctor B V S hV hS g).map f) := by
  intro U U' hU hU' a b t ha hb hae hbe hcomm A C _ _ _ _ _ _ _ _ _ _ hAadic hCadic hA D E eU eU'
    k hk
  obtain ⟨U₀, a₀, εU, ha₀⟩ := Stacks.AlgebraicGeometry.FormalSpace.exists_smallerBaseSheafFunctor_lift B V S hV hS g G a
  obtain ⟨U₀', b₀, εU', hb₀⟩ := Stacks.AlgebraicGeometry.FormalSpace.exists_smallerBaseSheafFunctor_lift B V S hV hS g G' b
  have hstr : (εU.hom ≫ t ≫ εU'.inv) ≫ Stacks.AlgebraicGeometry.FormalSpace.smallerBaseStr B V S hV hS g U₀' =
      Stacks.AlgebraicGeometry.FormalSpace.smallerBaseStr B V S hV hS g U₀ := by
    rw [← Stacks.AlgebraicGeometry.FormalSpace.smallerBaseSheafFunctor_map_comp_str B V S hV hS g b₀,
      ← Stacks.AlgebraicGeometry.FormalSpace.smallerBaseSheafFunctor_map_comp_str B V S hV hS g a₀, hb₀, ha₀,
      ← Stacks.AlgebraicGeometry.FormalSpace.smallerBaseSheafFunctor_map_comp_str B V S hV hS g f]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc a, hcomm, Category.assoc]
  let t₀ : U₀ ⟶ U₀' := Stacks.AlgebraicGeometry.FormalSpace.smallerBaseLift B V S hV hS g (εU.hom ≫ t ≫ εU'.inv) hstr
  have ht₀ : (Ψ).map t₀ = εU.hom ≫ t ≫ εU'.inv :=
    Stacks.AlgebraicGeometry.FormalSpace.smallerBaseSheafFunctor_map_smallerBaseLift B V S hV hS g _ hstr
  have hU₀ : Stacks.AlgebraicGeometry.FormalSpace.IsAffineFormalAlgebraicSpace B V hV U₀ :=
    (Stacks.AlgebraicGeometry.FormalSpace.isAffineFormalAlgebraicSpace_smallerBaseSheafFunctor_iff B V S hV hS g U₀).mp
      (Stacks.AlgebraicGeometry.FormalSpace.isAffineFormalAlgebraicSpace_of_iso B S hS εU.symm hU)
  have hU₀' : Stacks.AlgebraicGeometry.FormalSpace.IsAffineFormalAlgebraicSpace B V hV U₀' :=
    (Stacks.AlgebraicGeometry.FormalSpace.isAffineFormalAlgebraicSpace_smallerBaseSheafFunctor_iff B V S hV hS g U₀').mp
      (Stacks.AlgebraicGeometry.FormalSpace.isAffineFormalAlgebraicSpace_of_iso B S hS εU'.symm hU')
  have ha₀' : Stacks.AlgebraicGeometry.FormalSpace.IsRepresentableEtale B V hV a₀ := by
    refine (Stacks.AlgebraicGeometry.FormalSpace.isRepresentableEtale_smallerBaseSheafFunctor_map_iff B V S hV hS g a₀).mp ?_
    rw [ha₀]
    exact Stacks.AlgebraicGeometry.FormalSpace.IsRepresentableEtale.comp B S hS (Stacks.AlgebraicGeometry.FormalSpace.isRepresentableEtale_of_isIso B S hS εU.hom) ⟨ha, hae⟩
  have hb₀' : Stacks.AlgebraicGeometry.FormalSpace.IsRepresentableEtale B V hV b₀ := by
    refine (Stacks.AlgebraicGeometry.FormalSpace.isRepresentableEtale_smallerBaseSheafFunctor_map_iff B V S hV hS g b₀).mp ?_
    rw [hb₀]
    exact Stacks.AlgebraicGeometry.FormalSpace.IsRepresentableEtale.comp B S hS (Stacks.AlgebraicGeometry.FormalSpace.isRepresentableEtale_of_isIso B S hS εU'.hom) ⟨hb, hbe⟩
  have hcomm₀ : a₀ ≫ f = t₀ ≫ b₀ := by
    apply (Ψ).map_injective
    rw [(Ψ).map_comp, (Ψ).map_comp, ha₀, ht₀, hb₀]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact congrArg (εU.hom ≫ ·) hcomm
  obtain ⟨D₀, E₀, eU₀, eU₀', k₀, hk₀, ht₀'⟩ :=
    Stacks.AlgebraicGeometry.FormalSpace.exists_formalSpectrumMap_of_smallerBaseSheafFunctor B V S hV hS g hA t₀ (εU ≪≫ eU)
      (εU' ≪≫ eU') k (by rw [ht₀, hk]; simp only [Iso.trans_hom, Iso.trans_inv, Category.assoc])
  rw [← hk₀]
  exact h U₀ U₀' hU₀ hU₀' a₀ b₀ t₀ ha₀'.1 hb₀'.1 ha₀'.2 hb₀'.2 hcomm₀ A C hAadic hCadic hA D₀
    E₀ eU₀ eU₀' k₀ ht₀'

/-- **Rig-surjectivity (Stacks 0AQQ) is carried to the smaller base.** An adic point
`Spf R ⟶ Y` over `S` of the attached target is attached to an adic point over `V`, presented by a
quotient system over `V`; a lift of that point over `V` along an extension `R ⊂ R'` gives a lift
over `S`, along the composite quotient system of `R'`. -/
theorem _root_.Stacks.AlgebraicGeometry.FormalSpace.isRigSurjective_smallerBaseSheafFunctor {G G' : Stacks.AlgebraicGeometry.FormalSpace.FppfSheaf B V hV} (f : G ⟶ G')
    (h : Stacks.AlgebraicGeometry.FormalSpace.IsRigSurjective B V hV f) :
    Stacks.AlgebraicGeometry.FormalSpace.IsRigSurjective B S hS ((Stacks.AlgebraicGeometry.FormalSpace.smallerBaseSheafFunctor B V S hV hS g).map f) := by
  intro R _ _ _ _ _ _ hadic hcomp hR D p hp
  obtain ⟨G₀, p₀, ε, hp₀⟩ := Stacks.AlgebraicGeometry.FormalSpace.exists_smallerBaseSheafFunctor_lift B V S hV hS g G' p
  obtain ⟨D₀, hD₀, e₀, he₀⟩ :=
    Stacks.AlgebraicGeometry.FormalSpace.exists_quotientSystem_iso_of_smallerBaseSheafFunctor B V S hV hS g G₀ D ε
  have hinv := Stacks.AlgebraicGeometry.FormalSpace.smallerBaseSheafFunctor_map_inv_of_formalSpectrum B V S hV hS g hD₀ ε e₀ he₀
  let p₁ : Stacks.AlgebraicGeometry.FormalSpace.formalSpectrum D₀ ⟶ G' := e₀.inv ≫ p₀
  have hp₁ : (Ψ).map p₁ =
      (Stacks.AlgebraicGeometry.FormalSpace.smallerBaseFormalSpectrumIsoOfCompatible B V S hV hS g D₀ D hD₀).hom ≫ p := by
    rw [(Ψ).map_comp, hinv, hp₀]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hrep : Stacks.AlgebraicGeometry.Space.IsRepresentableByAlgebraicSpacesULift.{u + 1} B V hV p₁.hom := by
    refine (Stacks.AlgebraicGeometry.FormalSpace.isRepresentableByAlgebraicSpacesULift_smallerBaseULiftMap_iff B V S hV hS g
      p₁.hom).mp ?_
    rw [← Stacks.AlgebraicGeometry.FormalSpace.smallerBaseSheafFunctor_map_hom, hp₁]
    exact Stacks.AlgebraicGeometry.Space.isRepresentableByAlgebraicSpacesULift_comp B S hS _ _
      (Stacks.AlgebraicGeometry.FormalSpace.isRepresentableEtale_of_isIso B S hS
        (Stacks.AlgebraicGeometry.FormalSpace.smallerBaseFormalSpectrumIsoOfCompatible B V S hV hS g D₀ D hD₀).hom).1 hp
  obtain ⟨R', i1, i2, i3, i4, i5, i6, i7, i8, hadic', hcomp', D'₀, e, x, he, hx⟩ :=
    h R hadic hcomp hR D₀ p₁ hrep
  let eS : Stacks.AlgebraicGeometry.FormalSpace.ContinuousHom D (Stacks.AlgebraicGeometry.FormalSpace.smallerBaseQuotientSystem B V S hV hS g D'₀) :=
    { toRingHom := e.toRingHom
      continuous := e.continuous
      overS := fun J K hJK => by
        change _ ≫ D.overS J = D'₀.overS K ≫ g.hom
        rw [← e.overS J K hJK, Category.assoc, hD₀] }
  have hnat := Stacks.AlgebraicGeometry.FormalSpace.smallerBaseFormalSpectrumIsoOfCompatible_naturality_of_compatible B V S hV hS g hR
    hD₀ (fun _ => rfl) e eS rfl
  refine ⟨R', i1, i2, i3, i4, i5, i6, i7, i8, hadic', hcomp',
    Stacks.AlgebraicGeometry.FormalSpace.smallerBaseQuotientSystem B V S hV hS g D'₀, eS,
    (Stacks.AlgebraicGeometry.FormalSpace.smallerBaseFormalSpectrumIsoOfCompatible B V S hV hS g D'₀
      (Stacks.AlgebraicGeometry.FormalSpace.smallerBaseQuotientSystem B V S hV hS g D'₀) (fun _ => rfl)).inv ≫ (Ψ).map x, he, ?_⟩
  rw [Category.assoc, ← (Ψ).map_comp, hx, (Ψ).map_comp, hp₁]
  exact (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p) hnat).trans
    (Category.assoc _ _ _)))).trans (Iso.inv_hom_id_assoc _ _)

/-! ### Formal modifications -/

/-- **Formal modifications (Stacks 0GDK) are carried to the smaller base.** The attached
morphism over `S` of a formal modification over `V` is a formal modification over `S`. -/
theorem _root_.Stacks.AlgebraicGeometry.FormalSpace.isFormalModification_smallerBaseSheafFunctor {G G' : Stacks.AlgebraicGeometry.FormalSpace.FppfSheaf B V hV} (f : G ⟶ G')
    (h : Stacks.AlgebraicGeometry.FormalSpace.IsFormalModification B V hV f) :
    Stacks.AlgebraicGeometry.FormalSpace.IsFormalModification B S hS ((Stacks.AlgebraicGeometry.FormalSpace.smallerBaseSheafFunctor B V S hV hS g).map f) where
  isLocallyNoetherian_source :=
    Stacks.AlgebraicGeometry.FormalSpace.isLocallyNoetherian_smallerBaseSheafFunctor B V S hV hS g G h.isLocallyNoetherian_source
  isLocallyNoetherian_target :=
    Stacks.AlgebraicGeometry.FormalSpace.isLocallyNoetherian_smallerBaseSheafFunctor B V S hV hS g G' h.isLocallyNoetherian_target
  isProper := (Stacks.AlgebraicGeometry.FormalSpace.isProper_smallerBaseSheafFunctor_map_iff B V S hV hS g f).mpr h.isProper
  isRigEtale := Stacks.AlgebraicGeometry.FormalSpace.isRigEtale_smallerBaseSheafFunctor B V S hV hS g f h.isRigEtale
  isRigSurjective := Stacks.AlgebraicGeometry.FormalSpace.isRigSurjective_smallerBaseSheafFunctor B V S hV hS g f h.isRigSurjective
  isRigSurjective_diagonal := by
    have hd := Stacks.AlgebraicGeometry.FormalSpace.smallerBaseSheafFunctor_map_diagonal B V S hV hS g f ((Ψ).map f) (Iso.refl _)
      (Iso.refl _) (by simp)
    have hd' : pullback.diagonal ((Ψ).map f) = (Ψ).map (pullback.diagonal f) ≫
        (PreservesPullback.iso (Ψ) f f ≪≫ asIso (pullback.map ((Ψ).map f) ((Ψ).map f)
          ((Ψ).map f) ((Ψ).map f) (Iso.refl ((Ψ).obj G)).hom (Iso.refl ((Ψ).obj G)).hom
          (Iso.refl ((Ψ).obj G')).hom (by simp) (by simp))).hom :=
      (hd.trans (Category.id_comp _)).symm
    rw [hd']
    exact Stacks.AlgebraicGeometry.FormalSpace.IsRigSurjective.comp_isIso _ _
      (Stacks.AlgebraicGeometry.FormalSpace.isRigSurjective_smallerBaseSheafFunctor B V S hV hS g (pullback.diagonal f)
        h.isRigSurjective_diagonal)

end AlgebraicGeometry.FormalSpace

end
