module

public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleRelocalizeModules
public import StacksFrontier.AlgebraicGeometry.Spaces.ModulePushforwardChartComparison
public import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartSmallerBase
public import StacksFrontier.AlgebraicGeometry.Spaces.Extension
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallerBase
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleModulePullback

/-!
# Inverse images of modules across the relocalization of algebraic spaces

Let `h : W ⟶ S` be a morphism of a big fppf site and `φ : Y ⟶ Z` a representable morphism of
algebraic spaces over `W`.  Viewing everything over `S` gives the morphism `Λ φ : Λ Y ⟶ Λ Z` of
lower-shriek extensions.  Base change of étale charts along `φ` and along `Λ φ` correspond under
the equivalences of small étale sites `AlgebraicGeometry.Space.SmallEtale.relocalizeEquivalence`,
because `Λ` preserves fibre products; hence the direct and the inverse images of modules along
`φ` and along `Λ φ` correspond under the equivalences `Mod(𝒪_Y) ≌ Mod(𝒪_{Λ Y})` and
`Mod(𝒪_Z) ≌ Mod(𝒪_{Λ Z})` of `AlgebraicGeometry.Space.relocalizeModulesEquivalenceSE`.

## Main definitions

* `AlgebraicGeometry.Space.relocalizeSpaceSE`, `AlgebraicGeometry.Space.relocalizeHomSE`: the
  lower-shriek extension on algebraic spaces and their morphisms.
* `AlgebraicGeometry.Space.relocalizeBaseChangeIsoSE`: base change of charts commutes with the
  equivalences of small étale sites.

## Main results

* `AlgebraicGeometry.Space.relocalizePushforwardIsoSE`: direct images along `φ` and `Λ φ`
  correspond.
* `AlgebraicGeometry.Space.relocalizeModulePullbackIsoSE`: **inverse images along `φ` and `Λ φ`
  correspond**, `φ^* ⋙ E_Y ≅ E_Z ⋙ (Λ φ)^*`.

## References

* [Stacks Project, Tag 03I5](https://stacks.math.columbia.edu/tag/03I5)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

attribute [local instance] Stacks.AlgebraicGeometry.Space.isContinuous_smallBaseChange

namespace Stacks.SheafOfModules

section Square

variable {C C' D D' : Type*} [Category* C] [Category* C'] [Category* D] [Category* D']
  {J : GrothendieckTopology C} {J' : GrothendieckTopology C'} {K : GrothendieckTopology D}
  {K' : GrothendieckTopology D'} {F : C ⥤ C'} {G : D ⥤ D'} {E : C ⥤ D} {E' : C' ⥤ D'}
  [F.IsContinuous J J'] [G.IsContinuous K K'] [E.IsContinuous J K] [E'.IsContinuous J' K']
  [(E ⋙ G).IsContinuous J K'] [(F ⋙ E').IsContinuous J K']
  {R : Sheaf J RingCat.{u}} {R' : Sheaf J' RingCat.{u}} {T : Sheaf K RingCat.{u}}
  {T' : Sheaf K' RingCat.{u}}

/-- **The direct images round a square of continuous functors.**  For a square of continuous
functors `E ⋙ G ≅ F ⋙ E'` and morphisms of sheaves of rings along its four sides compatible
with it, the two composite direct images of sheaves of modules are isomorphic: both send a
sheaf of modules `M` to the sheaf `V ↦ M(E(G V)) ≅ M(E'(F V))`, the isomorphism being
restriction along the square. -/
noncomputable def pushforwardSquareIsoOfIso
    (f : R ⟶ (F.sheafPushforwardContinuous RingCat.{u} J J').obj R')
    (g : T ⟶ (G.sheafPushforwardContinuous RingCat.{u} K K').obj T')
    (ι : R ⟶ (E.sheafPushforwardContinuous RingCat.{u} J K).obj T)
    (ι' : R' ⟶ (E'.sheafPushforwardContinuous RingCat.{u} J' K').obj T')
    (e : E ⋙ G ≅ F ⋙ E')
    (he : (ι ≫ (E.sheafPushforwardContinuous RingCat.{u} J K).map g) ≫
        (Functor.sheafPushforwardContinuousNatTrans e.symm.hom RingCat.{u} J K').app T' =
      f ≫ (F.sheafPushforwardContinuous RingCat.{u} J J').map ι') :
    SheafOfModules.pushforward.{u} g ⋙ SheafOfModules.pushforward.{u} ι ≅
      SheafOfModules.pushforward.{u} ι' ⋙ SheafOfModules.pushforward.{u} f :=
  SheafOfModules.pushforwardComp ι g ≪≫ SheafOfModules.pushforwardCongr₂ _ e.symm he ≪≫
    (SheafOfModules.pushforwardComp f ι').symm

end Square

end Stacks.SheafOfModules

namespace AlgebraicGeometry.Space

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (W S : Scheme.{u}) (hW : B.Contains W) (hS : B.Contains S)
  (h : B.obj hW ⟶ B.obj hS)

/-- The lower-shriek extension of an algebraic space over `W` to `S`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.relocalizeSpaceSE (Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B W hW) : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS :=
  ⟨(Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor h).obj Y.obj,
    Stacks.AlgebraicGeometry.isAlgebraicSpace_viewOver B W S hW hS h Y.obj Y.property⟩

/-- The lower-shriek extension of a morphism of algebraic spaces over `W` to `S`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.relocalizeHomSE {Y Z : Stacks.AlgebraicGeometry.AlgebraicSpaces B W hW} (φ : Y ⟶ Z) :
    Stacks.AlgebraicGeometry.Space.relocalizeSpaceSE B W S hW hS h Y ⟶ Stacks.AlgebraicGeometry.Space.relocalizeSpaceSE B W S hW hS h Z :=
  ObjectProperty.homMk ((Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor h).map φ.hom)

/-- The lower-shriek extension of a representable morphism is representable. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.relativelyRepresentable_relocalizeHomSE {Y Z : Stacks.AlgebraicGeometry.AlgebraicSpaces B W hW} (φ : Y ⟶ Z)
    (hφ : yoneda.relativelyRepresentable φ.hom) :
    yoneda.relativelyRepresentable (Stacks.AlgebraicGeometry.Space.relocalizeHomSE B W S hW hS h φ).hom :=
  (Stacks.CategoryTheory.OverShriek.presheaf_map_relocalize h (P₁ := ⊤) (P₂ := ⊤) (fun _ _ => trivial)
    ⟨hφ, fun _ _ _ _ _ _ => trivial⟩).rep

/-- The two identifications of the extension of a representable presheaf with a representable
presheaf agree. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.relocalizedYonedaIso_eq (U : Stacks.AlgebraicGeometry.BigFppfOver B W hW) :
    Stacks.AlgebraicGeometry.relocalizedYonedaIso B (B.obj hW) (B.obj hS) h U =
      (Stacks.CategoryTheory.OverShriek.relocalizeYonedaIso h).app U := by
  ext V p
  exact Over.OverMorphism.ext rfl

/-- The chart of `Λ X` attached to a chart of `X` is `Λ` of the chart read through
`h_{j U} ≅ Λ h_U`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.relocalizeChart_eq (X : (Stacks.AlgebraicGeometry.BigFppfOver B W hW)ᵒᵖ ⥤ Type u) {U : Stacks.AlgebraicGeometry.BigFppfOver B W hW}
    (a : yoneda.obj U ⟶ X) :
    Stacks.AlgebraicGeometry.relocalizeChart B W S hW hS h a =
      (Stacks.CategoryTheory.OverShriek.relocalizeYonedaIso h).inv.app U ≫
        (Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor h).map a := by
  rw [Stacks.AlgebraicGeometry.relocalizeChart, Stacks.AlgebraicGeometry.Space.relocalizedYonedaIso_eq]
  rfl

section Restriction

variable (Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B W hW)

/-- The structure sheaf of `Y` is the direct image of the structure sheaf of `Λ Y` along the
equivalence of small étale sites: the two agree on every chart, the underlying scheme of a chart
being unchanged by relocalization. -/
def _root_.Stacks.AlgebraicGeometry.Space.relocalizeRingMap :
    Stacks.AlgebraicGeometry.Space.smallEtaleRingSheaf B W hW Y.obj Y.property ⟶
      ((Stacks.AlgebraicGeometry.Space.SmallEtale.relocalizeEquivalence B W S hW hS h Y.obj).functor.sheafPushforwardContinuous
          RingCat.{u} (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B W hW Y.obj)
          (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (Stacks.AlgebraicGeometry.Space.relocalizeSpaceSE B W S hW hS h Y).obj)).obj
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingSheaf B S hS (Stacks.AlgebraicGeometry.Space.relocalizeSpaceSE B W S hW hS h Y).obj
          (Stacks.AlgebraicGeometry.Space.relocalizeSpaceSE B W S hW hS h Y).property) :=
  𝟙 _

/-- Reading a module on `Λ Y` back on `Y`: the direct image along the equivalence of small étale
sites, in the spelling of the structure sheaves. -/
def _root_.Stacks.AlgebraicGeometry.Space.relocalizeModulesRestriction :
    SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.smallEtaleRingSheaf B S hS (Stacks.AlgebraicGeometry.Space.relocalizeSpaceSE B W S hW hS h Y).obj
        (Stacks.AlgebraicGeometry.Space.relocalizeSpaceSE B W S hW hS h Y).property) ⥤
      SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.smallEtaleRingSheaf B W hW Y.obj Y.property) :=
  SheafOfModules.pushforward.{u} (Stacks.AlgebraicGeometry.Space.relocalizeRingMap B W S hW hS h Y)

/-- The inverse of `AlgebraicGeometry.Space.relocalizeModulesEquivalenceSE` is
`AlgebraicGeometry.Space.relocalizeModulesRestriction`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.relocalizeModulesEquivalence_inverse_eq_restriction :
    (Stacks.AlgebraicGeometry.Space.relocalizeModulesEquivalenceSE B W S hW hS h Y.property
      (Stacks.AlgebraicGeometry.Space.relocalizeSpaceSE B W S hW hS h Y).property).inverse =
      Stacks.AlgebraicGeometry.Space.relocalizeModulesRestriction B W S hW hS h Y :=
  rfl

/-- The adjunction of the equivalence `Mod(𝒪_Y) ≌ Mod(𝒪_{Λ Y})`, with its right adjoint
written as `AlgebraicGeometry.Space.relocalizeModulesRestriction`. -/
def _root_.Stacks.AlgebraicGeometry.Space.relocalizeModulesAdjunction :
    (Stacks.AlgebraicGeometry.Space.relocalizeModulesEquivalenceSE B W S hW hS h Y.property
      (Stacks.AlgebraicGeometry.Space.relocalizeSpaceSE B W S hW hS h Y).property).functor ⊣
      Stacks.AlgebraicGeometry.Space.relocalizeModulesRestriction B W S hW hS h Y :=
  (Stacks.AlgebraicGeometry.Space.relocalizeModulesEquivalenceSE B W S hW hS h Y.property
    (Stacks.AlgebraicGeometry.Space.relocalizeSpaceSE B W S hW hS h Y).property).toAdjunction

end Restriction

variable {Y Z : Stacks.AlgebraicGeometry.AlgebraicSpaces B W hW} (φ : Y ⟶ Z) (hφ : yoneda.relativelyRepresentable φ.hom)

/-- `Λ` of the base change square of a chart `V` of `Z` along `φ`, read with representable
corners: a base change of `Λ φ` along the chart of `Λ Z` attached to `V`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isPullback_relocalize_baseChangeSE (V : Stacks.AlgebraicGeometry.Space.SmallEtale B W hW Z.obj) :
    IsPullback
      ((Stacks.CategoryTheory.OverShriek.relocalizeYonedaIso h).inv.app (hφ.pullback V.obj.hom) ≫
        (Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor h).map (hφ.fst V.obj.hom))
      (yoneda.map ((Over.map h).map (hφ.snd V.obj.hom)))
      (Stacks.AlgebraicGeometry.Space.relocalizeHomSE B W S hW hS h φ).hom
      ((Stacks.CategoryTheory.OverShriek.relocalizeYonedaIso h).inv.app V.obj.left ≫
        (Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor h).map V.obj.hom) := by
  refine ((hφ.isPullback V.obj.hom).map (Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor h)).of_iso
    ((Stacks.CategoryTheory.OverShriek.relocalizeYonedaIso h).app _) (Iso.refl _)
    ((Stacks.CategoryTheory.OverShriek.relocalizeYonedaIso h).app _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp
  · exact (Stacks.CategoryTheory.OverShriek.relocalizeYonedaIso h).hom.naturality (hφ.snd V.obj.hom)
  · simp
  · simp

/-- The same square, with the charts of `Λ Y` and `Λ Z` read through the equivalences of small
étale sites. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isPullback_relocalize_baseChangeSE' (V : Stacks.AlgebraicGeometry.Space.SmallEtale B W hW Z.obj) :
    IsPullback
      ((Stacks.AlgebraicGeometry.Space.SmallEtale.relocalizeEquivalence B W S hW hS h Y.obj).functor.obj
        ((Stacks.AlgebraicGeometry.Space.smallBaseChange B W hW φ hφ).obj V)).obj.hom
      (yoneda.map ((Over.map h).map (hφ.snd V.obj.hom)))
      (Stacks.AlgebraicGeometry.Space.relocalizeHomSE B W S hW hS h φ).hom
      ((Stacks.AlgebraicGeometry.Space.SmallEtale.relocalizeEquivalence B W S hW hS h Z.obj).functor.obj V).obj.hom := by
  have h1 := Stacks.AlgebraicGeometry.Space.relocalizeChart_eq B W S hW hS h Y.obj ((Stacks.AlgebraicGeometry.Space.smallBaseChange B W hW φ hφ).obj V).obj.hom
  have h2 := Stacks.AlgebraicGeometry.Space.relocalizeChart_eq B W S hW hS h Z.obj V.obj.hom
  refine (Stacks.AlgebraicGeometry.Space.isPullback_relocalize_baseChangeSE B W S hW hS h φ hφ V).of_iso (Iso.refl _) (Iso.refl _)
    (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · exact h1.symm.trans (Category.id_comp _).symm
  · exact (Category.id_comp _).symm
  · exact (Category.id_comp _).symm
  · exact h2.symm.trans (Category.id_comp _).symm

/-- The representability of `Λ φ`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.relocalizeRepSE := Stacks.AlgebraicGeometry.Space.relativelyRepresentable_relocalizeHomSE B W S hW hS h φ hφ

/-- The comparison of the two base changes of a chart `V` of `Z`, on objects of the big fppf
site of `S`: the base change of the chart of `Λ Z` along `Λ φ` is the relocalization of the base
change of `V` along `φ`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.relocalizeBaseChangeOverIsoSE (V : Stacks.AlgebraicGeometry.Space.SmallEtale B W hW Z.obj) :
    (Stacks.AlgebraicGeometry.Space.relocalizeRepSE B W S hW hS h φ hφ).pullback
        ((Stacks.AlgebraicGeometry.Space.SmallEtale.relocalizeEquivalence B W S hW hS h Z.obj).functor.obj V).obj.hom ≅
      (Over.map h).obj (hφ.pullback V.obj.hom) :=
  Yoneda.fullyFaithful.preimageIso
    (((Stacks.AlgebraicGeometry.Space.relocalizeRepSE B W S hW hS h φ hφ).isPullback _).isoIsPullback _ _
      (Stacks.AlgebraicGeometry.Space.isPullback_relocalize_baseChangeSE' B W S hW hS h φ hφ V))

/-- The comparison `relocalizeBaseChangeOverIsoSE` followed by the structure map of the relocalized
base change of `V` along `φ` is the first projection of the base change along `Λ φ`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.relocalizeBaseChangeOverIso_hom_fstSE (V : Stacks.AlgebraicGeometry.Space.SmallEtale B W hW Z.obj) :
    yoneda.map (Stacks.AlgebraicGeometry.Space.relocalizeBaseChangeOverIsoSE B W S hW hS h φ hφ V).hom ≫
        ((Stacks.AlgebraicGeometry.Space.SmallEtale.relocalizeEquivalence B W S hW hS h Y.obj).functor.obj
          ((Stacks.AlgebraicGeometry.Space.smallBaseChange B W hW φ hφ).obj V)).obj.hom =
      (Stacks.AlgebraicGeometry.Space.relocalizeRepSE B W S hW hS h φ hφ).fst
        ((Stacks.AlgebraicGeometry.Space.SmallEtale.relocalizeEquivalence B W S hW hS h Z.obj).functor.obj V).obj.hom := by
  change yoneda.map ((Yoneda.fullyFaithful (C := Stacks.AlgebraicGeometry.BigFppfOver B S hS)).preimage _) ≫ _ = _
  rw [(Yoneda.fullyFaithful (C := Stacks.AlgebraicGeometry.BigFppfOver B S hS)).map_preimage]
  exact ((Stacks.AlgebraicGeometry.Space.relocalizeRepSE B W S hW hS h φ hφ).isPullback _).isoIsPullback_hom_fst _ _
    (Stacks.AlgebraicGeometry.Space.isPullback_relocalize_baseChangeSE' B W S hW hS h φ hφ V)

/-- The comparison `relocalizeBaseChangeOverIsoSE` followed by the relocalized second projection of
the base change of `V` along `φ` is the second projection of the base change along `Λ φ`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.relocalizeBaseChangeOverIso_hom_sndSE (V : Stacks.AlgebraicGeometry.Space.SmallEtale B W hW Z.obj) :
    (Stacks.AlgebraicGeometry.Space.relocalizeBaseChangeOverIsoSE B W S hW hS h φ hφ V).hom ≫ (Over.map h).map (hφ.snd V.obj.hom) =
      (Stacks.AlgebraicGeometry.Space.relocalizeRepSE B W S hW hS h φ hφ).snd
        ((Stacks.AlgebraicGeometry.Space.SmallEtale.relocalizeEquivalence B W S hW hS h Z.obj).functor.obj V).obj.hom := by
  refine (Yoneda.fullyFaithful (C := Stacks.AlgebraicGeometry.BigFppfOver B S hS)).map_injective ?_
  change yoneda.map ((Yoneda.fullyFaithful (C := Stacks.AlgebraicGeometry.BigFppfOver B S hS)).preimage _ ≫ _) = _
  rw [Functor.map_comp, (Yoneda.fullyFaithful (C := Stacks.AlgebraicGeometry.BigFppfOver B S hS)).map_preimage]
  exact ((Stacks.AlgebraicGeometry.Space.relocalizeRepSE B W S hW hS h φ hφ).isPullback _).isoIsPullback_hom_snd _ _
    (Stacks.AlgebraicGeometry.Space.isPullback_relocalize_baseChangeSE' B W S hW hS h φ hφ V)

/-- **Base change of charts commutes with relocalization**, on objects. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.relocalizeBaseChangeObjIsoSE (V : Stacks.AlgebraicGeometry.Space.SmallEtale B W hW Z.obj) :
    (Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.relocalizeHomSE B W S hW hS h φ)
          (Stacks.AlgebraicGeometry.Space.relocalizeRepSE B W S hW hS h φ hφ)).obj
        ((Stacks.AlgebraicGeometry.Space.SmallEtale.relocalizeEquivalence B W S hW hS h Z.obj).functor.obj V) ≅
      (Stacks.AlgebraicGeometry.Space.SmallEtale.relocalizeEquivalence B W S hW hS h Y.obj).functor.obj
        ((Stacks.AlgebraicGeometry.Space.smallBaseChange B W hW φ hφ).obj V) :=
  ObjectProperty.isoMk _
    (CostructuredArrow.isoMk (Stacks.AlgebraicGeometry.Space.relocalizeBaseChangeOverIsoSE B W S hW hS h φ hφ V)
      (Stacks.AlgebraicGeometry.Space.relocalizeBaseChangeOverIso_hom_fstSE B W S hW hS h φ hφ V))

/-- **Base change of charts commutes with relocalization**: the two functors from the small
étale site of `Z` to that of `Λ Y` — relocalize, then base change along `Λ φ`; base change along
`φ`, then relocalize — are isomorphic. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.relocalizeBaseChangeIsoSE :
    (Stacks.AlgebraicGeometry.Space.SmallEtale.relocalizeEquivalence B W S hW hS h Z.obj).functor ⋙
        Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.relocalizeHomSE B W S hW hS h φ)
          (Stacks.AlgebraicGeometry.Space.relocalizeRepSE B W S hW hS h φ hφ) ≅
      Stacks.AlgebraicGeometry.Space.smallBaseChange B W hW φ hφ ⋙ (Stacks.AlgebraicGeometry.Space.SmallEtale.relocalizeEquivalence B W S hW hS h
          Y.obj).functor :=
  NatIso.ofComponents (Stacks.AlgebraicGeometry.Space.relocalizeBaseChangeObjIsoSE B W S hW hS h φ hφ) (by
    intro V V' k
    refine ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ ?_)
    let k₁ := ((Stacks.AlgebraicGeometry.Space.SmallEtale.relocalizeEquivalence B W S hW hS h Z.obj).functor ⋙
      Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.relocalizeHomSE B W S hW hS h φ)
        (Stacks.AlgebraicGeometry.Space.relocalizeRepSE B W S hW hS h φ hφ)).map k
    let k₂ := (Stacks.AlgebraicGeometry.Space.smallBaseChange B W hW φ hφ ⋙
      (Stacks.AlgebraicGeometry.Space.SmallEtale.relocalizeEquivalence B W S hW hS h Y.obj).functor).map k
    have e1 := Stacks.AlgebraicGeometry.Space.relocalizeBaseChangeOverIso_hom_fstSE B W S hW hS h φ hφ V'
    have e2 := Stacks.AlgebraicGeometry.Space.relocalizeBaseChangeOverIso_hom_fstSE B W S hW hS h φ hφ V
    have e3 := Stacks.AlgebraicGeometry.Space.relocalizeBaseChangeOverIso_hom_sndSE B W S hW hS h φ hφ V'
    have e4 := Stacks.AlgebraicGeometry.Space.relocalizeBaseChangeOverIso_hom_sndSE B W S hW hS h φ hφ V
    have w1 := CostructuredArrow.w k₁.hom
    have w2 := CostructuredArrow.w k₂.hom
    have m1 := Stacks.AlgebraicGeometry.Space.smallBaseChange_map_snd B S hS (Stacks.AlgebraicGeometry.Space.relocalizeHomSE B W S hW hS h φ)
      (Stacks.AlgebraicGeometry.Space.relocalizeRepSE B W S hW hS h φ hφ)
      ((Stacks.AlgebraicGeometry.Space.SmallEtale.relocalizeEquivalence B W S hW hS h Z.obj).functor.map k)
    have m0 := Stacks.AlgebraicGeometry.Space.smallBaseChange_map_snd B W hW φ hφ k
    have hsnd : (k₁.hom.left ≫ (Stacks.AlgebraicGeometry.Space.relocalizeBaseChangeOverIsoSE B W S hW hS h φ hφ V').hom) ≫
          (Over.map h).map (hφ.snd V'.obj.hom) =
        ((Stacks.AlgebraicGeometry.Space.relocalizeBaseChangeOverIsoSE B W S hW hS h φ hφ V).hom ≫ k₂.hom.left) ≫
          (Over.map h).map (hφ.snd V'.obj.hom) :=
      (Category.assoc _ _ _).trans ((congrArg (k₁.hom.left ≫ ·) e3).trans (m1.trans
        ((congrArg (· ≫ _) e4.symm).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) ((Functor.map_comp (Over.map h) _ _).symm.trans
            ((congrArg (Over.map h).map m0.symm).trans (Functor.map_comp (Over.map h) _ _)))).trans
            (Category.assoc _ _ _).symm)))))
    refine (Yoneda.fullyFaithful (C := Stacks.AlgebraicGeometry.BigFppfOver B S hS)).map_injective
      ((Stacks.AlgebraicGeometry.Space.isPullback_relocalize_baseChangeSE' B W S hW hS h φ hφ V').hom_ext ?_ ?_)
    · exact (congrArg (· ≫ _) (Functor.map_comp _ _ _)).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) e1).trans (w1.trans (e2.symm.trans ((congrArg (_ ≫ ·) w2.symm).trans
          ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ _) (Functor.map_comp _ _ _).symm)))))))
    · exact (Functor.map_comp _ _ _).symm.trans ((congrArg yoneda.map hsnd).trans
        (Functor.map_comp _ _ _)))

/-- The comparison of charts is inverse to the base change of `V` on underlying morphisms. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.relocalizeBaseChangeOverIso_inv_sndSE (V : Stacks.AlgebraicGeometry.Space.SmallEtale B W hW Z.obj) :
    (Stacks.AlgebraicGeometry.Space.relocalizeBaseChangeOverIsoSE B W S hW hS h φ hφ V).inv ≫
      (Stacks.AlgebraicGeometry.Space.relocalizeRepSE B W S hW hS h φ hφ).snd
        ((Stacks.AlgebraicGeometry.Space.SmallEtale.relocalizeEquivalence B W S hW hS h Z.obj).functor.obj V).obj.hom =
      (Over.map h).map (hφ.snd V.obj.hom) :=
  (congrArg (_ ≫ ·) (Stacks.AlgebraicGeometry.Space.relocalizeBaseChangeOverIso_hom_sndSE B W S hW hS h φ hφ V).symm).trans
    (Iso.inv_hom_id_assoc _ _)

section PushforwardSquare

/-- Base change of charts along `φ` followed by relocalization is continuous. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isContinuous_smallBaseChange_comp_relocalizeEquivalence_functor :
    (Stacks.AlgebraicGeometry.Space.smallBaseChange B W hW φ hφ ⋙
      (Stacks.AlgebraicGeometry.Space.SmallEtale.relocalizeEquivalence B W S hW hS h Y.obj).functor).IsContinuous
      (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B W hW Z.obj) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS _) :=
  have := Stacks.AlgebraicGeometry.Space.isContinuous_smallBaseChange B W hW φ hφ
  Functor.isContinuous_comp _ _ _ (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B W hW Y.obj) _

/-- Relocalization followed by base change of charts along `Λ φ` is continuous. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isContinuous_relocalizeEquivalence_functor_comp_smallBaseChange :
    ((Stacks.AlgebraicGeometry.Space.SmallEtale.relocalizeEquivalence B W S hW hS h Z.obj).functor ⋙ Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS
      (Stacks.AlgebraicGeometry.Space.relocalizeHomSE B W S hW hS h φ) (Stacks.AlgebraicGeometry.Space.relocalizeRepSE B W S hW hS h φ hφ)).IsContinuous
      (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B W hW Z.obj) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS _) :=
  have := Stacks.AlgebraicGeometry.Space.isContinuous_smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.relocalizeHomSE B W S hW hS h φ)
    (Stacks.AlgebraicGeometry.Space.relocalizeRepSE B W S hW hS h φ hφ)
  Functor.isContinuous_comp _ _ _ (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS _) _

/-- The structure maps of the sheaves of rings round the square of
`AlgebraicGeometry.Space.relocalizeBaseChangeIsoSE` are compatible: both are pulling regular
functions back along the cartesian projection of a base-changed chart. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.relocalizeSharp_compat :
    haveI := Stacks.AlgebraicGeometry.Space.isContinuous_smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.relocalizeHomSE B W S hW hS h φ)
      (Stacks.AlgebraicGeometry.Space.relocalizeRepSE B W S hW hS h φ hφ)
    haveI := Stacks.AlgebraicGeometry.Space.isContinuous_smallBaseChange B W hW φ hφ
    haveI := Stacks.AlgebraicGeometry.Space.isContinuous_smallBaseChange_comp_relocalizeEquivalence_functor B W S hW hS h φ hφ
    haveI := Stacks.AlgebraicGeometry.Space.isContinuous_relocalizeEquivalence_functor_comp_smallBaseChange B W S hW hS h φ hφ
    (Stacks.AlgebraicGeometry.Space.relocalizeRingMap B W S hW hS h Z ≫
        ((Stacks.AlgebraicGeometry.Space.SmallEtale.relocalizeEquivalence B W S hW hS h Z.obj).functor.sheafPushforwardContinuous
          RingCat.{u} (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B W hW Z.obj) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS _)).map
          (Stacks.AlgebraicGeometry.Space.smallBaseChangeSharp B S hS (Stacks.AlgebraicGeometry.Space.relocalizeHomSE B W S hW hS h φ)
            (Stacks.AlgebraicGeometry.Space.relocalizeRepSE B W S hW hS h φ hφ))) ≫
      (Functor.sheafPushforwardContinuousNatTrans
          (Stacks.AlgebraicGeometry.Space.relocalizeBaseChangeIsoSE B W S hW hS h φ hφ).symm.hom RingCat.{u}
          (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B W hW Z.obj) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS _)).app
          (Stacks.AlgebraicGeometry.Space.smallEtaleRingSheaf B S hS (Stacks.AlgebraicGeometry.Space.relocalizeSpaceSE B W S hW hS h Y).obj
            (Stacks.AlgebraicGeometry.Space.relocalizeSpaceSE B W S hW hS h Y).property) =
      Stacks.AlgebraicGeometry.Space.smallBaseChangeSharp B W hW φ hφ ≫
        ((Stacks.AlgebraicGeometry.Space.smallBaseChange B W hW φ hφ).sheafPushforwardContinuous RingCat.{u}
          (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B W hW Z.obj) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B W hW Y.obj)).map
          (Stacks.AlgebraicGeometry.Space.relocalizeRingMap B W S hW hS h Y) := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U => ?_))
  exact ((forget₂ CommRingCat RingCat).map_comp _ _).symm.trans
    (congrArg (forget₂ CommRingCat RingCat).map ((Scheme.Γ.map_comp _ _).symm.trans
      (congrArg Scheme.Γ.map (congrArg Quiver.Hom.op
        (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map_comp _ _).symm.trans
          (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map
            (Stacks.AlgebraicGeometry.Space.relocalizeBaseChangeOverIso_inv_sndSE B W S hW hS h φ hφ U.unop)))))))

/-- **Direct images commute with relocalization**: for a representable `φ`, the direct image
along `Λ φ` followed by the equivalence for `Z` is the equivalence for `Y` followed by the direct
image along `φ`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.relocalizePushforwardIsoSE :
    Stacks.AlgebraicGeometry.Space.smallBaseChangeModulePushforward B S hS (Stacks.AlgebraicGeometry.Space.relocalizeHomSE B W S hW hS h φ)
        (Stacks.AlgebraicGeometry.Space.relocalizeRepSE B W S hW hS h φ hφ) ⋙ Stacks.AlgebraicGeometry.Space.relocalizeModulesRestriction B W S hW hS h Z ≅
      Stacks.AlgebraicGeometry.Space.relocalizeModulesRestriction B W S hW hS h Y ⋙ Stacks.AlgebraicGeometry.Space.smallBaseChangeModulePushforward B W hW φ hφ :=
  haveI := Stacks.AlgebraicGeometry.Space.isContinuous_smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.relocalizeHomSE B W S hW hS h φ)
    (Stacks.AlgebraicGeometry.Space.relocalizeRepSE B W S hW hS h φ hφ)
  haveI := Stacks.AlgebraicGeometry.Space.isContinuous_smallBaseChange B W hW φ hφ
  haveI := Stacks.AlgebraicGeometry.Space.isContinuous_smallBaseChange_comp_relocalizeEquivalence_functor B W S hW hS h φ hφ
  haveI := Stacks.AlgebraicGeometry.Space.isContinuous_relocalizeEquivalence_functor_comp_smallBaseChange B W S hW hS h φ hφ
  Stacks.SheafOfModules.pushforwardSquareIsoOfIso (Stacks.AlgebraicGeometry.Space.smallBaseChangeSharp B W hW φ hφ)
    (Stacks.AlgebraicGeometry.Space.smallBaseChangeSharp B S hS (Stacks.AlgebraicGeometry.Space.relocalizeHomSE B W S hW hS h φ)
      (Stacks.AlgebraicGeometry.Space.relocalizeRepSE B W S hW hS h φ hφ))
    (Stacks.AlgebraicGeometry.Space.relocalizeRingMap B W S hW hS h Z) (Stacks.AlgebraicGeometry.Space.relocalizeRingMap B W S hW hS h Y)
    (Stacks.AlgebraicGeometry.Space.relocalizeBaseChangeIsoSE B W S hW hS h φ hφ) (Stacks.AlgebraicGeometry.Space.relocalizeSharp_compat B W S hW hS h φ hφ)

end PushforwardSquare

/-- **Inverse images commute with relocalization**: for a representable morphism `φ : Y ⟶ Z`
of algebraic spaces over `T`, the inverse image along `φ` followed by the equivalence
`Mod(𝒪_Y) ≌ Mod(𝒪_{Λ Y})` is the equivalence for `Z` followed by the inverse image along `Λ φ`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.relocalizeModulePullbackIsoSE :
    Stacks.AlgebraicGeometry.Space.modulePullback B W hW φ ⋙
        (Stacks.AlgebraicGeometry.Space.relocalizeModulesEquivalenceSE B W S hW hS h Y.property
          (Stacks.AlgebraicGeometry.Space.relocalizeSpaceSE B W S hW hS h Y).property).functor ≅
      (Stacks.AlgebraicGeometry.Space.relocalizeModulesEquivalenceSE B W S hW hS h Z.property
          (Stacks.AlgebraicGeometry.Space.relocalizeSpaceSE B W S hW hS h Z).property).functor ⋙
        Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.relocalizeHomSE B W S hW hS h φ) :=
  Adjunction.leftAdjointUniq
    ((((Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction B W hW φ).ofNatIsoRight
        (Stacks.AlgebraicGeometry.Space.modulePushforwardChartIso B W hW φ hφ)).comp
      (Stacks.AlgebraicGeometry.Space.relocalizeModulesAdjunction B W S hW hS h Y)))
    (((Stacks.AlgebraicGeometry.Space.relocalizeModulesAdjunction B W S hW hS h Z).comp
      ((Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction B S hS (Stacks.AlgebraicGeometry.Space.relocalizeHomSE B W S hW hS h φ)).ofNatIsoRight
        (Stacks.AlgebraicGeometry.Space.modulePushforwardChartIso B S hS (Stacks.AlgebraicGeometry.Space.relocalizeHomSE B W S hW hS h φ)
          (Stacks.AlgebraicGeometry.Space.relocalizeRepSE B W S hW hS h φ hφ)))).ofNatIsoRight
      (Stacks.AlgebraicGeometry.Space.relocalizePushforwardIsoSE B W S hW hS h φ hφ))


end AlgebraicGeometry.Space

end
