module

public import StacksFrontier.AlgebraicGeometry.Spaces.GrothendieckExistence.EquivalencePort.ChartAdicQuotientGeneric
public import StacksFrontier.AlgebraicGeometry.Spaces.GrothendieckExistence.EquivalencePort.ChartBaseIdealSheaf
public import StacksFrontier.AlgebraicGeometry.Spaces.GrothendieckExistence.EquivalencePort.RepresentedChartSupport
public import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedTwistCohomology
public import StacksFrontier.AlgebraicGeometry.Spaces.CoherentCompletionFunctor
public import StacksFrontier.AlgebraicGeometry.Groupoids.CoherentColimit

namespace Stacks.Algebraization.HasProperSupport.C1573
end Stacks.Algebraization.HasProperSupport.C1573
namespace AlgebraicGeometry.Space.C1573
end AlgebraicGeometry.Space.C1573

/-!
# Algebraization on a represented algebraic space from algebraization on the scheme

Let `U` be an object of the big fppf site over `Spec A`, with scheme `T` locally of finite type
over `A`.  If every coherent `I`-adic system on `T` with support proper over `A` is the completion
of a coherent module with support proper over `A`, then the same holds on the algebraic space
`h_U`
(`AlgebraicGeometry.Space.C1573.exists_adicQuotientSystem_iso_of_scheme_algebraization`).  The
transfer is the Zariski restriction along the identity chart, which is fully faithful on
quasi-coherent modules, carries coherent adic systems to coherent adic systems and completions to
completions, and identifies the two notions of proper support.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

attribute [local instance] Stacks.AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice

namespace Stacks.Algebraization

open _root_.Stacks.Algebraization.C1573
/-- Proper support is invariant under isomorphism. -/
theorem HasProperSupport.C1573.of_iso {X S : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ S)
    [AlgebraicGeometry.LocallyOfFiniteType f] {F G : X.Modules} (e : F ≅ G)
    (h : HasProperSupport f F) : HasProperSupport f G := by
  obtain ⟨Z, hZ, hp⟩ := h
  exact ⟨Z, hZ.trans (SheafOfModules.supp_eq_of_iso e), hp⟩

/-- Proper support along equal morphisms. -/
theorem HasProperSupport.C1573.of_eq {X S : AlgebraicGeometry.Scheme.{u}} {f g : X ⟶ S}
    [AlgebraicGeometry.LocallyOfFiniteType f] [AlgebraicGeometry.LocallyOfFiniteType g]
    (h : f = g) {F : X.Modules} (hF : HasProperSupport f F) : HasProperSupport g F := by
  subst h
  exact hF

end Stacks.Algebraization

namespace AlgebraicGeometry.Space

open _root_.Stacks.AlgebraicGeometry.C1573 _root_.AlgebraicGeometry.Space.C1573
variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {A : Type u} [CommRing A] {hA : B.Contains (Spec (.of A))}

/-- The structure morphism of a represented algebraic space to the base, read on schemes, is the
structure morphism of the representing object. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.C1573.toScheme_map_preimage_baseObject (U : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (.of A)) hA)
    (f : yoneda.obj U ⟶ yoneda.obj (Stacks.AlgebraicGeometry.Space.baseObject A B hA)) :
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of A)) hA).map (yoneda.preimage f) = B.inclusion.map U.hom := by
  change B.inclusion.map (yoneda.preimage f).left = _
  rw [← Over.w (yoneda.preimage f)]
  simp

/-- **Algebraization transfers from the scheme to the algebraic space it represents.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.C1573.exists_adicQuotientSystem_iso_of_scheme_algebraization [IsNoetherianRing A]
    (I : Ideal A)
    (U : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (.of A)) hA) [LocallyOfFiniteType (B.inclusion.map U.hom)]
    [IsLocallyNoetherian (B.inclusion.obj U.left)]
    (halg : ∀ E : Stacks.Coherent.CoherentAdicSystems
        (Stacks.Cohomology.FormalFunctions.baseIdealSheaf A I (B.inclusion.map U.hom)),
      Stacks.Algebraization.HasProperSupport (B.inclusion.map U.hom) (E.obj.obj (op 0)) →
      ∃ F : Stacks.AlgebraicGeometry.SheafOfModules.CoherentModules
          (B.inclusion.obj U.left).ringCatSheaf,
        Stacks.Algebraization.HasProperSupport (B.inclusion.map U.hom) F.obj ∧
          Nonempty ((Stacks.Algebraization.completionFunctor _
            (Stacks.Cohomology.FormalFunctions.baseIdealSheaf A I (B.inclusion.map U.hom))).obj F ≅
              E))
    (f : Stacks.AlgebraicGeometry.schemeSpace U ⟶ Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.Space.baseObject A B hA))
    (hf : Stacks.AlgebraicGeometry.Space.IsLocallyOfFiniteType B (Spec (.of A)) hA f.hom)
    (G : Stacks.AlgebraicGeometry.Space.CoherentAdicSystems B (Spec (.of A)) hA (yoneda.obj U)
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B (Spec (.of A)) hA U)
      (Stacks.AlgebraicGeometry.Space.C1573.baseIdealSubmodule (yoneda.obj U) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B (Spec (.of A)) hA U) I))
    (hG0 : Stacks.AlgebraicGeometry.Space.HasProperSupport B (Spec (.of A)) hA (Stacks.AlgebraicGeometry.schemeSpace U).property
      (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.Space.baseObject A B hA)).property f.hom hf
      ((SheafOfModules.toSheaf _).obj (G.obj.obj (op 0)))) :
    ∃ F : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B (Spec (.of A)) hA (yoneda.obj U)
        (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B (Spec (.of A)) hA U),
      Stacks.AlgebraicGeometry.Space.IsCoherent B (Spec (.of A)) hA (yoneda.obj U) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B (Spec (.of A)) hA U)
          F ∧
        Stacks.AlgebraicGeometry.Space.HasProperSupport B (Spec (.of A)) hA (Stacks.AlgebraicGeometry.schemeSpace U).property
          (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.Space.baseObject A B hA)).property f.hom hf ((SheafOfModules.toSheaf _).obj F) ∧
        Nonempty (G.obj ≅ Stacks.AlgebraicGeometry.Space.adicQuotientSystem B (Spec (.of A)) hA (yoneda.obj U)
          (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B (Spec (.of A)) hA U)
          (Stacks.AlgebraicGeometry.Space.C1573.baseIdealSubmodule (yoneda.obj U) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B (Spec (.of A)) hA U) I)
          F) := by
  obtain ⟨fh⟩ := f
  obtain ⟨q, rfl⟩ : ∃ q : U ⟶ Stacks.AlgebraicGeometry.Space.baseObject A B hA, yoneda.map q = fh :=
    ⟨yoneda.preimage fh, yoneda.map_preimage fh⟩
  have hq : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of A)) hA).map q = B.inclusion.map U.hom :=
    Stacks.AlgebraicGeometry.Space.C1573.toScheme_map_preimage_baseObject U (yoneda.map q) ▸ by rw [Functor.preimage_map]
  have : LocallyOfFiniteType ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of A)) hA).map q) :=
    hq ▸ inferInstance
  have : IsLocallyNoetherian ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of A)) hA).obj U) :=
    inferInstanceAs (IsLocallyNoetherian (B.inclusion.obj U.left))
  have : IsLocallyNoetherian (Stacks.AlgebraicGeometry.Space.chartScheme (Stacks.AlgebraicGeometry.Space.idEtaleChart B (Spec (.of A)) hA U)) :=
    inferInstanceAs (IsLocallyNoetherian (B.inclusion.obj U.left))
  have : Fact (Stacks.AlgebraicGeometry.Space.HasEtaleLocalProperty B (Spec (.of A)) hA (yoneda.obj U)
      (fun V : Scheme.{u} => IsLocallyNoetherian V)) :=
    ⟨Stacks.AlgebraicGeometry.Space.hasEtaleLocalProperty_of_representable B (Spec (.of A)) hA _ _ U (Iso.refl _) inferInstance⟩
  have hK := Stacks.AlgebraicGeometry.Space.C1573.map_chartSectionsRingHom_baseIdealSheaf
    ⟨yoneda.obj U, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B (Spec (.of A)) hA U⟩ I
    (Stacks.AlgebraicGeometry.Space.idEtaleChart B (Spec (.of A)) hA U)
  have hIqc := Stacks.AlgebraicGeometry.Space.C1573.isQuasicoherentOnSite_baseIdealSubmodule (X := yoneda.obj U)
    (hX := Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B (Spec (.of A)) hA U) I
  have hIcart := Stacks.AlgebraicGeometry.Space.isCartesianOnAffineCharts_of_isQuasicoherentOnSite B (Spec (.of A)) hA
    (yoneda.obj U) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B (Spec (.of A)) hA U) _ hIqc
  let E : Stacks.Coherent.CoherentAdicSystems
      (Stacks.Cohomology.FormalFunctions.baseIdealSheaf A I (B.inclusion.map U.hom)) :=
    ⟨G.obj ⋙ Stacks.AlgebraicGeometry.Space.C1573.chartZariskiModule B (Spec (.of A)) hA
      ⟨yoneda.obj U, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B (Spec (.of A)) hA U⟩
      (Stacks.AlgebraicGeometry.Space.idEtaleChart B (Spec (.of A)) hA U),
      Stacks.AlgebraicGeometry.Space.C1573.isCoherentAdicSystem_chartZariskiModule B (Spec (.of A)) hA
        (X := ⟨yoneda.obj U, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B (Spec (.of A)) hA U⟩)
        (Stacks.AlgebraicGeometry.Space.idEtaleChart B (Spec (.of A)) hA U) _ _ hK hIcart G⟩
  have hE0 : Stacks.Algebraization.HasProperSupport (B.inclusion.map U.hom) (E.obj.obj (op 0)) :=
    Stacks.Algebraization.HasProperSupport.C1573.of_eq hq
      ((Stacks.AlgebraicGeometry.Space.C1573.hasProperSupport_yoneda_map_iff B (Spec (.of A)) hA q hf (G.obj.obj (op 0))
        (G.property.1 0).toIsQuasicoherentOnSite).1 hG0)
  obtain ⟨FV, hFV, ⟨eV⟩⟩ := halg E hE0
  have : (Stacks.Root.SheafOfModules.IsCoherent FV.obj) := FV.property
  have hFVq : FV.obj.IsQuasicoherent := Stacks.isQuasicoherent_of_isCoherent FV.obj
  let F := ((Stacks.AlgebraicGeometry.Space.representedQuasicoherentSchemeEquivalence B (Spec (.of A)) hA U).functor.obj
    ⟨FV.obj, hFVq⟩).obj
  have hF : Stacks.AlgebraicGeometry.Space.IsCoherent B (Spec (.of A)) hA (yoneda.obj U)
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B (Spec (.of A)) hA U) F :=
    Stacks.AlgebraicGeometry.Space.isCoherent_representedQuasicoherentSchemeEquivalence B (Spec (.of A)) hA U FV.obj hFVq
      FV.property.isFiniteType
  obtain ⟨eΦ⟩ := Stacks.AlgebraicGeometry.Space.nonempty_chartZariskiPushforward_idEtaleChart_iso B (Spec (.of A)) hA U FV.obj hFVq
  refine ⟨F, hF, ?_, ?_⟩
  · exact (Stacks.AlgebraicGeometry.Space.C1573.hasProperSupport_yoneda_map_iff B (Spec (.of A)) hA q hf F
      hF.toIsQuasicoherentOnSite).2 <| Stacks.Algebraization.HasProperSupport.C1573.of_iso _ eΦ.symm
      (Stacks.Algebraization.HasProperSupport.C1573.of_eq hq.symm hFV)
  · have hc := Stacks.AlgebraicGeometry.Space.C1573.isIso_chartCompletionHom B (Spec (.of A)) hA
      (X := ⟨yoneda.obj U, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B (Spec (.of A)) hA U⟩)
      (Stacks.AlgebraicGeometry.Space.idEtaleChart B (Spec (.of A)) hA U)
      (Stacks.AlgebraicGeometry.Space.C1573.baseIdealSubmodule (yoneda.obj U) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B (Spec (.of A)) hA U) I)
      (Stacks.Cohomology.FormalFunctions.baseIdealSheaf A I (B.inclusion.map U.hom)) hK F hF hIcart
    let c := @asIso _ _ _ _ _ hc
    let eC : Stacks.AlgebraicGeometry.Space.C1573.chartCoherentModuleOf B (Spec (.of A)) hA
        (X := ⟨yoneda.obj U, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B (Spec (.of A)) hA U⟩)
        (Stacks.AlgebraicGeometry.Space.idEtaleChart B (Spec (.of A)) hA U) F hF ≅ FV :=
      (ObjectProperty.fullyFaithfulι _).preimageIso eΦ
    let e1 := (ObjectProperty.ι _).mapIso
      ((Stacks.Algebraization.completionFunctor _ _).mapIso eC ≪≫ eV)
    let eSys := c.symm ≪≫ e1
    let P := Stacks.SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      (Stacks.AlgebraicGeometry.Space.structureRingSheaf B (Spec (.of A)) hA
        ⟨yoneda.obj U, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B (Spec (.of A)) hA U⟩)
    have hFF := Stacks.AlgebraicGeometry.Space.C1573.chartZariskiModuleFullyFaithfulIdEtaleChart B (Spec (.of A)) hA U
    let Aq := P.lift (Stacks.AlgebraicGeometry.Space.adicQuotientSystem B (Spec (.of A)) hA (yoneda.obj U)
        (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B (Spec (.of A)) hA U)
        (Stacks.AlgebraicGeometry.Space.C1573.baseIdealSubmodule (yoneda.obj U) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B (Spec (.of A)) hA U) I) F)
      (fun n => ((Stacks.AlgebraicGeometry.Space.isCoherentAdicSystem_adicQuotientSystem B (Spec (.of A)) hA _ _ _ hIqc F
        hF).1 n.unop).toIsQuasicoherentOnSite)
    let Gq := P.lift G.obj (fun n => (G.property.1 n.unop).toIsQuasicoherentOnSite)
    let Z := Stacks.AlgebraicGeometry.Space.C1573.chartZariskiModule B (Spec (.of A)) hA
      ⟨yoneda.obj U, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B (Spec (.of A)) hA U⟩
      (Stacks.AlgebraicGeometry.Space.idEtaleChart B (Spec (.of A)) hA U)
    let eq' : Aq ⋙ (P.ι ⋙ Z) ≅ Gq ⋙ (P.ι ⋙ Z) :=
      (Functor.associator Aq P.ι Z).symm ≪≫
        Functor.isoWhiskerRight (P.liftCompιIso _ _) Z ≪≫ eSys ≪≫
        (Functor.isoWhiskerRight (P.liftCompιIso _ _) Z).symm ≪≫ Functor.associator Gq P.ι Z
    exact ⟨(P.liftCompιIso _ _).symm ≪≫
      Functor.isoWhiskerRight ((hFF.whiskeringRight ℕᵒᵖ).preimageIso eq').symm P.ι ≪≫
      P.liftCompιIso _ _⟩

end AlgebraicGeometry.Space

end
