module

public import StacksFrontier.AlgebraicGeometry.Spaces.GrothendieckExistence.EquivalencePort.InverseImageIdealCartesian
public import StacksFrontier.AlgebraicGeometry.Spaces.GrothendieckExistence.HomBijection.BaseIdealSheaf
public import StacksFrontier.AlgebraicGeometry.Spaces.GrothendieckExistence.EquivalencePort.DirectImageCompletionComparison
public import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentCartesianOnAffineCharts

/-!
# The inverse image of `I 𝒪_X` is `I 𝒪_{X'}`

For a representable morphism `π : X' ⟶ X` of algebraic spaces over `Spec A` and an ideal `I` of
`A`, the inverse-image ideal `π⁻¹(I 𝒪_X) 𝒪_{X'}` is `I 𝒪_{X'}`.

## Main results

* `AlgebraicGeometry.Space.C1573.chartIdealPullbackHom_baseChartHom`: a scalar of the base pulls
  back to itself along small-chart base change.
* `AlgebraicGeometry.Space.C1573.inverseImageIdeal_baseIdealSheaf`: the inverse image of `I 𝒪_X`
  along a representable morphism `X' ⟶ X` is `I 𝒪_{X'}`.
-/

namespace Stacks.Ideal.C1573
end Stacks.Ideal.C1573
namespace AlgebraicGeometry.Space.C1573
end AlgebraicGeometry.Space.C1573

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

/-- Three successive extensions of an ideal along ring maps whose composite is `k`, starting from
the extension of `I` along the first, are the extension of `I` along `k`. -/
theorem Stacks.Ideal.C1573.map_map_map_of_comp {R₁ R₂ R₃ R₄ : Type*} [CommSemiring R₁]
    [CommSemiring R₂] [CommSemiring R₃] [CommSemiring R₄] (h : R₁ →+* R₂) (f : R₂ →+* R₃)
    (g : R₃ →+* R₄) (k : R₁ →+* R₄) (hk : ∀ a, g (f (h a)) = k a) (I : Ideal R₁) {J : Ideal R₂}
    (hJ : J = Ideal.map h I) : Ideal.map g (Ideal.map f J) = Ideal.map k I := by
  rw [hJ, Ideal.map_map, Ideal.map_map]
  congr 1
  exact RingHom.ext hk

namespace AlgebraicGeometry.Space

open _root_.AlgebraicGeometry.Space.C1573
variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {A : Type u} [CommRing A] {hA : B.Contains (Spec (.of A))}

/-- A scalar of the base restricts to itself along a morphism of étale charts. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.C1573.chartSectionsRestrict_baseChartHom (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B (Spec (.of A)) hA)
    {U V : Stacks.AlgebraicGeometry.Space.SmallEtale B (Spec (.of A)) hA X.obj} (mm : V ⟶ U) (a : A) :
    Stacks.AlgebraicGeometry.Space.chartSectionsRestrict B (Spec (.of A)) hA X mm (Stacks.AlgebraicGeometry.Space.C1573.specBaseChartHom X.obj X.property U a) =
      Stacks.AlgebraicGeometry.Space.C1573.specBaseChartHom X.obj X.property V a :=
  (Stacks.AlgebraicGeometry.Space.baseRingHom A B hA X.obj X.property a).property mm.op

/-- A scalar of the base pulls back to itself along small-chart base change. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.C1573.chartIdealPullbackHom_baseChartHom {X X' : Stacks.AlgebraicGeometry.AlgebraicSpaces B (Spec (.of A)) hA}
    (π : X' ⟶ X) (hπ : yoneda.relativelyRepresentable π.hom)
    (Q : Stacks.AlgebraicGeometry.Space.SmallEtale B (Spec (.of A)) hA X.obj) (a : A) :
    Stacks.AlgebraicGeometry.Space.chartIdealPullbackHom B (Spec (.of A)) hA π hπ Q (Stacks.AlgebraicGeometry.Space.C1573.specBaseChartHom X.obj X.property Q a) =
      Stacks.AlgebraicGeometry.Space.C1573.specBaseChartHom X'.obj X'.property ((Stacks.AlgebraicGeometry.Space.smallBaseChange B (Spec (.of A)) hA π hπ).obj Q) a := by
  have hw := Over.w (hπ.snd Q.obj.hom)
  change (Scheme.Γ.map (B.inclusion.map (hπ.snd Q.obj.hom).left).op)
      (((Scheme.ΓSpecIso (.of A)).inv ≫
        Scheme.Γ.map ((B.inclusion.map
          ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B (Spec (.of A)) hA X.obj).obj Q).hom).op)).hom a) =
    ((Scheme.ΓSpecIso (.of A)).inv ≫ Scheme.Γ.map ((B.inclusion.map
      ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B (Spec (.of A)) hA X'.obj).obj
        ((Stacks.AlgebraicGeometry.Space.smallBaseChange B (Spec (.of A)) hA π hπ).obj Q)).hom).op)).hom a
  have hw' : ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B (Spec (.of A)) hA X'.obj).obj
      ((Stacks.AlgebraicGeometry.Space.smallBaseChange B (Spec (.of A)) hA π hπ).obj Q)).hom =
        (hπ.snd Q.obj.hom).left ≫ ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B (Spec (.of A)) hA X.obj).obj
            Q).hom := hw.symm
  rw [hw']
  rfl

/-- **The inverse image of `I 𝒪_X` along a representable morphism is `I 𝒪_{X'}`.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.C1573.inverseImageIdeal_baseIdealSheaf {X X' : Stacks.AlgebraicGeometry.AlgebraicSpaces B (Spec (.of A)) hA}
    (π : X' ⟶ X) (hπ : yoneda.relativelyRepresentable π.hom) (I : Ideal A) :
    Stacks.AlgebraicGeometry.Space.C1573.inverseImageIdeal B (Spec (.of A)) hA π hπ (Stacks.AlgebraicGeometry.Space.C1573.baseIdealSubmodule X.obj X.property I) =
      Stacks.AlgebraicGeometry.Space.C1573.baseIdealSubmodule X'.obj X'.property I := by
  have hI : Stacks.AlgebraicGeometry.Space.IsCartesianOnAffineCharts (hF := X.property)
      (Stacks.AlgebraicGeometry.Space.C1573.baseIdealSubmodule X.obj X.property I).toSheafOfModules :=
    Stacks.AlgebraicGeometry.Space.isCartesianOnAffineCharts_of_isQuasicoherentOnSite B (Spec (.of A)) hA X.obj X.property _
      (Stacks.AlgebraicGeometry.Space.C1573.isQuasicoherentOnSite_baseIdealSubmodule (X := X.obj) (hX := X.property) I)
  have key : ∀ (T₁ : Stacks.AlgebraicGeometry.Space.SmallEtale B (Spec (.of A)) hA X'.obj), IsAffine (Stacks.AlgebraicGeometry.Space.chartScheme T₁) →
      ∀ (Q : Stacks.AlgebraicGeometry.Space.SmallEtale B (Spec (.of A)) hA X.obj), IsAffine (Stacks.AlgebraicGeometry.Space.chartScheme Q) →
        (T₁ ⟶ (Stacks.AlgebraicGeometry.Space.smallBaseChange B (Spec (.of A)) hA π hπ).obj Q) →
        (Stacks.AlgebraicGeometry.Space.C1573.inverseImageIdeal B (Spec (.of A)) hA π hπ
            (Stacks.AlgebraicGeometry.Space.C1573.baseIdealSubmodule X.obj X.property I)).obj (op T₁) =
          (Stacks.AlgebraicGeometry.Space.C1573.baseIdealSubmodule X'.obj X'.property I).obj (op T₁) := by
    intro T₁ hT₁ Q hQ v
    have h1 := Stacks.AlgebraicGeometry.Space.C1573.pullbackIdealSubsheaf_obj_of_isAffine B (Spec (.of A)) hA π hπ _ hI Q hQ T₁ v hT₁
    have h2 := Stacks.AlgebraicGeometry.Space.C1573.chartIdeal_baseIdealSubmodule_of_isAffine (hX := X.property) I Q hQ
    have h3 := Stacks.AlgebraicGeometry.Space.C1573.chartIdeal_baseIdealSubmodule_of_isAffine (hX := X'.property) I T₁ hT₁
    refine h1.trans (Eq.trans ?_ h3.symm)
    change Ideal.map (Stacks.AlgebraicGeometry.Space.chartSectionsRestrict B (Spec (.of A)) hA X' v)
      (Ideal.map (Stacks.AlgebraicGeometry.Space.chartIdealPullbackHom B (Spec (.of A)) hA π hπ Q)
        (Stacks.AlgebraicGeometry.Space.chartIdeal B (Spec (.of A)) hA X (Stacks.AlgebraicGeometry.Space.C1573.baseIdealSubmodule X.obj X.property I) Q)) = _
    refine Stacks.Ideal.C1573.map_map_map_of_comp (Stacks.AlgebraicGeometry.Space.C1573.specBaseChartHom X.obj X.property Q) _ _
      (Stacks.AlgebraicGeometry.Space.C1573.specBaseChartHom X'.obj X'.property T₁) (fun a => ?_) I h2
    change Stacks.AlgebraicGeometry.Space.chartSectionsRestrict B (Spec (.of A)) hA X' v
      (Stacks.AlgebraicGeometry.Space.chartIdealPullbackHom B (Spec (.of A)) hA π hπ Q (Stacks.AlgebraicGeometry.Space.C1573.specBaseChartHom X.obj X.property Q a)) =
        Stacks.AlgebraicGeometry.Space.C1573.specBaseChartHom X'.obj X'.property T₁ a
    rw [Stacks.AlgebraicGeometry.Space.C1573.chartIdealPullbackHom_baseChartHom, Stacks.AlgebraicGeometry.Space.C1573.chartSectionsRestrict_baseChartHom]
  have hle : ∀ {N₁ N₂ : (SheafOfModules.unit
      ((Stacks.SheafOfModules.Tensor.ringSheaf
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B (Spec (.of A)) hA X'.obj X'.property).O))).Submodule},
      (∀ (T₁ : Stacks.AlgebraicGeometry.Space.SmallEtale B (Spec (.of A)) hA X'.obj), IsAffine (Stacks.AlgebraicGeometry.Space.chartScheme T₁) →
        ∀ (Q : Stacks.AlgebraicGeometry.Space.SmallEtale B (Spec (.of A)) hA X.obj), IsAffine (Stacks.AlgebraicGeometry.Space.chartScheme Q) →
          (T₁ ⟶ (Stacks.AlgebraicGeometry.Space.smallBaseChange B (Spec (.of A)) hA π hπ).obj Q) →
          N₁.obj (op T₁) = N₂.obj (op T₁)) → N₁ ≤ N₂ := by
    intro N₁ N₂ h U s hs
    refine N₂.isSheaf s ?_
    exact Stacks.AlgebraicGeometry.Space.C1573.mem_topology_of_affine_over_smallBaseChange B (Spec (.of A)) hA π hπ U.unop _
      fun g hT₁ Q hQ v => by
        exact (SetLike.ext_iff.1 (h _ hT₁ Q hQ v) _).1 (N₁.map_mem g.op hs)
  exact le_antisymm (hle key) (hle fun T₁ hT₁ Q hQ v => (key T₁ hT₁ Q hQ v).symm)

end AlgebraicGeometry.Space

end
