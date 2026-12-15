module

public import StacksFrontier.AlgebraicGeometry.Spaces.ReesModuleOnBaseChange
public import StacksFrontier.AlgebraicGeometry.Spaces.ProperCohomologyFiniteOverAffine

/-!
# Finiteness of the cohomology of the image module on the base change

For `f : X ⟶ h_T` proper with `T` affine Noetherian, a map `φ : R ⟶ R'` of finitely generated
`A`-algebras and a coherent `F` on `X`, the image module of
`AlgebraicGeometry.Space.algebraImageModule` on `X_R` has cohomology finite over
`Γ(h_{Spec R}, 𝒪) ≅ R`: this is [Stacks, Tag 08AS]
(`AlgebraicGeometry.Space.hasFiniteGlobalCohomologyOver_of_isProper`) for `X_R ⟶ h_{Spec R}`.
-/

namespace Stacks
@[expose] public noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite

universe u

namespace AlgebraicGeometry.Space
open scoped _root_.AlgebraicGeometry

variable (B : BigFppfSite.{u}) (S : AlgebraicGeometry.Scheme.{u}) (hS : B.Contains S)
  (T : BigFppfOver B S hS) [AlgebraicGeometry.IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
  {X : AlgebraicSpaces B S hS} (f : X ⟶ schemeSpace T)
  (R : Type u) [CommRing R] [Algebra Γ((BigFppfOver.toScheme B S hS).obj T, ⊤) R]
  [Algebra.FiniteType Γ((BigFppfOver.toScheme B S hS).obj T, ⊤) R]
  (R' : Type u) [CommRing R'] [Algebra Γ((BigFppfOver.toScheme B S hS).obj T, ⊤) R']
  [Algebra.FiniteType Γ((BigFppfOver.toScheme B S hS).obj T, ⊤) R']
  (φ : R →ₐ[Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)] R')

/-- **The cohomology of the image module is finite over `Γ(h_{Spec R}, 𝒪)`.** -/
theorem hasFiniteGlobalCohomologyOver_algebraImageModule (hZtop : B.Contains (⊤_ AlgebraicGeometry.Scheme.{u}))
    [IsNoetherianRing R] (hf : IsProper B S hS f.hom)
    (F : Modules.{u, u} B S hS X.obj X.property) (hF : IsCoherent B S hS X.obj X.property F) :
    HasFiniteGlobalCohomologyOver B S hS (algebraBaseChangeStructure B S hS T f R)
      (algebraImageModule B S hS T f R R' φ F) := by
  have : AlgebraicGeometry.IsLocallyNoetherian
      ((BigFppfOver.toScheme B S hS).obj (algebraSpectrumOver B S hS T R)) :=
    inferInstanceAs (AlgebraicGeometry.IsLocallyNoetherian (AlgebraicGeometry.Spec (.of R)))
  have hP := isProper_algebraBaseChangeStructure B S hS T f R hf
  have hN : HasEtaleLocalProperty B S hS (algebraBaseChange B S hS T f R).obj
      (fun V : AlgebraicGeometry.Scheme.{u} => AlgebraicGeometry.IsLocallyNoetherian V) :=
    isLocallyNoetherian_of_isLocallyOfFiniteType B S hS (algebraBaseChange B S hS T f R).property
      (schemeSpace (algebraSpectrumOver B S hS T R)).property _ hP.2.1.1
      (hasEtaleLocalProperty_of_representable B S hS _ _ _ (Iso.refl _) inferInstance)
  exact hasFiniteGlobalCohomologyOver_of_isProper B S hS hZtop
    (algebraBaseChangeStructure B S hS T f R) hP _
    (isCoherent_algebraImageModule B S hS T f R R' φ hN F hF)

end AlgebraicGeometry.Space

end
end Stacks
