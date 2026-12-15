module

public import StacksFrontier.AlgebraicGeometry.Spaces.RelativeProjTwistDescent.PointPsi
public import StacksFrontier.AlgebraicGeometry.Spaces.RelativeProjTwistDescent.PsiKernelDictionary

/-!
# The chart dictionary of Stacks 085L at the atlas

Let `P = Proj_X(𝒜)` with `π : P ⟶ X`, let `i : Z ⟶ P` be a closed immersion and let
`ψ : π^*𝒜_n ⟶ 𝒪_P(n)` be the map of Stacks 084D, characterised by its inverse image along the
atlas `P_U ⟶ P` over an atlas `u : U ⟶ X`.  At a Zariski open `W` of `U`, a local section `a` of
`(u^*𝒜)_n` lies in the graded ideal of Stacks 0801 of the closed subscheme `Z ×_X U` of
`Proj_U(u^*𝒜)` exactly when the canonical map `𝒜_n ⟶ π_*i_*i^*𝒪_P(n)` kills the reading of `a` on
the étale chart `W ⟶ U ⟶ X`.

## Main definitions

* `AlgebraicGeometry.Space.C1359Bridge.psiKernelMap`: the canonical map `𝒜_n ⟶ π_*i_*i^*𝒪_P(n)`
  attached to `ψ`.

## Main results

* `AlgebraicGeometry.Space.C1359Bridge.squareComparison_inv_comp_map_comp_eq_of_chartPullbackIso`:
  the chart property of `ψ`, decomposed through the square comparison.
* `AlgebraicGeometry.Space.C1359Bridge.psiKernelMap_etalePointReading_eq_zero_iff`: the canonical
  map on the reading of a section is the adjoint of `ψ ≫ η_i` on its 03LW-reading.
* `AlgebraicGeometry.Space.C1359Bridge.mem_twistKerGradedIdeal_iff_psiKernelMap`: **the chart
  dictionary at the atlas**.

## Implementation notes

The steps are stated through the regular functions `valAppSection`, `smallPieceRead`,
`modulesHomSection` and the predicate `pullbackSectionVanishes`, and the base of the relative Proj
of the chart is spelled over the scheme of the situation (`toRelativeProjOver`): the same sections
in the spellings produced by the different steps are then compared argument by argument. The
membership in the graded ideal is passed between its two spellings by
`mem_qcohGradedIdeal_piece_iff_of_eq`, which compares the two ideals and the two sections, not the
submodules of sections they cut out. The pieces of the re-presented algebra in `psiKernelMap` and
its readings carry the ring sheaf spelled over the situation, as the atlas lemmas do (the local
notation `𝒜ₛ`).

## References

* [Stacks Project, Tag 085L](https://stacks.math.columbia.edu/tag/085L)
* [Stacks Project, Tag 0801](https://stacks.math.columbia.edu/tag/0801)
* [Stacks Project, Tag 084D](https://stacks.math.columbia.edu/tag/084D)
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Space.C1359Bridge

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- A section of the target of a morphism of sheaves of modules, as a regular function of the
morphism, the object and the section. -/
def _root_.Stacks.AlgebraicGeometry.Space.C1359Bridge.valAppSection {C : Type*} [Category C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    {M N : SheafOfModules.{u} R} (φ : M ⟶ N) (V : Cᵒᵖ) (x : M.val.obj V) : N.val.obj V :=
  φ.val.app V x

/-- A section of a homogeneous piece, read through the comparison with the re-presented piece, as a
regular function of the section. -/
def _root_.Stacks.AlgebraicGeometry.Space.C1359Bridge.smallPieceRead {C : Type*} [Category C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} (A : Stacks.SheafOfModules.GradedAlgebra.{u, u} R) (n : ℤ) (V : Cᵒᵖ)
    (y : (A.smallPiece n).val.obj V) : (A.piece n).val.obj V :=
  Stacks.SheafOfModules.GradedAlgebra.smallPieceEquiv A n V y

/-- The vanishing of the pullback of a local section along a morphism of schemes, as a regular
predicate of its data. -/
def _root_.Stacks.AlgebraicGeometry.Space.C1359Bridge.pullbackSectionVanishes {X Y : Scheme.{u}} (f : Y ⟶ X) (F : X.Modules) (U : X.Opens)
    (V : Y.Opens) (h : V ≤ f ⁻¹ᵁ U) (a : F.val.obj (op U)) : Prop :=
  Stacks.AlgebraicGeometry.Scheme.Modules.pullbackSection f F U V h a = 0

/-- The component at an open of a morphism of modules on a scheme, as a regular function. -/
def _root_.Stacks.AlgebraicGeometry.Space.C1359Bridge.modulesHomSection {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N) (V : X.Opens)
    (y : M.val.obj (op V)) : N.val.obj (op V) :=
  φ.val.app (op V) y

section GradedIdealMembership

open Stacks.AlgebraicGeometry.RelativeProjBridge Stacks.AlgebraicGeometry.RelativeProjGradedIdeal

/-- Membership of a local section in a homogeneous piece of a graded ideal, transported along an
equality of the ideals and an equality of the sections. Applied to two spellings of one
membership with `rfl` proofs, it compares the two ideals and the two sections directly, instead
of the submodules of sections they cut out. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.C1359Bridge.mem_qcohGradedIdeal_piece_iff_of_eq {Y : Scheme.{u}} {A : SheafGradedAlgebra Y}
    {I J : QcohGradedIdeal A} (h : I = J) {n : ℤ} {W : Y.Opens} {a b : Γ(A.piece n, W)}
    (hab : a = b) :
    a ∈ (I.piece n).toSubmodule.obj (op W) ↔ b ∈ (J.piece n).toSubmodule.obj (op W) := by
  subst h hab
  rfl

end GradedIdealMembership

section SchemeGeneric

open Stacks.AlgebraicGeometry.RelativeProj Stacks.AlgebraicGeometry.RelativeProjBridge
open Stacks.AlgebraicGeometry.RelativeProjGradedIdeal
open Stacks.AlgebraicGeometry (Tag07ZGTwist.twistAlgebra GluedTwistAlgebra.twistDataOfGradedAlgebra)

variable {Y P : Scheme.{u}} (A : SheafGradedAlgebra Y) (ι : P ⟶ (relativeProj A).scheme)

/-- `AlgebraicGeometry.Space.C1359Bridge.mem_twistKerGradedIdeal_iff_pullbackAdjointPsi`, with the
vanishing written through `AlgebraicGeometry.Space.C1359Bridge.pullbackSectionVanishes`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.C1359Bridge.mem_twistKerGradedIdeal_iff_pullbackSectionVanishes {Z : Scheme.{u}} (j : Z ⟶ P)
    [AlgebraicGeometry.IsClosedImmersion (j ≫ ι)]
    [AlgebraicGeometry.QuasiCompact (relativeProj A).toBase] (p : P ⟶ Y)
    (hp : p = ι ≫ (relativeProj A).toBase) (n : ℕ) (W : Y.Opens)
    (hV' : ι ⁻¹ᵁ ((relativeProj A).toBase ⁻¹ᵁ W) ≤ p ⁻¹ᵁ W) (a : Γ(A.piece (n : ℤ), W)) :
    a ∈ ((twistKerGradedIdeal A (GluedTwistAlgebra.twistDataOfGradedAlgebra A) (j ≫ ι)).piece
        (n : ℤ)).toSubmodule.obj (op W) ↔
      Stacks.AlgebraicGeometry.Space.C1359Bridge.pullbackSectionVanishes j
        ((Scheme.Modules.pullback ι).obj ((Tag07ZGTwist.twistAlgebra A).piece (n : ℤ)))
        (ι ⁻¹ᵁ ((relativeProj A).toBase ⁻¹ᵁ W)) (j ⁻¹ᵁ (ι ⁻¹ᵁ ((relativeProj A).toBase ⁻¹ᵁ W)))
        le_rfl (Stacks.AlgebraicGeometry.Space.C1359Bridge.modulesHomSection (Stacks.AlgebraicGeometry.Space.pullbackAdjointPsi A ι p hp n)
          (ι ⁻¹ᵁ ((relativeProj A).toBase ⁻¹ᵁ W))
          (Stacks.AlgebraicGeometry.Scheme.Modules.pullbackSection p (A.piece (n : ℤ)) W _ hV' a)) :=
  Stacks.AlgebraicGeometry.Space.C1359Bridge.mem_twistKerGradedIdeal_iff_pullbackAdjointPsi A ι j p hp n W hV' a

end SchemeGeneric

section Points

attribute [local irreducible] CategoryTheory.yoneda

variable {X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} {P : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {π : P ⟶ X.obj}
  (d : Stacks.AlgebraicGeometry.Space.RelativeProjPoints B S hS π) {U₀ : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (u₀ : yoneda.obj U₀ ⟶ X.obj)
  (hP : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S hS P)
  (A : Stacks.SheafOfModules.GradedAlgebra.{u, u} (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X))
  (hA : ∀ n, (Stacks.SheafOfModules.IsQuasicoherentOnSite (A.piece n)))

variable {c : (⟨yoneda.obj (d.fibre U₀ u₀), Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS _⟩ :
    Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) ⟶ ⟨P, hP⟩}
  (hsq : IsPullback c (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS (d.fibreHom U₀ u₀))
    (ObjectProperty.homMk π : (⟨P, hP⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) ⟶ X) (Stacks.AlgebraicGeometry.Space.pointHom u₀))
  (comm : c ≫ (ObjectProperty.homMk π : (⟨P, hP⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) ⟶ X) =
    Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS (d.fibreHom U₀ u₀) ≫ Stacks.AlgebraicGeometry.Space.pointHom u₀)

/-- The identification `c^*(π^*𝒜_n) ≅ (π_U^*(u^*𝒜)_n)^a` along `c : U ×_X P ⟶ P` over a scheme
point `u : U ⟶ X` (`AlgebraicGeometry.Space.pointChainPullbackIso`), read with `u^*𝒜_n` as an
inverse image, is the square comparison followed by the inverse image of the Zariski reading and
of an attached module. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.C1359Bridge.pointChainPullbackIso_eq_squareComparison (n : ℤ) :
    (Stacks.AlgebraicGeometry.Space.pointChainPullbackIso (ObjectProperty.homMk π : (⟨P, hP⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) ⟶ X) A hA
        c (d.fibreHom U₀ u₀) u₀ comm n :
      (Stacks.AlgebraicGeometry.Space.modulePullback B S hS c).obj ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS
          (ObjectProperty.homMk π : (⟨P, hP⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) ⟶ X)).obj (A.piece n)) ≅
        ((Stacks.AlgebraicGeometry.Space.representedQuasicoherentSchemeEquivalence B S hS (d.fibre U₀ u₀)).functor.obj
          (Stacks.AlgebraicGeometry.Space.quasicoherentPullbackObj B S hS (d.fibreHom U₀ u₀)
            (Stacks.AlgebraicGeometry.Space.zariskiReadingQcoh U₀ ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.pointHom u₀)).obj (A.piece n))
              (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS
                (Stacks.AlgebraicGeometry.Space.pointHom u₀) _ (hA n))))).obj) =
      (Stacks.AlgebraicGeometry.Space.modulePullbackSquareComparison
        (ObjectProperty.homMk π : (⟨P, hP⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) ⟶ X)
        (Stacks.AlgebraicGeometry.Space.pointHom u₀) (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS (d.fibreHom U₀ u₀)) c comm).app (A.piece n) ≪≫
    (Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS (d.fibreHom U₀ u₀))).mapIso
        (Stacks.AlgebraicGeometry.Space.zariskiReadingQuasicoherentIso U₀
          ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.pointHom u₀)).obj (A.piece n))
          (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS
          (Stacks.AlgebraicGeometry.Space.pointHom u₀) _ (hA n))) ≪≫
      Stacks.AlgebraicGeometry.Space.modulePullbackRepresentedQuasicoherentIso B S hS (d.fibreHom U₀ u₀)
          (Stacks.AlgebraicGeometry.Space.zariskiReadingQcoh U₀ ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.pointHom u₀)).obj (A.piece n))
        (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS
          (Stacks.AlgebraicGeometry.Space.pointHom u₀) _ (hA n))) := by
  refine Eq.trans ?_ (congrArg (· ≪≫ _) (Stacks.AlgebraicGeometry.Space.C1359Bridge.squareComparison_app_eq
    (ObjectProperty.homMk π : (⟨P, hP⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) ⟶ X)
    (Stacks.AlgebraicGeometry.Space.pointHom u₀) (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS (d.fibreHom U₀ u₀)) c comm (A.piece n))).symm
  refine Eq.trans ?_ (Iso.trans_assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (_ ≪≫ ·) (Iso.trans_assoc _ _ _)).symm
  rfl

/-- The paste of the chart property through an isomorphism equation. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.C1359Bridge.paste_chartIso {C : Type*} [Category C] {X₀ X₁ X₃ X₄ X₅ : C}
    (e₁ : X₁ ≅ X₀) (R : X₀ ≅ X₃) (c : X₁ ≅ X₃) (hc : c = e₁ ≪≫ R)
    (ψ : X₁ ⟶ X₄) (χh : X₄ ⟶ X₅) (E : X₃ ⟶ X₅) (hψ : ψ ≫ χh = c.hom ≫ E) :
    e₁.inv ≫ ψ ≫ χh = R.hom ≫ E := by
  subst hc
  rw [hψ]
  simp

/-- **The chart property of `ψ` in decomposed form**, along `c : U ×_X P ⟶ P` over a scheme point
`u : U ⟶ X`: if `c^*ψ` read through `χ : c^*𝒦 ≅ M₂^a` is the identification
`AlgebraicGeometry.Space.pointChainPullbackIso` followed by the module attached to `Ψ`, then the
square comparison followed by `c^*ψ` and `χ` is the inverse image of the Zariski reading and of an
attached module followed by the module attached to `Ψ`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.C1359Bridge.squareComparison_inv_comp_map_comp_eq_of_pointChainPullbackIso (n : ℤ)
    {K : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS P hP}
    (M₂ : (SheafOfModules.isQuasicoherent ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj
      (d.fibre U₀ u₀)).ringCatSheaf).FullSubcategory)
    (χ : (Stacks.AlgebraicGeometry.Space.modulePullback B S hS c).obj K ≅
      ((Stacks.AlgebraicGeometry.Space.representedQuasicoherentSchemeEquivalence B S hS (d.fibre U₀ u₀)).functor.obj
        M₂).obj)
    (Ψ : Stacks.AlgebraicGeometry.Space.quasicoherentPullbackObj B S hS (d.fibreHom U₀ u₀)
      (Stacks.AlgebraicGeometry.Space.zariskiReadingQcoh U₀ ((Stacks.AlgebraicGeometry.Space.etalePointAlgebra A U₀ u₀).piece n)
        (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_etalePointAlgebra_piece A hA u₀ n)) ⟶ M₂)
    (ψ : (Stacks.AlgebraicGeometry.Space.modulePullback B S hS
      (ObjectProperty.homMk π : (⟨P, hP⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) ⟶ X)).obj (A.piece n) ⟶ K)
    (hψ : (Stacks.AlgebraicGeometry.Space.modulePullback B S hS c).map ψ ≫ χ.hom =
      (Stacks.AlgebraicGeometry.Space.pointChainPullbackIso (ObjectProperty.homMk π : (⟨P, hP⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) ⟶ X) A
        hA c (d.fibreHom U₀ u₀) u₀ comm n).hom ≫
        ((Stacks.AlgebraicGeometry.Space.representedQuasicoherentSchemeEquivalence B S hS
          (d.fibre U₀ u₀)).functor.map Ψ).hom) :
    (Stacks.AlgebraicGeometry.Space.modulePullbackSquareComparison
        (ObjectProperty.homMk π : (⟨P, hP⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) ⟶ X)
        (Stacks.AlgebraicGeometry.Space.pointHom u₀) (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS (d.fibreHom U₀ u₀)) c comm).inv.app
        (A.piece n) ≫ (Stacks.AlgebraicGeometry.Space.modulePullback B S hS c).map ψ ≫ χ.hom =
      (Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS (d.fibreHom U₀ u₀))).map
        (Stacks.AlgebraicGeometry.Space.zariskiReadingQuasicoherentIso U₀
          ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.pointHom u₀)).obj (A.piece n))
          (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS
          (Stacks.AlgebraicGeometry.Space.pointHom u₀) _ (hA n))).hom ≫
      (Stacks.AlgebraicGeometry.Space.modulePullbackRepresentedQuasicoherentIso B S hS (d.fibreHom U₀ u₀)
          (Stacks.AlgebraicGeometry.Space.zariskiReadingQcoh U₀ ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.pointHom u₀)).obj (A.piece n))
        (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS
          (Stacks.AlgebraicGeometry.Space.pointHom u₀) _ (hA n)))).hom ≫
        ((Stacks.AlgebraicGeometry.Space.representedQuasicoherentSchemeEquivalence B S hS
          (d.fibre U₀ u₀)).functor.map Ψ).hom :=
  Stacks.AlgebraicGeometry.Space.C1359Bridge.paste_chartIso _ _ _ (Stacks.AlgebraicGeometry.Space.C1359Bridge.pointChainPullbackIso_eq_squareComparison d u₀ hP A hA comm n) _ _ _ hψ

include hsq in
/-- `AlgebraicGeometry.Space.C1359Bridge.homEquiv_comp_unit_val_app_etalePointChart_eq_zero_iff`,
with the 03LW-reading written through `AlgebraicGeometry.Space.C1359Bridge.valAppSection`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.C1359Bridge.homEquiv_comp_unit_val_app_etalePointChart_eq_zero_iff_valAppSection
    (hc : Stacks.AlgebraicGeometry.Space.IsEtale B S hS c.hom)
    (n : ℤ)
    {K : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS P hP}
    (M₂ : (SheafOfModules.isQuasicoherent ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj
      (d.fibre U₀ u₀)).ringCatSheaf).FullSubcategory)
    (χ : (Stacks.AlgebraicGeometry.Space.modulePullback B S hS c).obj K ≅
      ((Stacks.AlgebraicGeometry.Space.representedQuasicoherentSchemeEquivalence B S hS (d.fibre U₀ u₀)).functor.obj
        M₂).obj)
    (Ψ : Stacks.AlgebraicGeometry.Space.quasicoherentPullbackObj B S hS (d.fibreHom U₀ u₀)
      (Stacks.AlgebraicGeometry.Space.zariskiReadingQcoh U₀ ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.pointHom u₀)).obj (A.piece n))
        (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS
          (Stacks.AlgebraicGeometry.Space.pointHom u₀) _ (hA n))) ⟶ M₂)
    (ψ : (Stacks.AlgebraicGeometry.Space.modulePullback B S hS
      (ObjectProperty.homMk π : (⟨P, hP⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) ⟶ X)).obj (A.piece n) ⟶ K)
    (hψ : (Stacks.AlgebraicGeometry.Space.modulePullbackSquareComparison
        (ObjectProperty.homMk π : (⟨P, hP⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) ⟶ X)
        (Stacks.AlgebraicGeometry.Space.pointHom u₀) (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS (d.fibreHom U₀ u₀)) c
        comm).inv.app (A.piece n) ≫ (Stacks.AlgebraicGeometry.Space.modulePullback B S hS c).map ψ ≫ χ.hom =
      (Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS (d.fibreHom U₀ u₀))).map
        (Stacks.AlgebraicGeometry.Space.zariskiReadingQuasicoherentIso U₀
          ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.pointHom u₀)).obj (A.piece n))
          (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS
          (Stacks.AlgebraicGeometry.Space.pointHom u₀) _ (hA n))).hom ≫
      (Stacks.AlgebraicGeometry.Space.modulePullbackRepresentedQuasicoherentIso B S hS (d.fibreHom U₀ u₀)
          (Stacks.AlgebraicGeometry.Space.zariskiReadingQcoh U₀ ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.pointHom u₀)).obj (A.piece n))
        (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS
          (Stacks.AlgebraicGeometry.Space.pointHom u₀) _ (hA n)))).hom ≫
        ((Stacks.AlgebraicGeometry.Space.representedQuasicoherentSchemeEquivalence B S hS
          (d.fibre U₀ u₀)).functor.map Ψ).hom)
    {Z : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (i : Z ⟶ ⟨P, hP⟩) {T'' : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
    (cZ : (⟨yoneda.obj T'', Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T''⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) ⟶ Z)
    (τZ : T'' ⟶ d.fibre U₀ u₀)
    (sqZ : IsPullback cZ (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS τZ) i c)
    (hg : Stacks.AlgebraicGeometry.Space.IsEtale B S hS (Stacks.AlgebraicGeometry.Space.pointHom u₀).hom)
    (W : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U₀).Opens)
    (V : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj (d.fibre U₀ u₀)).Opens)
    (hV : V = (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (d.fibreHom U₀ u₀) ⁻¹ᵁ W)
    (hV' : V ≤ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (d.fibreHom U₀ u₀) ⁻¹ᵁ W)
    (V'' : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T'').Opens)
    (hV'' : V'' = (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map τZ ⁻¹ᵁ V)
    (hV''' : V'' ≤ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map τZ ⁻¹ᵁ V)
    (x : ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.pointHom u₀)).obj (A.piece n)).val.obj
      (op ((Stacks.AlgebraicGeometry.Space.selfOpensFunctor B S hS U₀).obj W))) :
    ((Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction B S hS
        (ObjectProperty.homMk π : (⟨P, hP⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) ⟶ X)).homEquiv _ _
        (ψ ≫ (Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction B S hS i).unit.app K)).val.app
        (op ((Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS (Stacks.AlgebraicGeometry.Space.pointHom u₀) hg).obj
          ((Stacks.AlgebraicGeometry.Space.selfOpensFunctor B S hS U₀).obj W)))
        (Stacks.AlgebraicGeometry.Space.C1359Bridge.valAppSection ((Stacks.AlgebraicGeometry.Space.modulePullbackIsoEtaleModulePullback B S hS (Stacks.AlgebraicGeometry.Space.pointHom u₀)
          hg).app (A.piece n)).hom (op ((Stacks.AlgebraicGeometry.Space.selfOpensFunctor B S hS U₀).obj W)) x) = 0 ↔
      Stacks.AlgebraicGeometry.Space.C1359Bridge.pullbackSectionVanishes ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map τZ) M₂.obj V V'' hV'''
        (Stacks.AlgebraicGeometry.Space.C1359Bridge.modulesHomSection Ψ.hom V
          (Stacks.AlgebraicGeometry.Scheme.Modules.pullbackSection
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (d.fibreHom U₀ u₀))
            ((SheafOfModules.pushforward.{u} (Stacks.AlgebraicGeometry.Space.selfOpensStructureMap B S hS U₀)).obj
              ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.pointHom u₀)).obj (A.piece n))) W V hV' x)) := by
  rw [Stacks.AlgebraicGeometry.Space.C1359Bridge.valAppSection]
  exact Stacks.AlgebraicGeometry.Space.C1359Bridge.homEquiv_comp_unit_val_app_etalePointChart_eq_zero_iff d u₀ hP A hA hsq comm hc n M₂ χ Ψ ψ
    hψ i cZ τZ sqZ hg W V hV hV' V'' hV'' hV''' x

end Points

section PointsAtlas

attribute [local irreducible] CategoryTheory.yoneda

variable {X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} {P : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {π : P ⟶ X.obj}
  (d : Stacks.AlgebraicGeometry.Space.RelativeProjPoints B S hS π) (Px : Stacks.AlgebraicGeometry.Space.Presentation B S hS X.obj X.property)
  (hP : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S hS P)
  (A : Stacks.SheafOfModules.GradedAlgebra.{u, u} (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X))
  (hA : ∀ n, (Stacks.SheafOfModules.IsQuasicoherentOnSite (A.piece n)))

/-- **The chart property of `ψ` in decomposed form.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.C1359Bridge.squareComparison_inv_comp_map_comp_eq_of_chartPullbackIso (n : ℤ)
    {K : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS P hP}
    (M₂ : (SheafOfModules.isQuasicoherent ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj
      (d.fibre Px.U Px.toSpace)).ringCatSheaf).FullSubcategory)
    (χ : (Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.presentationAtlas (d.spacePresentation Px hP))).obj K ≅
      ((Stacks.AlgebraicGeometry.Space.representedQuasicoherentSchemeEquivalence B S hS (d.fibre Px.U Px.toSpace)).functor.obj
        M₂).obj)
    (Ψ : Stacks.AlgebraicGeometry.Space.quasicoherentPullbackObj B S hS (d.fibreHom Px.U Px.toSpace)
      (Stacks.AlgebraicGeometry.Space.presentationPointPieceQcoh Px A hA n) ⟶ M₂)
    (ψ : (Stacks.AlgebraicGeometry.Space.modulePullback B S hS
      (ObjectProperty.homMk π : (⟨P, hP⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) ⟶ X)).obj (A.piece n) ⟶ K)
    (hψ : (Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.presentationAtlas (d.spacePresentation Px hP))).map ψ ≫
        χ.hom = (d.chartPullbackIso Px hP A hA n).hom ≫
        ((Stacks.AlgebraicGeometry.Space.representedQuasicoherentSchemeEquivalence B S hS
          (d.fibre Px.U Px.toSpace)).functor.map Ψ).hom) :
    (Stacks.AlgebraicGeometry.Space.modulePullbackSquareComparison
        (ObjectProperty.homMk π : (⟨P, hP⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) ⟶ X)
        (Stacks.AlgebraicGeometry.Space.pointHom Px.toSpace) (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS (d.fibreHom Px.U Px.toSpace))
        (Stacks.AlgebraicGeometry.Space.C1359Bridge.presentationFibreAtlas d Px hP)
        (d.presentationAtlas_comp_homMk Px hP)).inv.app (A.piece n) ≫
      (Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.C1359Bridge.presentationFibreAtlas d Px hP)).map ψ ≫ χ.hom =
      (Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS (d.fibreHom Px.U Px.toSpace))).map
        (Stacks.AlgebraicGeometry.Space.zariskiReadingQuasicoherentIso Px.U
          ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.pointHom Px.toSpace)).obj (A.piece n))
          (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS
          (Stacks.AlgebraicGeometry.Space.pointHom Px.toSpace) _ (hA n))).hom ≫
      (Stacks.AlgebraicGeometry.Space.modulePullbackRepresentedQuasicoherentIso B S hS (d.fibreHom Px.U Px.toSpace)
          (Stacks.AlgebraicGeometry.Space.zariskiReadingQcoh Px.U ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.pointHom Px.toSpace)).obj (A.piece n))
        (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS
          (Stacks.AlgebraicGeometry.Space.pointHom Px.toSpace) _ (hA n)))).hom ≫
        ((Stacks.AlgebraicGeometry.Space.representedQuasicoherentSchemeEquivalence B S hS
          (d.fibre Px.U Px.toSpace)).functor.map Ψ).hom := by
  have h0 : (d.chartPullbackIso Px hP A hA n :
      (Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.C1359Bridge.presentationFibreAtlas d Px hP)).obj
          ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS
            (ObjectProperty.homMk π : (⟨P, hP⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) ⟶ X)).obj (A.piece n)) ≅
        ((Stacks.AlgebraicGeometry.Space.representedQuasicoherentSchemeEquivalence B S hS (d.fibre Px.U Px.toSpace)).functor.obj
          (Stacks.AlgebraicGeometry.Space.quasicoherentPullbackObj B S hS (d.fibreHom Px.U Px.toSpace)
            (Stacks.AlgebraicGeometry.Space.zariskiReadingQcoh Px.U ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.pointHom Px.toSpace)).obj (A.piece n))
              (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS
                (Stacks.AlgebraicGeometry.Space.pointHom Px.toSpace) _ (hA n))))).obj) =
      Stacks.AlgebraicGeometry.Space.pointChainPullbackIso (ObjectProperty.homMk π : (⟨P, hP⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) ⟶ X) A hA
        (Stacks.AlgebraicGeometry.Space.C1359Bridge.presentationFibreAtlas d Px hP) (d.fibreHom Px.U Px.toSpace) Px.toSpace
        (d.presentationAtlas_comp_homMk Px hP) n := rfl
  have h1 := h0.trans (Stacks.AlgebraicGeometry.Space.C1359Bridge.pointChainPullbackIso_eq_squareComparison d Px.toSpace hP A hA
    (c := Stacks.AlgebraicGeometry.Space.C1359Bridge.presentationFibreAtlas d Px hP) (d.presentationAtlas_comp_homMk Px hP) n)
  exact Stacks.AlgebraicGeometry.Space.C1359Bridge.paste_chartIso _ _ _ h1 _ _ _ hψ


end PointsAtlas

section Situation1

variable (s : Stacks.AlgebraicGeometry.Space.RelativeProjSituation.{u, u})
  (Px : Stacks.AlgebraicGeometry.Space.Presentation s.site s.base s.containsBase s.space.obj s.space.property)
  {Z : Stacks.AlgebraicGeometry.AlgebraicSpaces s.site s.base s.containsBase} (i : Z ⟶ s.Proj)

/- The homogeneous pieces of `s.shrink.algebra`, with the ring sheaf spelled over `s` itself as in
`homEquiv_comp_unit_val_app_etalePointChart_eq_zero_iff_valAppSection` at `s`. The two spellings
of the ring sheaf agree, but the kernel meets them inside applied maps and evaluates the maps. -/
local notation "𝒜ₛ" => Stacks.SheafOfModules.GradedAlgebra.piece
  (R := Stacks.AlgebraicGeometry.Space.structureRingSheaf s.site s.base s.containsBase s.space) s.shrink.algebra

/-- **The canonical map `𝒜_n ⟶ π_*i_*i^*𝒪_P(n)`** attached to `ψ : π^*𝒜_n ⟶ 𝒪_P(n)`. -/
def _root_.Stacks.AlgebraicGeometry.Space.C1359Bridge.psiKernelMap (n : ℕ) (ψ : (s.psiSourceQcoh (n : ℤ)).obj ⟶ (s.twistModule Px (n : ℤ)).obj) :=
  (s.smallAlgebraPieceIso (n : ℤ)).inv ≫
    (Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction s.site s.base s.containsBase
      (ObjectProperty.homMk s.relativeProjπ :
          (⟨s.relativeProjFunctor, s.isAlgebraicSpace_relativeProjFunctor⟩ :
      Stacks.AlgebraicGeometry.AlgebraicSpaces s.site s.base s.containsBase) ⟶ s.space)).homEquiv
      (𝒜ₛ (n : ℤ)) _
      (ψ ≫ (Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction s.site s.base s.containsBase (Y :=
          (⟨s.relativeProjFunctor, s.isAlgebraicSpace_relativeProjFunctor⟩ :
      Stacks.AlgebraicGeometry.AlgebraicSpaces s.site s.base s.containsBase)) i).unit.app
        (s.twistModule Px (n : ℤ)).obj)

local notation "MK" => Stacks.AlgebraicGeometry.Space.RelativeProjSituation.mk s.site s.base s.containsBase s.space s.algebra
  s.mul_comm s.negative_isZero s.isQuasicoherent s.sections_hasCardinalLT

/-- The reading of a section on a chart, through the comparison of Stacks 03LW. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.C1359Bridge.etalePointReading_eq_smallPieceRead {T₀ : Stacks.AlgebraicGeometry.BigFppfOver s.site s.base s.containsBase}
    (t₀ : yoneda.obj T₀ ⟶ s.space.obj)
    (hf : Stacks.AlgebraicGeometry.Space.IsEtale s.site s.base s.containsBase (Stacks.AlgebraicGeometry.Space.pointHom (X := s.space) t₀).hom)
    (n : ℤ) (W : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme s.site s.base s.containsBase).obj T₀).Opens)
    (a : Γ((s.relativeProjPoints.algebra T₀ t₀).piece n, W)) :
    s.etalePointReading t₀ hf n W a =
      Stacks.AlgebraicGeometry.Space.C1359Bridge.smallPieceRead s.algebra n (op ((MK).etalePointChart t₀ hf W))
        (Stacks.AlgebraicGeometry.Space.C1359Bridge.valAppSection ((MK).etalePointIso t₀ hf n).hom
          (op ((Stacks.AlgebraicGeometry.Space.selfOpensFunctor s.site s.base s.containsBase T₀).obj W))
          ((MK).etalePointSectionsUnfold t₀ n W a)) :=
  (Stacks.AlgebraicGeometry.Space.C1359Bridge.etalePointReading_eq_mk s t₀ hf n W a).trans
    (Stacks.AlgebraicGeometry.Space.RelativeProjSituation.etalePointSectionsEquiv_apply s.mul_comm s.negative_isZero
      s.isQuasicoherent s.sections_hasCardinalLT t₀ hf n W a)

/-- The canonical map on a section of the re-presented algebra read in `𝒜`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.C1359Bridge.psiKernelMap_val_app_smallPieceRead (n : ℕ)
    (ψ : (s.psiSourceQcoh (n : ℤ)).obj ⟶ (s.twistModule Px (n : ℤ)).obj)
    (V : (Stacks.AlgebraicGeometry.Space.SmallEtale s.site s.base s.containsBase s.space.obj)ᵒᵖ)
    (y : (s.algebra.smallPiece (n : ℤ)).val.obj V) :
    (Stacks.AlgebraicGeometry.Space.C1359Bridge.psiKernelMap s Px i n ψ).val.app V (Stacks.AlgebraicGeometry.Space.C1359Bridge.smallPieceRead s.algebra (n : ℤ) V y) =
      ((Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction s.site s.base s.containsBase
      (ObjectProperty.homMk s.relativeProjπ :
          (⟨s.relativeProjFunctor, s.isAlgebraicSpace_relativeProjFunctor⟩ :
      Stacks.AlgebraicGeometry.AlgebraicSpaces s.site s.base s.containsBase) ⟶ s.space)).homEquiv
      (𝒜ₛ (n : ℤ)) _
      (ψ ≫ (Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction s.site s.base s.containsBase (Y :=
          (⟨s.relativeProjFunctor, s.isAlgebraicSpace_relativeProjFunctor⟩ :
      Stacks.AlgebraicGeometry.AlgebraicSpaces s.site s.base s.containsBase)) i).unit.app
        (s.twistModule Px (n : ℤ)).obj)).val.app V y :=
  congrArg (fun z => ((Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction s.site s.base s.containsBase
      (ObjectProperty.homMk s.relativeProjπ :
          (⟨s.relativeProjFunctor, s.isAlgebraicSpace_relativeProjFunctor⟩ :
      Stacks.AlgebraicGeometry.AlgebraicSpaces s.site s.base s.containsBase) ⟶ s.space)).homEquiv
      (𝒜ₛ (n : ℤ)) _
      (ψ ≫ (Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction s.site s.base s.containsBase (Y :=
          (⟨s.relativeProjFunctor, s.isAlgebraicSpace_relativeProjFunctor⟩ :
      Stacks.AlgebraicGeometry.AlgebraicSpaces s.site s.base s.containsBase)) i).unit.app
        (s.twistModule Px (n : ℤ)).obj)).val.app V z)
    (Stacks.AlgebraicGeometry.Space.C1359Bridge.smallAlgebraPieceIso_inv_smallPieceEquiv s (n : ℤ) V y)

/-- **The canonical map on the reading of a section of `u^*𝒜_n` on a chart `W ⟶ U ⟶ X`** is
the adjoint of `ψ ≫ η_i` on the 03LW-reading of the section. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.C1359Bridge.psiKernelMap_etalePointReading_eq_zero_iff (n : ℕ)
    (ψ : (s.psiSourceQcoh (n : ℤ)).obj ⟶ (s.twistModule Px (n : ℤ)).obj)
    {T₀ : Stacks.AlgebraicGeometry.BigFppfOver s.site s.base s.containsBase} (t₀ : yoneda.obj T₀ ⟶ s.space.obj)
    (hf : Stacks.AlgebraicGeometry.Space.IsEtale s.site s.base s.containsBase (Stacks.AlgebraicGeometry.Space.pointHom (X := s.space) t₀).hom)
    (W : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme s.site s.base s.containsBase).obj T₀).Opens)
    (a : Γ((s.relativeProjPoints.algebra T₀ t₀).piece (n : ℤ), W)) :
    (Stacks.AlgebraicGeometry.Space.C1359Bridge.psiKernelMap s Px i n ψ).val.app (op (s.etalePointChart t₀ hf W))
        (s.etalePointReading t₀ hf (n : ℤ) W a) = 0 ↔
      ((Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction s.site s.base s.containsBase
      (ObjectProperty.homMk s.relativeProjπ :
          (⟨s.relativeProjFunctor, s.isAlgebraicSpace_relativeProjFunctor⟩ :
      Stacks.AlgebraicGeometry.AlgebraicSpaces s.site s.base s.containsBase) ⟶ s.space)).homEquiv
      (𝒜ₛ (n : ℤ)) _
      (ψ ≫ (Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction s.site s.base s.containsBase (Y :=
          (⟨s.relativeProjFunctor, s.isAlgebraicSpace_relativeProjFunctor⟩ :
      Stacks.AlgebraicGeometry.AlgebraicSpaces s.site s.base s.containsBase)) i).unit.app
        (s.twistModule Px (n : ℤ)).obj)).val.app (op
            ((Stacks.AlgebraicGeometry.Space.smallEtalePostcomp s.site s.base s.containsBase (Stacks.AlgebraicGeometry.Space.pointHom (X := s.space) t₀)
        hf).obj ((Stacks.AlgebraicGeometry.Space.selfOpensFunctor s.site s.base s.containsBase T₀).obj W))) (Stacks.AlgebraicGeometry.Space.C1359Bridge.valAppSection
            ((Stacks.AlgebraicGeometry.Space.modulePullbackIsoEtaleModulePullback s.site s.base s.containsBase
            (Stacks.AlgebraicGeometry.Space.pointHom (X := s.space) t₀) hf).app (𝒜ₛ (n : ℤ))).hom
          (op ((Stacks.AlgebraicGeometry.Space.selfOpensFunctor s.site s.base s.containsBase T₀).obj W))
          (s.etalePointSectionsUnfold t₀ (n : ℤ) W a)) = 0 := by
  rw [Stacks.AlgebraicGeometry.Space.C1359Bridge.etalePointReading_eq_smallPieceRead]
  exact Iff.of_eq (congrArg (· = 0) (Stacks.AlgebraicGeometry.Space.C1359Bridge.psiKernelMap_val_app_smallPieceRead s Px i n ψ _ _))

end Situation1

section Situation2

attribute [local irreducible] CategoryTheory.yoneda

variable (s : Stacks.AlgebraicGeometry.Space.RelativeProjSituation.{u, u})
  (Px : Stacks.AlgebraicGeometry.Space.Presentation s.site s.base s.containsBase s.space.obj s.space.property)
  {Z : Stacks.AlgebraicGeometry.AlgebraicSpaces s.site s.base s.containsBase} (i : Z ⟶ s.Proj)
  (hi : Stacks.AlgebraicGeometry.Space.IsClosedImmersion s.site s.base s.containsBase i.hom)

/-- The identification `V ×_X P = Proj_V(v^*𝒜)` on schemes, with its target spelled over the scheme
of `V` of the situation. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.C1359Bridge.toRelativeProjOver (V : Stacks.AlgebraicGeometry.BigFppfOver s.site s.base s.containsBase)
    (v : yoneda.obj V ⟶ s.space.obj) :
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme s.site s.base s.containsBase).obj (s.relativeProjPoints.fibre V v) ⟶
      (Stacks.AlgebraicGeometry.RelativeProj.relativeProj
        (S := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme s.site s.base s.containsBase).obj V)
        (s.shrink.pointAlgebra V v)).scheme :=
  s.toRelativeProj V v

/-- Tag 01NR's `ψ` on the scheme of `V ×_X P`, in adjoint form, along
`AlgebraicGeometry.Space.C1359Bridge.toRelativeProjOver`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.C1359Bridge.chartAdjointPsiOver (V : Stacks.AlgebraicGeometry.BigFppfOver s.site s.base s.containsBase)
    (v : yoneda.obj V ⟶ s.space.obj) (n : ℕ) :=
  Stacks.AlgebraicGeometry.Space.pullbackAdjointPsi (Y := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme s.site s.base s.containsBase).obj V)
    (X := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme s.site s.base s.containsBase).obj (s.relativeProjPoints.fibre V v))
    (s.shrink.pointAlgebra V v) (Stacks.AlgebraicGeometry.Space.C1359Bridge.toRelativeProjOver s V v)
    ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme s.site s.base s.containsBase).map (s.relativeProjPoints.fibreHom V v))
    (s.toScheme_map_fibreHom V v) n

/-- **The chart dictionary for the kernel of `𝒜_n ⟶ π_*i_*i^*𝒪_P(n)` (Stacks 085L).**  At the
atlas `u : U ⟶ X`, a local section `a` of `(u^*𝒜)_n` over a Zariski open `W` lies in the graded
ideal of Tag 0801 of the closed subscheme `Z ×_X U ⊆ Proj_U(u^*𝒜)` exactly when the canonical
map attached to `ψ` kills the reading of `a` on the chart `W ⟶ U ⟶ X`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.C1359Bridge.mem_twistKerGradedIdeal_iff_psiKernelMap
    [AlgebraicGeometry.QuasiCompact (Stacks.AlgebraicGeometry.RelativeProj.relativeProj
      (s.relativeProjPoints.algebra Px.U Px.toSpace)).toBase] (n : ℕ)
    (ψ : (s.psiSourceQcoh (n : ℤ)).obj ⟶ (s.twistModule Px (n : ℤ)).obj)
    (hψ : (Stacks.AlgebraicGeometry.Space.modulePullback s.site s.base s.containsBase (Stacks.AlgebraicGeometry.Space.presentationAtlas
        (s.relativeProjPoints.spacePresentation Px s.isAlgebraicSpace_relativeProjFunctor))).map
        ψ ≫ (s.twistModuleChartIso Px (n : ℤ)).hom = s.psiChartHomOfAdjoint Px n)
    (hf : Stacks.AlgebraicGeometry.Space.IsEtale s.site s.base s.containsBase (Stacks.AlgebraicGeometry.Space.pointHom (X := s.space) Px.toSpace).hom)
    (W : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme s.site s.base s.containsBase).obj Px.U).Opens)
    (a : Γ((s.relativeProjPoints.algebra Px.U Px.toSpace).piece (n : ℤ), W)) :
    a ∈ ((Stacks.AlgebraicGeometry.RelativeProjGradedIdeal.twistKerGradedIdeal
        (s.relativeProjPoints.algebra Px.U Px.toSpace)
        (Stacks.AlgebraicGeometry.GluedTwistAlgebra.twistDataOfGradedAlgebra _)
        (Stacks.AlgebraicGeometry.Space.RelativeProjSituation.chartClosedSubscheme i hi Px.U Px.toSpace)).piece
          (n : ℤ)).toSubmodule.obj (op W) ↔
      (Stacks.AlgebraicGeometry.Space.C1359Bridge.psiKernelMap s Px i n ψ).val.app (op (s.etalePointChart Px.toSpace hf W))
        (s.etalePointReading Px.toSpace hf (n : ℤ) W a) = 0 := by
  have hψ' := Stacks.AlgebraicGeometry.Space.C1359Bridge.squareComparison_inv_comp_map_comp_eq_of_chartPullbackIso s.relativeProjPoints Px
    s.isAlgebraicSpace_relativeProjFunctor s.shrink.algebra s.shrink.isQuasicoherent (n : ℤ)
    (⟨(Scheme.Modules.pullback (Stacks.AlgebraicGeometry.Space.C1359Bridge.toRelativeProjOver s Px.U Px.toSpace)).obj
      ((Stacks.AlgebraicGeometry.Tag07ZGTwist.twistAlgebra
        (s.shrink.pointAlgebra Px.U Px.toSpace)).piece (n : ℤ)),
      (s.twistPieceQcoh Px.U Px.toSpace (n : ℤ)).property⟩ :
      (SheafOfModules.isQuasicoherent ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme s.site s.base s.containsBase).obj
        (s.relativeProjPoints.fibre Px.U Px.toSpace)).ringCatSheaf).FullSubcategory)
    (s.twistModuleChartIso Px (n : ℤ))
    (ObjectProperty.homMk (Stacks.AlgebraicGeometry.Space.C1359Bridge.chartAdjointPsiOver s Px.U Px.toSpace n)) ψ hψ
  have hV' : (Stacks.AlgebraicGeometry.Space.C1359Bridge.toRelativeProjOver s Px.U Px.toSpace) ⁻¹ᵁ
      ((Stacks.AlgebraicGeometry.RelativeProj.relativeProj
        (S := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme s.site s.base s.containsBase).obj Px.U)
        (s.shrink.pointAlgebra Px.U Px.toSpace)).toBase ⁻¹ᵁ W) ≤
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme s.site s.base s.containsBase).map
        (s.relativeProjPoints.fibreHom Px.U Px.toSpace) ⁻¹ᵁ W := by
    rw [s.toScheme_map_fibreHom Px.U Px.toSpace]; exact le_rfl
  have hch := Stacks.AlgebraicGeometry.Space.C1359Bridge.homEquiv_comp_unit_val_app_etalePointChart_eq_zero_iff_valAppSection
    s.relativeProjPoints Px.toSpace
    s.isAlgebraicSpace_relativeProjFunctor s.shrink.algebra s.shrink.isQuasicoherent
    (Stacks.AlgebraicGeometry.Space.C1359Bridge.isPullback_presentationFibreAtlas s.relativeProjPoints Px
      s.isAlgebraicSpace_relativeProjFunctor)
    (s.relativeProjPoints.presentationAtlas_comp_homMk Px s.isAlgebraicSpace_relativeProjFunctor)
    (Stacks.AlgebraicGeometry.Space.presentationAtlas_isEtale _) (n : ℤ) _
    (s.twistModuleChartIso Px (n : ℤ))
    (ObjectProperty.homMk (Stacks.AlgebraicGeometry.Space.C1359Bridge.chartAdjointPsiOver s Px.U Px.toSpace n)) ψ hψ' i _
    ((Stacks.AlgebraicGeometry.Space.closedSubspaceOfIsClosedImmersion s.site s.base s.containsBase i hi).property.2.rep.snd
      (s.relativeProjPoints.fibreToSpace Px.U Px.toSpace))
    (Stacks.AlgebraicGeometry.Space.C1359Bridge.isPullback_closedSubspaceChart s Px i hi) hf W
    _ (by rw [s.toScheme_map_fibreHom Px.U Px.toSpace]; rfl) hV' _ rfl le_rfl
    (s.etalePointSectionsUnfold Px.toSpace (n : ℤ) W a)
  have : AlgebraicGeometry.IsClosedImmersion
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme s.site s.base s.containsBase).map
          ((Stacks.AlgebraicGeometry.Space.closedSubspaceOfIsClosedImmersion _ _ _ i hi).property.2.rep.snd
            (s.relativeProjPoints.fibreToSpace Px.U Px.toSpace)) ≫
                (Stacks.AlgebraicGeometry.Space.C1359Bridge.toRelativeProjOver s Px.U Px.toSpace)) :=
    Stacks.AlgebraicGeometry.Space.RelativeProjSituation.isClosedImmersion_chartClosedSubscheme i hi Px.U Px.toSpace
  have : AlgebraicGeometry.QuasiCompact (Stacks.AlgebraicGeometry.RelativeProj.relativeProj
      (s.shrink.pointAlgebra Px.U Px.toSpace)).toBase := by assumption
  have h1 := Stacks.AlgebraicGeometry.Space.C1359Bridge.mem_twistKerGradedIdeal_iff_pullbackSectionVanishes
    (Y := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme s.site s.base s.containsBase).obj Px.U)
    (P := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme s.site s.base s.containsBase).obj
      (s.relativeProjPoints.fibre Px.U Px.toSpace)) (s.shrink.pointAlgebra Px.U Px.toSpace)
    (Stacks.AlgebraicGeometry.Space.C1359Bridge.toRelativeProjOver s Px.U Px.toSpace)
    ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme s.site s.base s.containsBase).map
          ((Stacks.AlgebraicGeometry.Space.closedSubspaceOfIsClosedImmersion _ _ _ i hi).property.2.rep.snd
            (s.relativeProjPoints.fibreToSpace Px.U Px.toSpace)))
    ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme s.site s.base s.containsBase).map
      (s.relativeProjPoints.fibreHom Px.U Px.toSpace)) (s.toScheme_map_fibreHom Px.U Px.toSpace) n W
    hV' (s.etalePointSectionsUnfold Px.toSpace (n : ℤ) W a)
  refine (Stacks.AlgebraicGeometry.Space.C1359Bridge.mem_qcohGradedIdeal_piece_iff_of_eq ?_ ?_).trans (h1.trans (hch.symm.trans
    (Stacks.AlgebraicGeometry.Space.C1359Bridge.psiKernelMap_etalePointReading_eq_zero_iff s Px i n ψ Px.toSpace hf W a).symm))
  · rfl
  · rfl

end Situation2

end AlgebraicGeometry.Space.C1359Bridge

end
