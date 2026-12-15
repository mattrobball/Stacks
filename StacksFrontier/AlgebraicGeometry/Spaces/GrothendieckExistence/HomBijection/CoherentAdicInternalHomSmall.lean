module

public import StacksFrontier.AlgebraicGeometry.Spaces.CoherentAdicInternalHom
public import StacksFrontier.AlgebraicGeometry.Spaces.CoherentInternalHom

/-!
# The completion of the internal hom, at the module universe of the schemes

`AlgebraicGeometry.Space.smallEtaleInternalHomSmall M N` is the internal hom `𝓗om(M, N)` of two
`𝒪_F`-modules whose sections live in the universe of the schemes; its universe lift is
`AlgebraicGeometry.Space.smallEtaleInternalHom M N`. This file builds, for it, the comparison of
the inverse system `𝓗 / 𝓘 ^ n 𝓗` with the internal homs into `N / 𝓘 ^ n N`, and identifies the
inverse limit of the global sections of the latter with the morphisms of inverse systems
`(M / 𝓘 ^ n M) ⟶ (N / 𝓘 ^ n N)`, as
`StacksFrontier.AlgebraicGeometry.Spaces.CoherentAdicInternalHom` does for the universe lift.

## Main definitions

* `AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallMapRight`: postcomposition.
* `AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallAdicComparisonApp`: the comparison
  `𝓗 / 𝓘 ^ (n + 1) 𝓗 ⟶ 𝓗om(M, N / 𝓘 ^ (n + 1) N)`.
* `AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallAdicEquivOfBijective`: if the
  comparison on inverse limits is bijective on every chart, the identification of the inverse
  limit of the global sections of `𝓗 / 𝓘 ^ n 𝓗` with the morphisms of inverse systems
  `(M / 𝓘 ^ n M) ⟶ (N / 𝓘 ^ n N)`.

## Main results

* `AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallShrink_mapRight`: postcomposition on
  the sections, read in the universe lift.
-/

attribute [local instance] Stacks.AlgebraicGeometry.Space.instEssentiallySmallSmallEtaleRingedSite
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace Stacks.SheafOfModules.C1573

universe w v₁ u₁ m t

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{w})
  (N : _root_.SheafOfModules.{max m t} R) [∀ X, Small.{m} (N.val.obj X)]

/-- The restriction maps of `Stacks.SheafOfModules.sheafShrink N` are those of `N`. -/
theorem sheafShrink_map_apply {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (x : (sheafShrink.{m, t} R N).val.obj X) :
    Shrink.addEquiv ((sheafShrink.{m, t} R N).val.map f x) =
      N.val.map f (Shrink.addEquiv x) :=
  shrinkPresheaf_map_apply N.val.presheaf f x

end Stacks.SheafOfModules.C1573

namespace AlgebraicGeometry.Space.C1573

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S hS F)

/-- Postcomposition with a morphism of `𝒪_F`-modules, as a morphism of internal homs at the
module universe of the schemes. -/
def _root_.Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallMapRight (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS F hF)
    {N N' : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS F hF} (f : N ⟶ N') :
    Stacks.AlgebraicGeometry.Space.smallEtaleInternalHomSmall B S hS F hF M N ⟶ Stacks.AlgebraicGeometry.Space.smallEtaleInternalHomSmall B S hS F hF M N' :=
  (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallFunctor (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS F hF) M).map f

/-- Postcomposition with a composite is the composite of the postcompositions. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallMapRight_comp (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS F hF)
    {N N' N'' : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS F hF} (f : N ⟶ N') (g : N' ⟶ N'') :
    Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallMapRight B S hS F hF M (f ≫ g) =
      Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallMapRight B S hS F hF M f ≫
        Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallMapRight B S hS F hF M g :=
  (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallFunctor (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS F hF) M).map_comp f g

/-- The sections of the small internal hom over a chart are those of its universe lift. -/
def _root_.Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallShrink (M N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS F hF)
    (U : ((Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS F hF).C)ᵒᵖ) :
    (Stacks.AlgebraicGeometry.Space.smallEtaleInternalHomSmall B S hS F hF M N).val.obj U ≃+
      (Stacks.AlgebraicGeometry.Space.smallEtaleInternalHom B S hS F hF M N).val.obj U :=
  haveI : Small.{u} ((Stacks.AlgebraicGeometry.Space.smallEtaleInternalHom B S hS F hF M N).val.obj U) :=
    Stacks.AlgebraicGeometry.RingedSite.small_internalHomSheaf_obj (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS F hF) M N U
  Shrink.addEquiv (α := ((Stacks.AlgebraicGeometry.Space.smallEtaleInternalHom B S hS F hF M N).val.obj U))

/-- Postcomposition on the small internal hom is postcomposition on the universe lift, on the
sections over a chart. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallShrink_mapRight (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS F hF)
    {N N' : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS F hF} (f : N ⟶ N')
    (U : ((Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS F hF).C)ᵒᵖ)
    (x : (Stacks.AlgebraicGeometry.Space.smallEtaleInternalHomSmall B S hS F hF M N).val.obj U) :
    Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallShrink B S hS F hF M N' U
        ((Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallMapRight B S hS F hF M f).val.app U x) =
      (Stacks.AlgebraicGeometry.Space.smallEtaleInternalHomMapRight B S hS F hF M f).val.app U
        (Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallShrink B S hS F hF M N U x) := by
  have h := Stacks.AlgebraicGeometry.RingedSite.moduleULift_map_internalHomSheafSmallFunctor_map
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS F hF) M f
  have h2 := congrArg (fun k => (k.val.app U (ULift.up x)).down) h
  have h3 := congrArg (Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallShrink B S hS F hF M N' U) h2
  have : Small.{u} ((Stacks.AlgebraicGeometry.Space.smallEtaleInternalHom B S hS F hF M N').val.obj U) :=
    Stacks.AlgebraicGeometry.RingedSite.small_internalHomSheaf_obj (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS F hF) M N' U
  exact h3.trans (AddEquiv.apply_symm_apply
    (Shrink.addEquiv (α := ((Stacks.AlgebraicGeometry.Space.smallEtaleInternalHom B S hS F hF M N').val.obj U))) _)

/-- The identification of the sections of the small internal hom with those of its universe lift
is linear. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallShrink_smul (M N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS F hF)
    (U : ((Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS F hF).C)ᵒᵖ)
    (r : (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS F hF).O).obj.obj U)
    (x : (Stacks.AlgebraicGeometry.Space.smallEtaleInternalHomSmall B S hS F hF M N).val.obj U) :
    Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallShrink B S hS F hF M N U (r • x) =
      r • Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallShrink B S hS F hF M N U x :=
  Stacks.SheafOfModules.shrinkPresheaf_addEquiv_smul _
    (Stacks.AlgebraicGeometry.RingedSite.internalHomSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS F hF) M N).val U r x

/-- The identification of sections is compatible with restriction. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallShrink_map (M N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS F hF)
    {U V : ((Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS F hF).C)ᵒᵖ} (g : U ⟶ V)
    (x : (Stacks.AlgebraicGeometry.Space.smallEtaleInternalHomSmall B S hS F hF M N).val.obj U) :
    Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallShrink B S hS F hF M N V
        ((Stacks.AlgebraicGeometry.Space.smallEtaleInternalHomSmall B S hS F hF M N).val.map g x) =
      (Stacks.AlgebraicGeometry.Space.smallEtaleInternalHom B S hS F hF M N).val.map g
        (Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallShrink B S hS F hF M N U x) :=
  Stacks.SheafOfModules.C1573.sheafShrink_map_apply _
    (Stacks.AlgebraicGeometry.RingedSite.internalHomSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS F hF) M N) g x

/-- A power of `𝓘` which annihilates `N` annihilates the small `𝓗om(M, N)`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.C1573.smul_smallEtaleInternalHomSmall_eq_zero
    (𝓘 : (SheafOfModules.unit
      ((Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS F hF).O))).Submodule)
    (k : ℕ) (M N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS F hF)
    (hN : Stacks.AlgebraicGeometry.Space.IsPowAnnihilated B S hS F hF 𝓘 k N) (U : (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS F hF).C)
    (r : Stacks.AlgebraicGeometry.Space.chartRing B S hS F hF U) (hr : r ∈ Stacks.AlgebraicGeometry.Space.chartIdeal B S hS ⟨F, hF⟩ 𝓘 U ^ k)
    (α : (Stacks.AlgebraicGeometry.Space.smallEtaleInternalHomSmall B S hS F hF M N).val.obj (op U)) : r • α = 0 :=
  (Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallShrink B S hS F hF M N (op U)).injective <|
    (Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallShrink_smul B S hS F hF M N (op U) r α).trans <|
      (Stacks.AlgebraicGeometry.Space.smul_smallEtaleInternalHom_eq_zero B S hS F hF 𝓘 k M N hN U r hr _).trans (map_zero _).symm

/-! ### Global sections -/

/-- The global sections of the small internal hom are those of its universe lift. -/
def _root_.Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallSectionsShrink (M N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS F hF) :
    (Stacks.AlgebraicGeometry.Space.smallEtaleInternalHomSmall B S hS F hF M N).sections ≃
      (Stacks.AlgebraicGeometry.Space.smallEtaleInternalHom B S hS F hF M N).sections where
  toFun s := PresheafOfModules.sectionsMk
    (fun U => Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallShrink B S hS F hF M N U (s.val U))
    fun U V g => (Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallShrink_map B S hS F hF M N g (s.val U)).symm.trans
      (congrArg _ (PresheafOfModules.sections_property s g))
  invFun s := PresheafOfModules.sectionsMk
    (fun U => (Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallShrink B S hS F hF M N U).symm (s.val U))
    fun U V g => by
      apply (Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallShrink B S hS F hF M N V).injective
      refine (Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallShrink_map B S hS F hF M N g _).trans ?_
      refine ((congrArg _ (AddEquiv.apply_symm_apply _ _)).trans ?_).trans
        (AddEquiv.apply_symm_apply _ _).symm
      exact PresheafOfModules.sections_property s g
  left_inv s := PresheafOfModules.sections_ext _ _ fun U =>
    (Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallShrink B S hS F hF M N U).symm_apply_apply _
  right_inv s := PresheafOfModules.sections_ext _ _ fun U =>
    (Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallShrink B S hS F hF M N U).apply_symm_apply _

/-- The identification of global sections commutes with postcomposition. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallSectionsShrink_map (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS F hF)
    {N N' : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS F hF} (f : N ⟶ N')
    (s : (Stacks.AlgebraicGeometry.Space.smallEtaleInternalHomSmall B S hS F hF M N).sections) :
    Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallSectionsShrink B S hS F hF M N'
        (SheafOfModules.sectionsMap (Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallMapRight B S hS F hF M f) s) =
      SheafOfModules.sectionsMap (Stacks.AlgebraicGeometry.Space.smallEtaleInternalHomMapRight B S hS F hF M f)
        (Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallSectionsShrink B S hS F hF M N s) :=
  PresheafOfModules.sections_ext _ _ fun U =>
    Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallShrink_mapRight B S hS F hF M f U (s.val U)

/-! ### The comparison with the internal hom of the completion -/

section Comparison

variable (𝓘 : (SheafOfModules.unit
      ((Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS F hF).O))).Submodule)
    (M N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS F hF)

/-- The comparison `𝓗 / 𝓘 ^ (n + 1) 𝓗 ⟶ 𝓗om(M, N / 𝓘 ^ (n + 1) N)` at level `n`, for the small
internal hom `𝓗 = 𝓗om(M, N)`. -/
def _root_.Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallAdicComparisonApp (n : ℕ) :
    Stacks.AlgebraicGeometry.Space.smallEtaleAdicQuotient B S hS F hF 𝓘 (n + 1)
        (Stacks.AlgebraicGeometry.Space.smallEtaleInternalHomSmall B S hS F hF M N) ⟶
      Stacks.AlgebraicGeometry.Space.smallEtaleInternalHomSmall B S hS F hF M
        (Stacks.AlgebraicGeometry.Space.smallEtaleAdicQuotient B S hS F hF 𝓘 (n + 1) N) :=
  cokernel.desc _ (Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallMapRight B S hS F hF M
      (Stacks.AlgebraicGeometry.Space.smallEtaleAdicQuotientProjection B S hS F hF 𝓘 (n + 1) N))
    ((Stacks.AlgebraicGeometry.Space.idealPowerSubsheaf_ι_comp_zero_iff B S hS F hF 𝓘 (n + 1) _).mpr fun U r hr α =>
      (map_smul ((Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallMapRight B S hS F hF M
            (Stacks.AlgebraicGeometry.Space.smallEtaleAdicQuotientProjection B S hS F hF 𝓘 (n + 1) N)).val.app (op U)).hom
          r α).trans
        (Stacks.AlgebraicGeometry.Space.C1573.smul_smallEtaleInternalHomSmall_eq_zero B S hS F hF 𝓘 (n + 1) M _
          (Stacks.AlgebraicGeometry.Space.isPowAnnihilated_smallEtaleAdicQuotient B S hS F hF 𝓘 (n + 1) N) U r hr _))

/-- The projection `𝓗 ⟶ 𝓗 / 𝓘 ^ (n + 1) 𝓗` followed by the comparison is postcomposition with
the projection `N ⟶ N / 𝓘 ^ (n + 1) N`. -/
@[simp]
theorem _root_.Stacks.AlgebraicGeometry.Space.C1573.smallEtaleAdicQuotientProjection_comp_smallComparisonApp (n : ℕ) :
    Stacks.AlgebraicGeometry.Space.smallEtaleAdicQuotientProjection B S hS F hF 𝓘 (n + 1)
          (Stacks.AlgebraicGeometry.Space.smallEtaleInternalHomSmall B S hS F hF M N) ≫
        Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallAdicComparisonApp B S hS F hF 𝓘 M N n =
      Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallMapRight B S hS F hF M
        (Stacks.AlgebraicGeometry.Space.smallEtaleAdicQuotientProjection B S hS F hF 𝓘 (n + 1) N) :=
  cokernel.π_desc _ _ _

/-- The comparison is a morphism of inverse systems. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallAdicComparison_compat (n : ℕ) :
    Stacks.AlgebraicGeometry.Space.smallEtaleAdicQuotientTransition B S hS F hF 𝓘 (n + 1)
          (Stacks.AlgebraicGeometry.Space.smallEtaleInternalHomSmall B S hS F hF M N) ≫
        Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallAdicComparisonApp B S hS F hF 𝓘 M N n =
      Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallAdicComparisonApp B S hS F hF 𝓘 M N (n + 1) ≫
        Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallMapRight B S hS F hF M
          (Stacks.AlgebraicGeometry.Space.smallEtaleAdicQuotientTransition B S hS F hF 𝓘 (n + 1) N) := by
  refine (cancel_epi (Stacks.AlgebraicGeometry.Space.smallEtaleAdicQuotientProjection B S hS F hF 𝓘 (n + 1 + 1)
    (Stacks.AlgebraicGeometry.Space.smallEtaleInternalHomSmall B S hS F hF M N))).mp ?_
  rw [← Category.assoc, Stacks.AlgebraicGeometry.Space.smallEtaleAdicQuotientProjection_comp_transition,
    Stacks.AlgebraicGeometry.Space.C1573.smallEtaleAdicQuotientProjection_comp_smallComparisonApp, ← Category.assoc,
    Stacks.AlgebraicGeometry.Space.C1573.smallEtaleAdicQuotientProjection_comp_smallComparisonApp,
    ← Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallMapRight_comp, Stacks.AlgebraicGeometry.Space.smallEtaleAdicQuotientProjection_comp_transition]

/-- The inverse limits of the global sections of the small internal homs into the ideal-power
quotients and of their universe lifts agree. -/
def _root_.Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallAdicSectionsShrink :
    Stacks.AlgebraicGeometry.Space.adicSections B S hS F hF
        (fun n => Stacks.AlgebraicGeometry.Space.smallEtaleInternalHomSmall B S hS F hF M
          (Stacks.AlgebraicGeometry.Space.smallEtaleAdicQuotient B S hS F hF 𝓘 (n + 1) N))
        (fun n => Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallMapRight B S hS F hF M
          (Stacks.AlgebraicGeometry.Space.smallEtaleAdicQuotientTransition B S hS F hF 𝓘 (n + 1) N)) ≃
      Stacks.AlgebraicGeometry.Space.adicSections B S hS F hF
        (fun n => Stacks.AlgebraicGeometry.Space.smallEtaleInternalHom B S hS F hF M
          (Stacks.AlgebraicGeometry.Space.smallEtaleAdicQuotient B S hS F hF 𝓘 (n + 1) N))
        (fun n => Stacks.AlgebraicGeometry.Space.smallEtaleInternalHomMapRight B S hS F hF M
          (Stacks.AlgebraicGeometry.Space.smallEtaleAdicQuotientTransition B S hS F hF 𝓘 (n + 1) N)) where
  toFun s := ⟨fun n => Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallSectionsShrink B S hS F hF M _ (s.val n),
    fun n => by
      rw [← Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallSectionsShrink_map, s.property n]⟩
  invFun s := ⟨fun n => (Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallSectionsShrink B S hS F hF M _).symm (s.val n),
    fun n => by
      apply (Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallSectionsShrink B S hS F hF M _).injective
      rw [Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallSectionsShrink_map, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, s.property n]⟩
  left_inv s := Subtype.ext (funext fun n => Equiv.symm_apply_apply _ _)
  right_inv s := Subtype.ext (funext fun n => Equiv.apply_symm_apply _ _)

/-- If the comparison on inverse limits is bijective on every chart, the inverse limit of the
global sections of `𝓗 / 𝓘 ^ n 𝓗`, for `𝓗` the internal hom `𝓗om(M, N)` at the module universe of
the schemes, is the set of morphisms of inverse systems `(M / 𝓘 ^ n M) ⟶ (N / 𝓘 ^ n N)`. -/
def _root_.Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallAdicEquivOfBijective
    (h : ∀ U, Function.Bijective (Stacks.AlgebraicGeometry.Space.adicSectionsMapAt B S hS F hF
      (fun n => Stacks.AlgebraicGeometry.Space.smallEtaleAdicQuotient B S hS F hF 𝓘 (n + 1)
        (Stacks.AlgebraicGeometry.Space.smallEtaleInternalHomSmall B S hS F hF M N))
      (fun n => Stacks.AlgebraicGeometry.Space.smallEtaleInternalHomSmall B S hS F hF M
        (Stacks.AlgebraicGeometry.Space.smallEtaleAdicQuotient B S hS F hF 𝓘 (n + 1) N))
      (fun n => Stacks.AlgebraicGeometry.Space.smallEtaleAdicQuotientTransition B S hS F hF 𝓘 (n + 1)
        (Stacks.AlgebraicGeometry.Space.smallEtaleInternalHomSmall B S hS F hF M N))
      (fun n => Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallMapRight B S hS F hF M
        (Stacks.AlgebraicGeometry.Space.smallEtaleAdicQuotientTransition B S hS F hF 𝓘 (n + 1) N))
      (Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallAdicComparisonApp B S hS F hF 𝓘 M N)
      (Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallAdicComparison_compat B S hS F hF 𝓘 M N) U)) :
    Stacks.AlgebraicGeometry.Space.adicSections B S hS F hF
        (fun n => Stacks.AlgebraicGeometry.Space.smallEtaleAdicQuotient B S hS F hF 𝓘 (n + 1)
          (Stacks.AlgebraicGeometry.Space.smallEtaleInternalHomSmall B S hS F hF M N))
        (fun n => Stacks.AlgebraicGeometry.Space.smallEtaleAdicQuotientTransition B S hS F hF 𝓘 (n + 1)
          (Stacks.AlgebraicGeometry.Space.smallEtaleInternalHomSmall B S hS F hF M N)) ≃
      (Stacks.AlgebraicGeometry.Space.smallEtaleAdicQuotientSystem B S hS F hF 𝓘 M ⟶
        Stacks.AlgebraicGeometry.Space.smallEtaleAdicQuotientSystem B S hS F hF 𝓘 N) :=
  (((Equiv.ofBijective _ (Stacks.AlgebraicGeometry.Space.bijective_adicSectionsMap_of_bijective_adicSectionsMapAt
        B S hS F hF _ _ _ _ _
        (Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallAdicComparison_compat B S hS F hF 𝓘 M N) h)).trans
      (Stacks.AlgebraicGeometry.Space.C1573.smallEtaleInternalHomSmallAdicSectionsShrink B S hS F hF 𝓘 M N)).trans
    (Equiv.ofBijective _
        (Stacks.AlgebraicGeometry.Space.bijective_smallEtaleInternalHomAdicSection B S hS F hF 𝓘 M N)).symm).trans
    (Stacks.AlgebraicGeometry.Space.systemHomEquiv B S hS F hF _ _ _ _).symm

end Comparison

end AlgebraicGeometry.Space.C1573

end
