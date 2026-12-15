module

public import StacksFrontier.AlgebraicGeometry.Spaces.AffineChartDiagramCofinal
public import StacksFrontier.AlgebraicGeometry.Spaces.ChartDiagramBaseChangeComparison
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.BivariantCanonical
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.ChowCohomologyAlgebra
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.ChowGroupCanonicalIsoTransport
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.EffectiveCartierPullback
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.GysinChowGroupMapOfSection
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.GysinDivisorKeyFormulaCarrier
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.GysinFlatPullbackSquareCanonical
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.GysinMemberRuleComparison
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.GysinProperPushforwardCompatibility
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.GysinProperPushforwardGenericPoints
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.ProperPushforwardFirstChernCapCanonical
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.ProperPushforwardSectionDivisorDimensionDrop
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.RefinedGysinCommutativity
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.RefinedGysinProperPushforward
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.ZeroSchemePreimageModulePullback
public import StacksFrontier.AlgebraicGeometry.Spaces.ChowLemma.Basic
public import StacksFrontier.AlgebraicGeometry.Spaces.MeromorphicSectionGlobalPullbackLinear
public import StacksFrontier.AlgebraicGeometry.Spaces.MeromorphicSectionGlobalPullbackValue
public import StacksFrontier.AlgebraicGeometry.Spaces.MeromorphicSectionOfGlobalSection
public import StacksFrontier.AlgebraicGeometry.Spaces.MeromorphicSectionSheafModuleMap
public import StacksFrontier.AlgebraicGeometry.Spaces.ModulePullbackGlobalSection
public import StacksFrontier.AlgebraicGeometry.Spaces.ModulePullbackSectionChartValue

/-!
# The cap operation of the Gysin bivariant class (Stacks 0ERP)

A part of `StacksFrontier.AlgebraicGeometry.Spaces.Chow.GysinBivariantClass`: the vanishing locus
`Z(f^*s) = f^{-1}(Z(s))` of a pulled-back section (Stacks 0ER3), the projection formula for the
restricted-section rules (Stacks 0ER5, after `i_*`), and the cap operation
`AlgebraicGeometry.Space.gysinBivariantCap` of the class of Stacks 0ERP on a test space.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TensorProduct

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] Stacks.AlgebraicGeometry.Space.chartMeromorphicAlgebra
attribute [local instance] Stacks.AlgebraicGeometry.Space.pointTopology

/-! ### The vanishing locus of a pulled-back section -/

section Vanishing

variable (D : Stacks.AlgebraicGeometry.Space.BaseSpaceDimensionSituation.{u})
    {X X' : (Stacks.AlgebraicGeometry.BigFppfOver D.site D.base D.base_mem)ᵒᵖ ⥤ Type u}
    (p : X ⟶ D.space) (hp : D.IsGood p) (L : Stacks.AlgebraicGeometry.Space.Modules.{u, u} D.site D.base D.base_mem X hp.1)
    (σ : L.sections) (hL : Stacks.AlgebraicGeometry.Space.IsInvertibleSheaf D p hp L)
    (p' : X' ⟶ D.space) (hp' : D.IsGood p')
    (q : (⟨X', hp'.1⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces D.site D.base D.base_mem) ⟶ ⟨X, hp.1⟩)

include hL in
/-- **Stacks 0ER3: `Z(f^*s) = f^{-1}(Z(s))`.**  The vanishing locus of the pulled-back section
of Stacks 0ER3 is, as a subfunctor, the inverse image of the vanishing locus of `s`: the
underlying subfunctors of `AlgebraicGeometry.Space.pullbackDivisor_eq_vanishingLocus`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.vanishingLocus_pullbackGlobalSection :
    (Stacks.AlgebraicGeometry.Space.vanishingLocus D p' hp' (Stacks.AlgebraicGeometry.Space.pullbackSheaf D p hp p' hp' q L)
        (Stacks.AlgebraicGeometry.Space.pullbackGlobalSection D p hp p' hp' q L σ)).val =
      (Stacks.AlgebraicGeometry.Space.vanishingLocus D p hp L σ).val.preimage q.hom :=
  (congrArg Subtype.val (Stacks.AlgebraicGeometry.Space.pullbackDivisor_eq_vanishingLocus D p hp p' hp' q L σ hL)).symm

end Vanishing

/-! ### Changing clause (1)(b) of the Gysin rule by principal divisors -/

section RuleChange

variable (D : Stacks.AlgebraicGeometry.Space.BaseSpaceDimensionSituation.{u})
    {X : (Stacks.AlgebraicGeometry.BigFppfOver D.site D.base D.base_mem)ᵒᵖ ⥤ Type u}
    (p : X ⟶ D.space) (hp : D.IsGood p) (L : Stacks.AlgebraicGeometry.Space.Modules.{u, u} D.site D.base D.base_mem X hp.1)
    (σ : L.sections) (hL : Stacks.AlgebraicGeometry.Space.IsInvertibleSheaf D p hp L) (k : ℤ)

end RuleChange

/-! ### Stacks 0EQS on a component, for any regular section of `ℒ|_W` -/

section PulledDivisor

variable (D : Stacks.AlgebraicGeometry.Space.BaseSpaceDimensionSituation.{u})
    {X Y : (Stacks.AlgebraicGeometry.BigFppfOver D.site D.base D.base_mem)ᵒᵖ ⥤ Type u}
    {sX : X ⟶ D.space} (hX : D.IsGood sX) {sY : Y ⟶ D.space} (hY : D.IsGood sY)
    (q : (⟨X, hX.1⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces D.site D.base D.base_mem) ⟶ ⟨Y, hY.1⟩)
    (L : Stacks.AlgebraicGeometry.Space.Modules.{u, u} D.site D.base D.base_mem Y hY.1)
    (hL : Stacks.AlgebraicGeometry.Space.IsInvertibleModule (⟨Y, hY.1⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces D.site D.base D.base_mem) L)
    (W : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace D.site D.base D.base_mem X)
    (g : W.subspace.toFunctor ⟶ (Stacks.AlgebraicGeometry.Space.chernImage D hX hY q W).subspace.toFunctor)
    (hg : g ≫ (Stacks.AlgebraicGeometry.Space.chernImage D hX hY q W).subspace.ι = W.subspace.ι ≫ q.hom) (k : ℤ)
    (hqB : q.hom ≫ sY = sX) (hq : Stacks.AlgebraicGeometry.Space.IsProper D.site D.base D.base_mem q.hom)
    (τ : Stacks.AlgebraicGeometry.Space.MeromorphicSection.{u, u} D.site D.base D.base_mem
      (Stacks.AlgebraicGeometry.Space.chernImage D hX hY q W).subspace.toFunctor (Stacks.AlgebraicGeometry.Space.chernImage D hX hY q W).isClosedSubspace.1
      (Stacks.AlgebraicGeometry.Space.chernImageModule D hX hY q L W))
    (hτ : Stacks.AlgebraicGeometry.Space.IsRegularMeromorphicSection.{u, u} D.site D.base D.base_mem
      (Stacks.AlgebraicGeometry.Space.chernImage D hX hY q W).subspace.toFunctor (Stacks.AlgebraicGeometry.Space.chernImage D hX hY q W).isClosedSubspace.1
      (Stacks.AlgebraicGeometry.Space.chernImageModule D hX hY q L W) τ)

end PulledDivisor

/-! ### The projection formula for the restricted-section rules (Stacks 0ER5, after `i_*`) -/

section Projection

variable (D : Stacks.AlgebraicGeometry.Space.BaseSpaceDimensionSituation.{u})
    {X X' : (Stacks.AlgebraicGeometry.BigFppfOver D.site D.base D.base_mem)ᵒᵖ ⥤ Type u}
    (p : X ⟶ D.space) (hp : D.IsGood p) (L : Stacks.AlgebraicGeometry.Space.Modules.{u, u} D.site D.base D.base_mem X hp.1)
    (σ : L.sections) (hL : Stacks.AlgebraicGeometry.Space.IsInvertibleSheaf D p hp L)
    (p' : X' ⟶ D.space) (hp' : D.IsGood p')
    (q : (⟨X', hp'.1⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces D.site D.base D.base_mem) ⟶ ⟨X, hp.1⟩)
    (hqB : q.hom ≫ p = p') (hq : Stacks.AlgebraicGeometry.Space.IsProper D.site D.base D.base_mem q.hom) (k : ℤ)

include hqB in
theorem _root_.Stacks.AlgebraicGeometry.Space.vanishingLocusHom_comp_structure
    (g : (Stacks.AlgebraicGeometry.Space.vanishingLocus D p' hp' (Stacks.AlgebraicGeometry.Space.pullbackSheaf D p hp p' hp' q L)
      (Stacks.AlgebraicGeometry.Space.pullbackGlobalSection D p hp p' hp' q L σ)).val.toFunctor ⟶ (Stacks.AlgebraicGeometry.Space.vanishingLocus D p hp L
        σ).val.toFunctor) (hg : g ≫ (Stacks.AlgebraicGeometry.Space.vanishingLocus D p hp L σ).val.ι = (Stacks.AlgebraicGeometry.Space.vanishingLocus D p' hp'
          (Stacks.AlgebraicGeometry.Space.pullbackSheaf D p hp p' hp' q L)
      (Stacks.AlgebraicGeometry.Space.pullbackGlobalSection D p hp p' hp' q L σ)).val.ι ≫ q.hom) :
    g ≫ (Stacks.AlgebraicGeometry.Space.vanishingLocus D p hp L σ).val.ι ≫ p = (Stacks.AlgebraicGeometry.Space.vanishingLocus D p' hp'
        (Stacks.AlgebraicGeometry.Space.pullbackSheaf D p hp p' hp'
      q L)
      (Stacks.AlgebraicGeometry.Space.pullbackGlobalSection D p hp p' hp' q L σ)).val.ι ≫ p' := by
  rw [← Category.assoc, hg, Category.assoc, hqB]

include hq in
/-- The morphism `g : E' ⟶ E` of the square of Stacks 0ER3 over a proper `f` is proper. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isProper_vanishingLocusHom
    (g : (Stacks.AlgebraicGeometry.Space.vanishingLocus D p' hp' (Stacks.AlgebraicGeometry.Space.pullbackSheaf D p hp p' hp' q L)
      (Stacks.AlgebraicGeometry.Space.pullbackGlobalSection D p hp p' hp' q L σ)).val.toFunctor ⟶ (Stacks.AlgebraicGeometry.Space.vanishingLocus D p hp L
        σ).val.toFunctor) (hg : g ≫ (Stacks.AlgebraicGeometry.Space.vanishingLocus D p hp L σ).val.ι = (Stacks.AlgebraicGeometry.Space.vanishingLocus D p' hp'
          (Stacks.AlgebraicGeometry.Space.pullbackSheaf D p hp p' hp' q L)
      (Stacks.AlgebraicGeometry.Space.pullbackGlobalSection D p hp p' hp' q L σ)).val.ι ≫ q.hom) :
    Stacks.AlgebraicGeometry.Space.IsProper D.site D.base D.base_mem g := by
  have hE := Stacks.AlgebraicGeometry.Space.isGood_vanishingLocus D p hp L σ
  have hE' := Stacks.AlgebraicGeometry.Space.isGood_vanishingLocus D p' hp' (Stacks.AlgebraicGeometry.Space.pullbackSheaf D p hp p' hp' q L)
    (Stacks.AlgebraicGeometry.Space.pullbackGlobalSection D p hp p' hp' q L σ)
  refine Stacks.AlgebraicGeometry.Space.isProper_of_comp_of_isSeparated D.site D.base D.base_mem hE'.1 hE.1 hp.1 g (Stacks.AlgebraicGeometry.Space.vanishingLocus
    D p hp L σ).val.ι ?_
    (Stacks.AlgebraicGeometry.Space.isSeparated_of_isClosedImmersion D.site D.base D.base_mem _
        (Stacks.AlgebraicGeometry.Space.vanishingLocus D p hp L σ).property.2)
  rw [hg]
  exact Stacks.AlgebraicGeometry.Space.isProper_comp D.site D.base D.base_mem hE'.1 hp'.1 hp.1 _ _
    (Stacks.AlgebraicGeometry.Space.isProper_of_isClosedImmersion D.site D.base D.base_mem hE'.1 hp'.1 _ (Stacks.AlgebraicGeometry.Space.vanishingLocus D p' hp'
      (Stacks.AlgebraicGeometry.Space.pullbackSheaf D p hp p' hp' q L)
      (Stacks.AlgebraicGeometry.Space.pullbackGlobalSection D p hp p' hp' q L σ)).property.2) hq

include hL hqB hq in
/-- **Stacks 0ER5 over the constructed Chow groups, at any map `g : E' ⟶ E` over `f`.**  In
Situation 0EDT let `f : X' ⟶ X` be proper between good spaces, `(ℒ, σ, i : E → X)` a triple as in
Stacks 0ER1 and `(f^*ℒ, f^*σ, i' : E' → X')` its pullback (Stacks 0ER3).  For every `g : E' ⟶ E`
with `g ≫ i = i' ≫ f` and every `α' ∈ Z_{k+1}(X')`, `i^* f_* α' = g_* (i')^* α'` in `CH_k(E)`.
The inclusion `i` is a monomorphism, so `g` is the projection
`AlgebraicGeometry.Space.pullbackVanishingLocusProjection`, and this is Stacks 0ER5,
`AlgebraicGeometry.Space.chowClassCanonical_sectionGysin_properPushforward_eq`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chowClassCanonical_gysinCycleMap_properCyclePushforward
    (g : (Stacks.AlgebraicGeometry.Space.vanishingLocus D p' hp' (Stacks.AlgebraicGeometry.Space.pullbackSheaf D p hp p' hp' q L)
      (Stacks.AlgebraicGeometry.Space.pullbackGlobalSection D p hp p' hp' q L σ)).val.toFunctor ⟶ (Stacks.AlgebraicGeometry.Space.vanishingLocus D p hp L
        σ).val.toFunctor) (hg : g ≫ (Stacks.AlgebraicGeometry.Space.vanishingLocus D p hp L σ).val.ι = (Stacks.AlgebraicGeometry.Space.vanishingLocus D p' hp'
          (Stacks.AlgebraicGeometry.Space.pullbackSheaf D p hp p' hp' q L)
      (Stacks.AlgebraicGeometry.Space.pullbackGlobalSection D p hp p' hp' q L σ)).val.ι ≫ q.hom)
    (α' : Stacks.AlgebraicGeometry.Space.CycleGroup D p' (k + 1)) :
    Stacks.AlgebraicGeometry.Space.chowClassCanonical.{u + 1} D ((Stacks.AlgebraicGeometry.Space.vanishingLocus D p hp L σ).val.ι ≫ p) (Stacks.AlgebraicGeometry.Space.isGood_vanishingLocus D p
      hp L σ) k
        (Stacks.AlgebraicGeometry.Space.gysinCycleMap D p (Stacks.AlgebraicGeometry.Space.vanishingLocus D p hp L σ) (Stacks.AlgebraicGeometry.Space.isGood_vanishingLocus D p hp L σ) k
          (Stacks.AlgebraicGeometry.Space.sectionGysinRule D p hp L σ k hL)
          (Stacks.AlgebraicGeometry.Space.properCyclePushforward D p' hp' p hp hqB hq.2.1.2 (k + 1) α')) =
      Stacks.AlgebraicGeometry.Space.chowClassCanonical.{u + 1} D ((Stacks.AlgebraicGeometry.Space.vanishingLocus D p hp L σ).val.ι ≫
          p) (Stacks.AlgebraicGeometry.Space.isGood_vanishingLocus D p
        hp L σ) k
        (Stacks.AlgebraicGeometry.Space.properCyclePushforward D ((Stacks.AlgebraicGeometry.Space.vanishingLocus D p' hp' (Stacks.AlgebraicGeometry.Space.pullbackSheaf D p hp p' hp' q L)
      (Stacks.AlgebraicGeometry.Space.pullbackGlobalSection D p hp p' hp' q L σ)).val.ι ≫ p') (Stacks.AlgebraicGeometry.Space.isGood_vanishingLocus D p' hp' _ _)
        ((Stacks.AlgebraicGeometry.Space.vanishingLocus D p hp L σ).val.ι ≫ p)
          (Stacks.AlgebraicGeometry.Space.isGood_vanishingLocus D p hp L σ)
          (Stacks.AlgebraicGeometry.Space.vanishingLocusHom_comp_structure D p hp L σ p' hp' q hqB g hg)
          (Stacks.AlgebraicGeometry.Space.isProper_vanishingLocusHom D p hp L σ p' hp' q hq g hg).2.1.2 k
          (Stacks.AlgebraicGeometry.Space.gysinCycleMap D p' (Stacks.AlgebraicGeometry.Space.vanishingLocus D p' hp' (Stacks.AlgebraicGeometry.Space.pullbackSheaf D p hp p' hp' q L)
      (Stacks.AlgebraicGeometry.Space.pullbackGlobalSection D p hp p' hp' q L σ)) (Stacks.AlgebraicGeometry.Space.isGood_vanishingLocus D p' hp' _ _) k
            (Stacks.AlgebraicGeometry.Space.sectionGysinRule D p' hp' _ (Stacks.AlgebraicGeometry.Space.pullbackGlobalSection D p hp p' hp' q L σ) k
              (Stacks.AlgebraicGeometry.Space.isInvertibleSheaf_pullbackSheaf D p hp p' hp' q L hL)) α')) := by
  have he : g = Stacks.AlgebraicGeometry.Space.pullbackVanishingLocusProjection D p hp p' hp' q L σ hL :=
    (cancel_mono (Stacks.AlgebraicGeometry.Space.vanishingLocus D p hp L σ).val.ι).1
      (hg.trans (Stacks.AlgebraicGeometry.Space.pullbackVanishingLocusProjection_comm D p hp p' hp' q L σ hL).symm)
  subst he
  exact Stacks.AlgebraicGeometry.Space.chowClassCanonical_sectionGysin_properPushforward_eq D p hp p' hp' q hqB hq L σ hL k α'

end Projection

/-! ### The cap operation of the Gysin bivariant class (Stacks 0ERP) -/

section Cap

variable (D : Stacks.AlgebraicGeometry.Space.BaseSpaceDimensionSituation.{u})

/-- An equality of subfunctors identifies their inclusions. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.eqToHom_comp_ι_of_eq {F : (Stacks.AlgebraicGeometry.BigFppfOver D.site D.base D.base_mem)ᵒᵖ ⥤ Type u}
    {A B : Subfunctor F} (h : A = B) :
    eqToHom (congrArg Subfunctor.toFunctor h) ≫ B.ι = A.ι := by
  subst h
  exact Category.id_comp _

/-- The class of a cycle transported along an equality of degrees. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.chowGroupCanonicalDegreeCongr_chowClassCanonical {Y : D.Ambient} (sY : Y ⟶ D.space)
    (hY : D.IsGood sY) {k l : ℤ} (h : k = l) (α : Stacks.AlgebraicGeometry.Space.CycleGroup D sY k) :
    Stacks.AlgebraicGeometry.Space.chowGroupCanonicalDegreeCongr D sY hY h (Stacks.AlgebraicGeometry.Space.chowClassCanonical.{u + 1} D sY hY k α) =
      Stacks.AlgebraicGeometry.Space.chowClassCanonical.{u + 1} D sY hY l (h ▸ α) := by
  subst h
  rfl

variable {X X' : D.Ambient} (p : X ⟶ D.space) (hp : D.IsGood p)
    (L : Stacks.AlgebraicGeometry.Space.Modules.{u, u} D.site D.base D.base_mem X hp.1) (σ : L.sections)
    (hL : Stacks.AlgebraicGeometry.Space.IsInvertibleSheaf D p hp L) (g : X' ⟶ X) (hX' : D.IsGood (g ≫ p))

/-- The vanishing locus `Z(g^*σ) ⊆ X'` of the pulled-back triple on a test space `g : X' ⟶ X`. -/
local notation "ℤg" => Stacks.AlgebraicGeometry.Space.vanishingLocus D (g ≫ p) hX'
  (Stacks.AlgebraicGeometry.Space.pullbackSheaf D p hp (g ≫ p) hX' (ObjectProperty.homMk g) L)
  (Stacks.AlgebraicGeometry.Space.pullbackGlobalSection D p hp (g ≫ p) hX' (ObjectProperty.homMk g) L σ)

/-- **Stacks 0ER3: `Z(g^*σ) = X' ×_X E`.**  The identification of the vanishing locus of the
pulled-back section with the fibre product, through `Z(g^*σ) = g^{-1}(E)`
(`AlgebraicGeometry.Space.vanishingLocus_pullbackGlobalSection`) and the cartesian square of an
inverse image (`CategoryTheory.Subfunctor.isPullback_preimage`). -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.gysinTestVanishingLocusIso :
    (ℤg).val.toFunctor ≅
      Limits.pullback (Stacks.AlgebraicGeometry.Space.vanishingLocus D p hp L σ).val.ι g :=
  eqToIso (congrArg Subfunctor.toFunctor (Stacks.AlgebraicGeometry.Space.vanishingLocus_pullbackGlobalSection D p hp L σ hL
      (g ≫ p) hX' (ObjectProperty.homMk g))) ≪≫
    (Stacks.CategoryTheory.Subfunctor.isPullback_preimage g (Stacks.AlgebraicGeometry.Space.vanishingLocus D p hp L σ).val).isoPullback

theorem _root_.Stacks.AlgebraicGeometry.Space.gysinTestVanishingLocusIso_hom_snd :
    (Stacks.AlgebraicGeometry.Space.gysinTestVanishingLocusIso D p hp L σ hL g hX').hom ≫
        Limits.pullback.snd (Stacks.AlgebraicGeometry.Space.vanishingLocus D p hp L σ).val.ι g =
      (ℤg).val.ι := by
  rw [Stacks.AlgebraicGeometry.Space.gysinTestVanishingLocusIso, Iso.trans_hom, Category.assoc, IsPullback.isoPullback_hom_snd,
    eqToIso.hom]
  exact Stacks.AlgebraicGeometry.Space.eqToHom_comp_ι_of_eq D (Stacks.AlgebraicGeometry.Space.vanishingLocus_pullbackGlobalSection D p hp L σ hL (g ≫ p) hX'
    (ObjectProperty.homMk g))

theorem _root_.Stacks.AlgebraicGeometry.Space.gysinTestVanishingLocusIso_hom_comp_structure :
    (Stacks.AlgebraicGeometry.Space.gysinTestVanishingLocusIso D p hp L σ hL g hX').hom ≫
        Limits.pullback.fst (Stacks.AlgebraicGeometry.Space.vanishingLocus D p hp L σ).val.ι g ≫
          (Stacks.AlgebraicGeometry.Space.vanishingLocus D p hp L σ).val.ι ≫ p =
      (ℤg).val.ι ≫ g ≫ p := by
  rw [← Category.assoc (Limits.pullback.fst _ _), Limits.pullback.condition, Category.assoc,
    ← Category.assoc, Stacks.AlgebraicGeometry.Space.gysinTestVanishingLocusIso_hom_snd]

/-- **The cap operation of Stacks 0ERP on a test space.**  For `g : X' ⟶ X` good over the base,
`(i')^* : CH_k(X') ⟶ CH_{k-1}(E')`, `E' = E ×_X X'`: the Gysin homomorphism of Stacks 0ERA of
the pulled-back triple `(g^*ℒ, g^*σ, Z(g^*σ) → X')` of Stacks 0ER3
(`AlgebraicGeometry.Space.sectionGysinChowGroupMap`), carried from `Z(g^*σ)` to the fibre product
along `AlgebraicGeometry.Space.gysinTestVanishingLocusIso` (an isomorphism is proper, so this is a
proper pushforward of Stacks 0EQC), after the transport `k = (k - 1) + 1` of degrees. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.gysinBivariantCap
    (hE' : D.IsGood (Limits.pullback.fst (Stacks.AlgebraicGeometry.Space.vanishingLocus D p hp L σ).val.ι g ≫
      (Stacks.AlgebraicGeometry.Space.vanishingLocus D p hp L σ).val.ι ≫ p)) (k : ℤ) :
    Stacks.AlgebraicGeometry.Space.chowGroupCanonical.{u + 1} D (g ≫ p) hX' k →+
      Stacks.AlgebraicGeometry.Space.chowGroupCanonical.{u + 1} D (Limits.pullback.fst (Stacks.AlgebraicGeometry.Space.vanishingLocus D p hp L σ).val.ι g ≫
        (Stacks.AlgebraicGeometry.Space.vanishingLocus D p hp L σ).val.ι ≫ p) hE' (k - 1) :=
  (Stacks.AlgebraicGeometry.Space.chowGroupCanonicalProperPushforward.{u + 1} D _
      (Stacks.AlgebraicGeometry.Space.isGood_vanishingLocus D (g ≫ p) hX' _ _) _ hE'
      (Stacks.AlgebraicGeometry.Space.gysinTestVanishingLocusIso_hom_comp_structure D p hp L σ hL g hX')
      (Stacks.AlgebraicGeometry.Space.isProper_of_isIso D.site D.base D.base_mem _) (k - 1)).comp
    ((Stacks.AlgebraicGeometry.Space.sectionGysinChowGroupMap D (g ≫ p) hX'
        (Stacks.AlgebraicGeometry.Space.pullbackSheaf D p hp (g ≫ p) hX' (ObjectProperty.homMk g) L)
        (Stacks.AlgebraicGeometry.Space.pullbackGlobalSection D p hp (g ≫ p) hX' (ObjectProperty.homMk g) L σ)
        (Stacks.AlgebraicGeometry.Space.isInvertibleSheaf_pullbackSheaf D p hp (g ≫ p) hX' (ObjectProperty.homMk g) L hL)
        (k - 1)).comp
      (Stacks.AlgebraicGeometry.Space.chowGroupCanonicalDegreeCongr D (g ≫ p) hX' (sub_add_cancel k 1).symm).toAddMonoidHom)

/-- **The cap operation of Stacks 0ERP on the class of a cycle**: the class of the proper
pushforward along `Z(g^*σ) ≅ E ×_X X'` of the Gysin cycle of Stacks 0ER1 of the pulled-back
triple, at its own rule `AlgebraicGeometry.Space.sectionGysinRule`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.gysinBivariantCap_chowClassCanonical
    (hE' : D.IsGood (Limits.pullback.fst (Stacks.AlgebraicGeometry.Space.vanishingLocus D p hp L σ).val.ι g ≫
      (Stacks.AlgebraicGeometry.Space.vanishingLocus D p hp L σ).val.ι ≫ p)) (k : ℤ) (α : Stacks.AlgebraicGeometry.Space.CycleGroup D (g ≫ p) k) :
    Stacks.AlgebraicGeometry.Space.gysinBivariantCap D p hp L σ hL g hX' hE' k (Stacks.AlgebraicGeometry.Space.chowClassCanonical.{u + 1} D (g ≫ p) hX' k α) =
      Stacks.AlgebraicGeometry.Space.chowClassCanonical.{u + 1} D _ hE' (k - 1)
        (Stacks.AlgebraicGeometry.Space.properCyclePushforward D _ (Stacks.AlgebraicGeometry.Space.isGood_vanishingLocus D (g ≫ p) hX' _ _) _ hE'
          (Stacks.AlgebraicGeometry.Space.gysinTestVanishingLocusIso_hom_comp_structure D p hp L σ hL g hX')
          (Stacks.AlgebraicGeometry.Space.isProper_of_isIso D.site D.base D.base_mem _).2.1.2 (k - 1)
          (Stacks.AlgebraicGeometry.Space.gysinCycleMap D (g ≫ p) (ℤg)
            (Stacks.AlgebraicGeometry.Space.isGood_vanishingLocus D (g ≫ p) hX' _ _) (k - 1)
            (Stacks.AlgebraicGeometry.Space.sectionGysinRule D (g ≫ p) hX' _
              (Stacks.AlgebraicGeometry.Space.pullbackGlobalSection D p hp (g ≫ p) hX' (ObjectProperty.homMk g) L σ) (k - 1)
              (Stacks.AlgebraicGeometry.Space.isInvertibleSheaf_pullbackSheaf D p hp (g ≫ p) hX' (ObjectProperty.homMk g) L
                hL))
            ((sub_add_cancel k 1).symm ▸ α))) := by
  simp only [Stacks.AlgebraicGeometry.Space.gysinBivariantCap, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    Stacks.AlgebraicGeometry.Space.chowGroupCanonicalDegreeCongr_chowClassCanonical]
  rfl

end Cap

end AlgebraicGeometry.Space

end
