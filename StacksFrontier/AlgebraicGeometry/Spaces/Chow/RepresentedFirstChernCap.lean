module

public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.RepresentedSectionOrder
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.RepresentedPrincipalDivisor
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.RepresentedClosedPushforward
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.KeyFormulaCoefficients
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.CanonicalFirstChernCap
public import StacksFrontier.AlgebraicGeometry.Chow.MeromorphicSectionIndependence
public import StacksFrontier.AlgebraicGeometry.Chow.ChernCapRuleIndependence
public import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedZariskiModulePullback
public import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedInvertibleQuasicoherent
public import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedInvertibleTrivial
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.CanonicalDivisorCycleTransport
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.GysinPushforwardFirstChernCapCycle
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.EtalePullbackPrincipalDivisorComponents

/-!
# The cap product with a first Chern class on a represented space

In Situation 0EDT let `h_Y` be a good algebraic space represented by a scheme `Y` and `ℳ` an
invertible `𝒪_{h_Y}`-module, with reading `ℳ_Y` on `Y`. The cycles of `h_Y` and of `Y` are
identified by `AlgebraicGeometry.Space.cycleGroupEquivScheme` (Stacks 02QR). This file compares
the cap product `c₁(ℳ) ∩ -` of Stacks 0EQJ on `h_Y`, at the canonical choices, with the cap
product `c₁(ℳ_Y) ∩ -` of Chapter 42 on `Y`.

## Main definitions

* `AlgebraicGeometry.Space.idealSheafSubschemeObject`: the closed subscheme cut out by an ideal
  sheaf, as an object of the site.
* `AlgebraicGeometry.Space.representedFirstChernRule`: a component rule of Chapter 42 on `Y`
  whose component cycles are, up to rational equivalence, those of the canonical rule on `h_Y`.

## Main results

* `AlgebraicGeometry.Space.exists_genericStalk_canonicalDivisorCycleAt_eq`: the Weil divisor of a
  regular meromorphic section on a represented integral space is the scheme Weil divisor of an
  element of the generic stalk.
* `AlgebraicGeometry.Space.exists_iso_yoneda_idealSheafSubschemeObject`: an integral closed
  subspace of `h_Y` is represented by the integral closed subscheme with the same generic point.
* `AlgebraicGeometry.Space.mk_cycleGroupEquivScheme_firstChernCapCycleMap`: **the class in
  `A_k(Y)` of `c₁(ℳ) ∩ β` is `c₁(ℳ_Y) ∩ β`.**

## References

* [Stacks Project, Tag 02QR](https://stacks.math.columbia.edu/tag/02QR)
* [Stacks Project, Tag 0EQE](https://stacks.math.columbia.edu/tag/0EQE)
* [Stacks Project, Tag 0EQJ](https://stacks.math.columbia.edu/tag/0EQJ)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace Order

universe u

/-! ### The order of vanishing along an isomorphism of modules -/

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {L L' : X.Modules}

/-- The map on stalks induced by a morphism of `𝒪_X`-modules. -/
def _root_.Stacks.AlgebraicGeometry.Scheme.Modules.Hom.stalkMap (φ : L ⟶ L') (x : X) : L.presheaf.stalk x → L'.presheaf.stalk x :=
  fun m => ((TopCat.Presheaf.stalkFunctor Ab.{u} x).map φ.mapPresheaf).hom m

/-- The stalk map of a morphism of modules sends germs to germs of the image sections. -/
private theorem _root_.Stacks.AlgebraicGeometry.Scheme.Modules.Hom.stalkMap_germ (φ : L ⟶ L') {U : X.Opens} {x : X} (hx : x ∈ U)
    (s : Γ(L, U)) :
    (_root_.Stacks.AlgebraicGeometry.Scheme.Modules.Hom.stalkMap φ) x (L.presheaf.germ U x hx s) = L'.presheaf.germ U x hx (φ.app U s) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx φ.mapPresheaf s

/-- The stalk map of a morphism of `𝒪_X`-modules is linear over the local ring. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Modules.Hom.stalkMap_smul (φ : L ⟶ L') (x : X) (r : X.presheaf.stalk x)
    (m : L.presheaf.stalk x) : (_root_.Stacks.AlgebraicGeometry.Scheme.Modules.Hom.stalkMap φ) x (r • m) = r • (_root_.Stacks.AlgebraicGeometry.Scheme.Modules.Hom.stalkMap φ) x m := by
  obtain ⟨U, hxU, ρ, hρ⟩ := X.presheaf.exists_germ_eq r
  obtain ⟨V, hVU, hxV, t, ht⟩ := L.presheaf.exists_le_germ_eq m hxU
  have hρ' : X.presheaf.germ V x hxV (X.presheaf.map (homOfLE hVU).op ρ) = r := by
    rw [← hρ]; exact X.presheaf.germ_res_apply _ x hxV ρ
  rw [← ht, ← hρ', ← Stacks.AlgebraicGeometry.Scheme.Modules.germ_smul L hxV, Stacks.AlgebraicGeometry.Scheme.Modules.Hom.stalkMap_germ, Stacks.AlgebraicGeometry.Scheme.Modules.Hom.stalkMap_germ, Hom.app_smul,
    Stacks.AlgebraicGeometry.Scheme.Modules.germ_smul L']

/-- The stalk map of an isomorphism is bijective. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Modules.Hom.bijective_stalkMap (φ : L ≅ L') (x : X) : Function.Bijective ((_root_.Stacks.AlgebraicGeometry.Scheme.Modules.Hom.stalkMap φ.hom) x) :=
  have : IsIso φ.hom.mapPresheaf := inferInstanceAs (IsIso ((toPresheaf X).map φ.hom))
  ConcreteCategory.bijective_of_isIso
    ((TopCat.Presheaf.stalkFunctor Ab.{u} x).map φ.hom.mapPresheaf)

/-- The stalk maps of a morphism of modules commute with specialization. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Modules.Hom.stalkMap_stalkSpecializes (φ : L ⟶ L') {x y : X} (h : x ⤳ y)
    (m : L.presheaf.stalk y) :
    (_root_.Stacks.AlgebraicGeometry.Scheme.Modules.Hom.stalkMap φ) x (L.presheaf.stalkSpecializes h m) =
      L'.presheaf.stalkSpecializes h ((_root_.Stacks.AlgebraicGeometry.Scheme.Modules.Hom.stalkMap φ) y m) :=
  congrArg (fun f => (ConcreteCategory.hom f) m)
    (TopCat.Presheaf.stalkSpecializes_stalkFunctor_map φ.mapPresheaf h)

end AlgebraicGeometry.Scheme.Modules

namespace Stacks.Divisors

variable {X : AlgebraicGeometry.Scheme.{u}} {L L' : X.Modules}

/-- A stalk basis is carried to a stalk basis by an isomorphism of modules. -/
theorem IsStalkBasis.map_iso (φ : L ≅ L') {x : X} {m : L.presheaf.stalk x}
    (hm : IsStalkBasis L x m) : IsStalkBasis L' x ((_root_.Stacks.AlgebraicGeometry.Scheme.Modules.Hom.stalkMap φ.hom) x m) := by
  have hfun : (fun r : X.presheaf.stalk x => r • (_root_.Stacks.AlgebraicGeometry.Scheme.Modules.Hom.stalkMap φ.hom) x m) =
      (_root_.Stacks.AlgebraicGeometry.Scheme.Modules.Hom.stalkMap φ.hom) x ∘ fun r : X.presheaf.stalk x => r • m :=
    funext fun r => ((_root_.Stacks.AlgebraicGeometry.Scheme.Modules.Hom.stalkMap_smul φ.hom) x r m).symm
  unfold IsStalkBasis
  rw [hfun]
  exact (AlgebraicGeometry.Scheme.Modules.Hom.bijective_stalkMap φ x).comp hm

/-- Trivializations are carried along an isomorphism of modules. -/
theorem IsTrivializedNear.map_iso (φ : L ≅ L') {x : X} (h : IsTrivializedNear L x) :
    IsTrivializedNear L' x := by
  obtain ⟨W, hxW, t, ht⟩ := h
  refine ⟨W, hxW, φ.hom.app W t, fun y hy => ?_⟩
  have := (ht y hy).map_iso φ
  rwa [AlgebraicGeometry.Scheme.Modules.Hom.stalkMap_germ] at this

variable [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsLocallyNoetherian X]

/-- **The order of vanishing is unchanged by an isomorphism of modules.** -/
theorem orderOfVanishing_map_iso (φ : L ≅ L') (s : L.presheaf.stalk (genericPoint X))
    {Z : AlgebraicGeometry.PrimeDivisor X} (hL : IsTrivializedNear L Z.genericPoint) :
    orderOfVanishing L' ((_root_.Stacks.AlgebraicGeometry.Scheme.Modules.Hom.stalkMap φ.hom) (genericPoint X) s) Z = orderOfVanishing L s Z := by
  obtain ⟨a, m, hm, hs⟩ := exists_isCoordinateAt hL s
  rw [orderOfVanishing_eq hL ⟨m, hm, hs⟩]
  refine orderOfVanishing_eq (hL.map_iso φ) ⟨_, hm.map_iso φ, ?_⟩
  rw [hs, AlgebraicGeometry.Scheme.Modules.Hom.stalkMap_smul, toGenericStalk, toGenericStalk,
    AlgebraicGeometry.Scheme.Modules.Hom.stalkMap_stalkSpecializes]

end Stacks.Divisors

namespace AlgebraicGeometry.Space

attribute [local instance] Stacks.AlgebraicGeometry.Space.pointTopology

/-! ### The Weil divisor of a meromorphic section on a represented integral space -/

section Divisor

variable (D : Stacks.AlgebraicGeometry.Space.BaseSpaceDimensionSituation.{u}) {R : Stacks.AlgebraicGeometry.BigFppfOver D.site D.base D.base_mem}
    (sR : yoneda.obj R ⟶ D.space) (hR : D.IsGood sR)
    [IsIntegral ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme D.site D.base D.base_mem).obj R)]
    (L : Stacks.AlgebraicGeometry.Space.Modules.{u, u} D.site D.base D.base_mem (yoneda.obj R) hR.1)
    (hL : Stacks.AlgebraicGeometry.Space.IsInvertibleModule (B := D.site) ⟨yoneda.obj R, hR.1⟩ L)

/-- **The Weil divisor of a meromorphic section on a represented integral space is the Weil
divisor of its generic value on the scheme.**  Let `h_R → B` be good with `R` integral, `ℒ` an
invertible module on `h_R` and `t` a regular meromorphic section of `ℒ`.  There is a nonzero
element `θ` of the generic stalk of the restriction `ℒ_R` of `ℒ` to `R`, a module trivialized
near every point, such that the coefficient of `div_ℒ(t)` of Stacks 0EQE at an integral closed
subspace `Z ⊆ h_R` is the order of vanishing of `θ` (Divisors 02SF) at the generic point of `Z`
when that point has codimension one, and zero otherwise. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.exists_genericStalk_canonicalDivisorCycleAt_eq
    (t : Stacks.AlgebraicGeometry.Space.MeromorphicSection.{u, u} D.site D.base D.base_mem (yoneda.obj R) hR.1 L)
    (ht : Stacks.AlgebraicGeometry.Space.IsRegularMeromorphicSection.{u, u} D.site D.base D.base_mem (yoneda.obj R) hR.1 L t)
    {k : ℤ} (hk : Stacks.AlgebraicGeometry.Space.deltaDimensionClosed D sR hR Set.univ isClosed_univ = ((k + 1 : ℤ) : EInt)) :
    haveI := Stacks.AlgebraicGeometry.Space.isLocallyNoetherian_of_isGood_yoneda D sR hR
    ∃ θ : (Stacks.AlgebraicGeometry.Space.representedChartRestrictionSheaf D.site D.base D.base_mem R L).presheaf.stalk
        (_root_.genericPoint ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme D.site D.base D.base_mem).obj R)),
      θ ≠ 0 ∧
      (∀ x, Stacks.Divisors.IsTrivializedNear
        (Stacks.AlgebraicGeometry.Space.representedChartRestrictionSheaf D.site D.base D.base_mem R L) x) ∧
      ∀ Z : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace D.site D.base D.base_mem (yoneda.obj R),
        (Stacks.AlgebraicGeometry.Space.canonicalDivisorCycleAt D sR hR (Stacks.AlgebraicGeometry.Space.isIntegralSpace_yoneda _ _ _ R) L hL t ht hk).val Z =
          if h : coheight (Z.schemeGenericPoint D.site D.base D.base_mem R) = 1 then
            Stacks.Divisors.orderOfVanishing
              (Stacks.AlgebraicGeometry.Space.representedChartRestrictionSheaf D.site D.base D.base_mem R L) θ
              (Stacks.AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ h)
          else 0 := by
  have := Stacks.AlgebraicGeometry.Space.isLocallyNoetherian_of_isGood_yoneda D sR hR
  obtain ⟨θ, hθ, htriv, hord⟩ := Stacks.AlgebraicGeometry.Space.exists_genericStalk_orderOfVanishing_eq D.site D.base
    D.base_mem R (Stacks.AlgebraicGeometry.Space.hasEtaleLocalProperty_isLocallyNoetherian_of_isGood D sR hR) L hL t ht
  refine ⟨θ, hθ, htriv, fun Z => ?_⟩
  have hcod := Stacks.AlgebraicGeometry.Space.codimension_integralClosedSubspaceSupport_eq_coheight D.site D.base D.base_mem R Z
  split_ifs with h
  · have hc : Stacks.codimension (Stacks.AlgebraicGeometry.Space.integralClosedSubspaceSupport D.site D.base D.base_mem hR.1 Z) = 1 :=
      hcod.trans h
    rw [Stacks.AlgebraicGeometry.Space.canonicalDivisorCycleAt_apply_of_codimension_eq_one D sR hR _ L hL t ht hk Z hc]
    set P := Z.toPrimeDivisor D.site D.base D.base_mem hR.1 hc
    have hgen : Stacks.AlgebraicGeometry.Space.pointsToScheme D.site D.base D.base_mem R (P.genericPoint _ _ _ _) =
        Z.schemeGenericPoint D.site D.base D.base_mem R := by
      rw [Stacks.AlgebraicGeometry.Space.PrimeDivisor.genericPoint_eq_of_isGenericPoint (hX := hR.1)
        (hdec := Stacks.AlgebraicGeometry.Space.isDecentSpace_yoneda _ _ _ R) P (Stacks.AlgebraicGeometry.Space.isGenericPoint_pointsMap_genericPoint D.site
          D.base D.base_mem hR.1 Z)]
      rfl
    refine (hord P).trans ?_
    congr 1
    exact Stacks.AlgebraicGeometry.PrimeDivisor.genericPoint_injective (by simp [hgen])
  · have hdec := Stacks.AlgebraicGeometry.Space.isDecentSpace_of_isGood D sR hR
    have het := Stacks.AlgebraicGeometry.Space.hasEtaleLocalProperty_isLocallyNoetherian_of_isGood D sR hR
    have := fun W : Stacks.AlgebraicGeometry.Space.PrimeDivisor D.site D.base D.base_mem (yoneda.obj R) =>
      W.nontrivial_genericHenselianLocalRing D.site D.base D.base_mem hR.1 hdec
        (Stacks.AlgebraicGeometry.Space.isIntegralSpace_yoneda _ _ _ R) het
    have := fun W : Stacks.AlgebraicGeometry.Space.PrimeDivisor D.site D.base D.base_mem (yoneda.obj R) =>
      W.isNoetherianRing_genericHenselianLocalRing D.site D.base D.base_mem hR.1 hdec
        (Stacks.AlgebraicGeometry.Space.isIntegralSpace_yoneda _ _ _ R) het
    have := fun W : Stacks.AlgebraicGeometry.Space.PrimeDivisor D.site D.base D.base_mem (yoneda.obj R) =>
      W.krullDimLE_genericHenselianLocalRing D.site D.base D.base_mem hR.1 hdec
        (Stacks.AlgebraicGeometry.Space.isIntegralSpace_yoneda _ _ _ R) het
    exact Stacks.AlgebraicGeometry.Space.divisorCycleCoefficients_of_codimension_ne_one D sR hR hdec L t
      (Stacks.AlgebraicGeometry.Space.canonicalLocalRatioFamily D.site D.base D.base_mem hR.1 hdec L hL
        (Stacks.AlgebraicGeometry.Space.isIntegralSpace_yoneda _ _ _ R) het) (hcod.trans_ne h)

end Divisor

/-! ### Integral closed subspaces of a represented space as closed subschemes -/

section ClosedSubscheme

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (V : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U).IdealSheafData)

/-- The closed subscheme cut out of an object `U` of the site by an ideal sheaf, as an object of
the site over `U`. -/
def _root_.Stacks.AlgebraicGeometry.Space.idealSheafSubschemeObject : Stacks.AlgebraicGeometry.BigFppfOver B S hS :=
  Over.mk (⟨V.subschemeι ≫ U.hom.hom⟩ :
    B.obj (Stacks.AlgebraicGeometry.Scheme.size_lt_of_isClosedImmersion V.subschemeι U.left.property) ⟶ B.obj hS)

/-- The inclusion of the closed subscheme cut out by an ideal sheaf, as a morphism of the site. -/
def _root_.Stacks.AlgebraicGeometry.Space.idealSheafSubschemeObjectι : Stacks.AlgebraicGeometry.Space.idealSheafSubschemeObject B S hS U V ⟶ U :=
  Over.homMk ⟨V.subschemeι⟩ rfl

/-- The scheme underlying `idealSheafSubschemeObject` is the closed subscheme `V.subscheme`. -/
@[simp]
theorem _root_.Stacks.AlgebraicGeometry.Space.toScheme_obj_idealSheafSubschemeObject :
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj (Stacks.AlgebraicGeometry.Space.idealSheafSubschemeObject B S hS U V) = V.subscheme :=
  rfl

/-- The morphism of schemes underlying `idealSheafSubschemeObjectι` is `V.subschemeι`. -/
@[simp]
theorem _root_.Stacks.AlgebraicGeometry.Space.toScheme_map_idealSheafSubschemeObjectι :
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (Stacks.AlgebraicGeometry.Space.idealSheafSubschemeObjectι B S hS U V) = V.subschemeι :=
  rfl

/-- The morphism of schemes underlying `idealSheafSubschemeObjectι` is a closed immersion. -/
instance _root_.Stacks.AlgebraicGeometry.Space.instIsClosedImmersionMapBigFppfOverSchemeToSchemeIdealSheafSubschemeObjectι : AlgebraicGeometry.IsClosedImmersion
    ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (Stacks.AlgebraicGeometry.Space.idealSheafSubschemeObjectι B S hS U V)) :=
  inferInstanceAs (AlgebraicGeometry.IsClosedImmersion V.subschemeι)

/-- **An integral closed subspace of `h_U` is represented by the integral closed subscheme with the
same generic point.**  For an ideal sheaf `V` of `U` with integral subscheme, the integral closed
subspace `W` of `h_U` whose generic point is the generic point of `V` is isomorphic over `h_U` to
the algebraic space represented by the closed subscheme `V`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.exists_iso_yoneda_idealSheafSubschemeObject [hV : IsIntegral V.subscheme] :
    ∃ e : yoneda.obj (Stacks.AlgebraicGeometry.Space.idealSheafSubschemeObject B S hS U V) ≅
        ((Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.equivSchemePoints B S hS U).symm
          (Stacks.Chow.genericPointOf V hV)).subspace.toFunctor,
      e.hom ≫ ((Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.equivSchemePoints B S hS U).symm
          (Stacks.Chow.genericPointOf V hV)).subspace.ι =
        yoneda.map (Stacks.AlgebraicGeometry.Space.idealSheafSubschemeObjectι B S hS U V) := by
  set W := (Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.equivSchemePoints B S hS U).symm
    (Stacks.Chow.genericPointOf V hV)
  obtain ⟨R, j, e, hj, -, he⟩ := W.exists_iso_yoneda B S hS
  have := hj
  have : IsIntegral ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj R) :=
    Stacks.AlgebraicGeometry.Space.isIntegral_of_iso_integralClosedSubspace W e
  have hker : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map j).ker = V.subschemeι.ker := by
    rw [Stacks.Chow.ker_eq_integralComponentAt, W.map_genericPoint_eq_schemeGenericPoint j e he,
      Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.schemeGenericPoint_equivSchemePoints_symm,
      Stacks.Chow.integralComponentAt_genericPointOf, V.ker_subschemeι]
  obtain ⟨ε, hε⟩ := Stacks.Chow.exists_iso_of_ker_eq _ V.subschemeι hker
  let εs : R ≅ Stacks.AlgebraicGeometry.Space.idealSheafSubschemeObject B S hS U V :=
    Over.isoMk (ObjectProperty.isoMk _ ε) (by
      apply ObjectProperty.hom_ext
      change ε.hom ≫ V.subschemeι ≫ U.hom.hom = R.hom.hom
      rw [← Category.assoc, hε]
      exact congrArg (fun f => f.hom) (Over.w j))
  have hεs : εs.hom ≫ Stacks.AlgebraicGeometry.Space.idealSheafSubschemeObjectι B S hS U V = j := by
    apply Over.OverMorphism.ext
    apply ObjectProperty.hom_ext
    exact hε
  refine ⟨(yoneda.mapIso εs).symm ≪≫ e, ?_⟩
  rw [Iso.trans_hom, Category.assoc, he, Iso.symm_hom, Functor.mapIso_inv, ← Functor.map_comp,
    ← hεs, Iso.inv_hom_id_assoc]

end ClosedSubscheme

/-! ### The component cycle of the cap product on a represented space -/

section Component

variable (D : Stacks.AlgebraicGeometry.Space.BaseSpaceDimensionSituation.{u}) {U : Stacks.AlgebraicGeometry.BigFppfOver D.site D.base D.base_mem}
    (sQ : yoneda.obj U ⟶ D.space) (hQ : D.IsGood sQ) {C : Stacks.Chow.ChowSituation.{u}}
    (s₀ : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme D.site D.base D.base_mem).obj U ⟶ C.S) [LocallyOfFiniteType s₀]
    (hδ : Stacks.AlgebraicGeometry.Space.IsDeltaCompatible D U sQ C s₀)
    (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} D.site D.base D.base_mem (yoneda.obj U) hQ.1)
    (hM : Stacks.AlgebraicGeometry.Space.IsInvertibleModule (B := D.site) ⟨yoneda.obj U, hQ.1⟩ M)

include hδ in
/-- **The component cycle of the cap product on a represented space is, up to rational
equivalence, the scheme component cycle.**  Let `h_U → B` be good with a δ-compatible scheme
situation `s₀ : U → C.S`, `ℳ` an invertible module on `h_U` and `V` an integral closed subscheme of
`U` of δ-dimension `k + 1`, with `W ⊆ h_U` the integral closed subspace with the same generic
point.  There is a `k`-cycle `c` on `V`, rationally equivalent to the component cycle of the scheme
cap product with the reading `ℳ_U` of `ℳ` on `U` (Stacks 02SO), whose pushforward to `U` is the
component cycle `c₁(ℳ|_W) ∩ [W]` of the cap product of Stacks 0EQJ on `h_U` at the canonical
choices, read on `U`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.exists_rationallyEquivalent_firstChernComponentCycleRule
    [Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme D.site D.base D.base_mem).obj U).sheaf.obj
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme D.site D.base D.base_mem).obj U).ringCatSheaf.property
      (Stacks.AlgebraicGeometry.Space.representedZariskiModule D.site D.base D.base_mem U M)]
    {k : ℤ} (V : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme D.site D.base D.base_mem).obj U).IdealSheafData)
    [hV : IsIntegral V.subscheme]
    (hDim : Stacks.Chow.schemeDeltaDimension C (V.subschemeι ≫ s₀) = ((k + 1 : ℤ) : EInt)) :
    ∃ c : Stacks.Chow.CycleGroup C (V.subschemeι ≫ s₀) k,
      Stacks.Chow.RationallyEquivalent C (V.subschemeι ≫ s₀) k c
        (Stacks.Chow.firstChernComponentCycleRule C s₀ k
          (Stacks.AlgebraicGeometry.Space.representedZariskiModule D.site D.base D.base_mem U M) V hV hDim) ∧
      ∀ x, AlgebraicCycle.map V.subschemeι
          (Stacks.Chow.relativeDimension C.dimensionFunction (V.subschemeι ≫ s₀))
          (Stacks.Chow.relativeDimension C.dimensionFunction s₀) c.val x =
        (Stacks.AlgebraicGeometry.Space.firstChernComponentCycle D sQ hQ k (Stacks.AlgebraicGeometry.Space.canonicalFirstChernRule D sQ hQ M hM k)
          ((Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.equivSchemePoints D.site D.base D.base_mem U).symm
            (Stacks.Chow.genericPointOf V hV))).val
          ((Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.equivSchemePoints D.site D.base D.base_mem U).symm x) := by
  set W := (Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.equivSchemePoints D.site D.base D.base_mem U).symm
    (Stacks.Chow.genericPointOf V hV) with hWdef
  set R₀ := Stacks.AlgebraicGeometry.Space.idealSheafSubschemeObject D.site D.base D.base_mem U V
  set j₀ := Stacks.AlgebraicGeometry.Space.idealSheafSubschemeObjectι D.site D.base D.base_mem U V
  obtain ⟨e₀, he₀⟩ := Stacks.AlgebraicGeometry.Space.exists_iso_yoneda_idealSheafSubschemeObject D.site D.base D.base_mem U V
  have hj₀ : Stacks.AlgebraicGeometry.Space.IsClosedImmersion D.site D.base D.base_mem (yoneda.map j₀) :=
    (Stacks.AlgebraicGeometry.BigFppfOver.presheaf_inverseImage_yoneda_map_iff D.site D.base D.base_mem
      (@AlgebraicGeometry.IsClosedImmersion.{u}) j₀).2 inferInstance
  have hR₀ : D.IsGood (yoneda.map j₀ ≫ sQ) :=
    Stacks.AlgebraicGeometry.Space.isGood_comp_of_isClosedImmersion D (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda _ _ _ R₀) hj₀ sQ hQ
  have : IsIntegral ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme D.site D.base D.base_mem).obj R₀) := hV
  have hWdim : Stacks.AlgebraicGeometry.Space.deltaDimension D sQ W = k + 1 := by
    rw [hδ.deltaDimension_eq, hWdef,
      Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.schemeGenericPoint_equivSchemePoints_symm]
    have h := hDim
    rw [Stacks.Chow.schemeDeltaDimension_subschemeι_comp C s₀ V hV] at h
    exact WithBotTop.coe_injective h
  have hgW := Stacks.AlgebraicGeometry.Space.isGood_integralClosedSubspace D sQ hQ W
  let LW := Stacks.AlgebraicGeometry.Space.integralClosedSubspaceRestrict D sQ hQ M W
  have hLW := Stacks.AlgebraicGeometry.Space.isInvertibleModule_integralClosedSubspaceRestrict D sQ hQ M hM W
  let tW := Stacks.AlgebraicGeometry.Space.componentMeromorphicSection sQ hQ (Stacks.AlgebraicGeometry.Space.subspaceDivisorSetupOfIsGood D sQ hQ) M hM W
  have htW := Stacks.AlgebraicGeometry.Space.isRegularMeromorphicSection_componentMeromorphicSection sQ hQ
    (Stacks.AlgebraicGeometry.Space.subspaceDivisorSetupOfIsGood D sQ hQ) M hM W
  let ψ : (⟨yoneda.obj R₀, hR₀.1⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces D.site D.base D.base_mem) ≅
      ⟨W.subspace.toFunctor, W.isClosedSubspace.1⟩ := ObjectProperty.isoMk _ e₀
  have hf := Stacks.AlgebraicGeometry.Space.pullbacksMeromorphicSections_of_iso D.site D.base D.base_mem ψ
  let L₀ := (Stacks.AlgebraicGeometry.Space.modulePullback D.site D.base D.base_mem ψ.hom).obj LW
  have hL₀ := Stacks.AlgebraicGeometry.Space.modulePullbackInvertible ψ.hom LW hLW
  let t₀ := Stacks.AlgebraicGeometry.Space.pullbackMeromorphicSection D.site D.base D.base_mem ψ.hom LW hf tW
  have ht₀ := Stacks.AlgebraicGeometry.Space.isRegularMeromorphicSection_pullbackMeromorphicSection D.site D.base D.base_mem
    ψ.hom hf LW (Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ hLW) tW htW
  have hk : Stacks.AlgebraicGeometry.Space.deltaDimensionClosed D (W.subspace.ι ≫ sQ) hgW Set.univ isClosed_univ =
      ((k + 1 : ℤ) : EInt) := by
    rw [Stacks.AlgebraicGeometry.Space.deltaDimensionClosed_univ_integralClosedSubspace D sQ hQ W, hWdim]
  have hk₀ : Stacks.AlgebraicGeometry.Space.deltaDimensionClosed D (yoneda.map j₀ ≫ sQ) hR₀ Set.univ isClosed_univ =
      ((k + 1 : ℤ) : EInt) :=
    Stacks.AlgebraicGeometry.Space.deltaDimensionClosed_univ_eq_of_isEtale D (yoneda.map j₀ ≫ sQ) hR₀ (W.subspace.ι ≫ sQ) hgW
      (by rw [← Category.assoc, he₀]) (Stacks.AlgebraicGeometry.Space.isEtale_of_isIso D.site D.base D.base_mem e₀.hom)
      W.isIntegralSpace (Stacks.AlgebraicGeometry.Space.isIntegralSpace_yoneda _ _ _ R₀) hk
  obtain ⟨θ, hθ, htriv, hdiv⟩ := Stacks.AlgebraicGeometry.Space.exists_genericStalk_canonicalDivisorCycleAt_eq D
    (yoneda.map j₀ ≫ sQ) hR₀ L₀ hL₀ t₀ ht₀ hk₀
  have hMqc : (Stacks.SheafOfModules.IsQuasicoherentOnSite M) :=
    Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_of_isInvertibleModule ⟨_, hQ.1⟩ M hM
  have hcomp : ψ.hom ≫ Stacks.AlgebraicGeometry.Space.closedSubspaceHom D.site D.base D.base_mem hQ.1 W.subspace
      W.isClosedSubspace = Stacks.AlgebraicGeometry.Space.representedSpaceMap D.site D.base D.base_mem j₀ :=
    ObjectProperty.hom_ext _ he₀
  let β : L₀ ≅ (Stacks.AlgebraicGeometry.Space.modulePullback D.site D.base D.base_mem
      (Stacks.AlgebraicGeometry.Space.representedSpaceMap D.site D.base D.base_mem j₀)).obj M :=
    (Stacks.AlgebraicGeometry.Space.modulePullbackCompIso D.site D.base D.base_mem ψ.hom
        (Stacks.AlgebraicGeometry.Space.closedSubspaceHom D.site D.base D.base_mem hQ.1 W.subspace W.isClosedSubspace)).app M ≪≫
      eqToIso (by rw [hcomp])
  let φ : Stacks.AlgebraicGeometry.Space.representedChartRestrictionSheaf D.site D.base D.base_mem R₀ L₀ ≅
      (Scheme.Modules.pullback V.subschemeι).obj
        (Stacks.AlgebraicGeometry.Space.representedZariskiModule D.site D.base D.base_mem U M) :=
    (Stacks.AlgebraicGeometry.Space.restrictToChartIsoChartRestrictionSheaf D.site D.base D.base_mem _ L₀
        (Stacks.AlgebraicGeometry.Space.idEtaleChart D.site D.base D.base_mem R₀)).symm ≪≫
      Stacks.AlgebraicGeometry.Space.restrictToChartIsoIdChartRestriction D.site D.base D.base_mem R₀ L₀ ≪≫
      (Stacks.AlgebraicGeometry.SmallEtale.restrictModule (Stacks.AlgebraicGeometry.associatedBigEtaleSite D.site)
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme D.site D.base D.base_mem).obj R₀) R₀.left.property).mapIso
        ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence D.site D.base D.base_mem R₀).inverse.mapIso β) ≪≫
      (Stacks.AlgebraicGeometry.Space.representedZariskiModulePullbackIso D.site D.base D.base_mem j₀
        (Stacks.AlgebraicGeometry.Space.relativelyRepresentable_yoneda_map D.site D.base D.base_mem j₀) M hMqc).symm
  have : IsLocallyNoetherian V.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (V.subschemeι ≫ s₀)
  have : IsLocallyNoetherian ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme D.site D.base D.base_mem).obj R₀) :=
    ‹IsLocallyNoetherian V.subscheme›
  have htriv' : ∀ x, Stacks.Divisors.IsTrivializedNear
      ((Scheme.Modules.pullback V.subschemeι).obj
        (Stacks.AlgebraicGeometry.Space.representedZariskiModule D.site D.base D.base_mem U M)) x :=
    fun x => (htriv x).map_iso φ
  have hθ' : (_root_.Stacks.AlgebraicGeometry.Scheme.Modules.Hom.stalkMap φ.hom) _ θ ≠ 0 := by
    intro h
    refine hθ ((Stacks.AlgebraicGeometry.Scheme.Modules.Hom.bijective_stalkMap φ _).1 (h.trans ?_))
    exact (map_zero ((TopCat.Presheaf.stalkFunctor Ab.{u} _).map φ.hom.mapPresheaf).hom).symm
  refine ⟨Stacks.Chow.chernComponentCycle C (V.subschemeι ≫ s₀) hDim htriv'
    ((_root_.Stacks.AlgebraicGeometry.Scheme.Modules.Hom.stalkMap φ.hom) _ θ), ?_, ?_⟩
  · refine (QuotientAddGroup.eq_iff_sub_mem).1 ?_
    rw [← Stacks.Chow.firstChernComponentClass_eq_mk,
      Stacks.Chow.firstChernComponentClass_eq_mk_of_ne_zero C s₀ k _ V hDim hθ']
    rfl
  · intro x
    have hβ : ∀ y, (Stacks.AlgebraicGeometry.Space.canonicalDivisorCycleAt D (yoneda.map j₀ ≫ sQ) hR₀
        (Stacks.AlgebraicGeometry.Space.isIntegralSpace_yoneda _ _ _ R₀) L₀ hL₀ t₀ ht₀ hk₀).val
        ((Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.equivSchemePoints D.site D.base D.base_mem R₀).symm y) =
        (Stacks.Chow.chernComponentCycle C (V.subschemeι ≫ s₀) hDim htriv'
          ((_root_.Stacks.AlgebraicGeometry.Scheme.Modules.Hom.stalkMap φ.hom) _ θ)).val y := by
      intro y
      rw [hdiv, Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.schemeGenericPoint_equivSchemePoints_symm]
      split_ifs with h
      · have h1 := Stacks.Chow.chernComponentCycle_genericPoint C (V.subschemeι ≫ s₀) hDim htriv'
          ((_root_.Stacks.AlgebraicGeometry.Scheme.Modules.Hom.stalkMap φ.hom) _ θ) (Stacks.AlgebraicGeometry.PrimeDivisor.ofCoheightOne y h)
        rw [← Stacks.Divisors.orderOfVanishing_map_iso φ θ (htriv _)]
        exact h1.symm.trans
          (congrArg _ (Stacks.AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne y h))
      · refine (Stacks.Chow.chernComponentCycle_eq_zero C (V.subschemeι ≫ s₀) hDim htriv'
          ((_root_.Stacks.AlgebraicGeometry.Scheme.Modules.Hom.stalkMap φ.hom) _ θ) y fun Z hZ => h ?_).symm
        rw [← hZ]
        exact Z.coheight_genericPoint
    rw [Stacks.AlgebraicGeometry.Space.firstChernComponentCycle_of_deltaDimension_eq D sQ hQ k _ hWdim]
    refine (Stacks.AlgebraicGeometry.Space.cycleClosedPushforward_yoneda_map_apply D j₀ hj₀ s₀ _ _ hβ x).symm.trans ?_
    have hB₂ := Stacks.AlgebraicGeometry.Space.cycleClosedPushforward_canonicalDivisorCycle_pullbackMeromorphicSection_of_iso D
      (yoneda.map j₀ ≫ sQ) hR₀ (W.subspace.ι ≫ sQ) hgW (Stacks.AlgebraicGeometry.Space.isIntegralSpace_yoneda _ _ _ R₀)
      W.isIntegralSpace ψ LW hLW tW htW hk₀ hk
    have hcc := Stacks.AlgebraicGeometry.Space.cycleClosedPushforward_cycleClosedPushforward D hQ.1 W.isClosedSubspace.1 hR₀.1
      (D.isDecentSpace_of_isGood sQ hQ) (Stacks.AlgebraicGeometry.Space.isDecentSpace_of_isGood D _ hgW) he₀
      (Stacks.AlgebraicGeometry.Space.isClosedImmersion_of_isIso D.site D.base D.base_mem e₀.hom) W.isClosedSubspace.2 hj₀
      (Stacks.AlgebraicGeometry.Space.canonicalDivisorCycleAt D (yoneda.map j₀ ≫ sQ) hR₀ (Stacks.AlgebraicGeometry.Space.isIntegralSpace_yoneda _ _ _ R₀) L₀
        hL₀ t₀ ht₀ hk₀).val
    exact (congrFun hcc _).symm.trans (congrFun (congrArg _ hB₂) _)

/-- **The component rule of the scheme cap product read off the cap product on `h_U`**: at an
integral closed subscheme `V` of δ-dimension `k + 1` it is a cycle on `V` rationally equivalent to
the component cycle of Stacks 02SO for `ℳ_U`, whose pushforward is the component cycle of the cap
product of Stacks 0EQJ on `h_U` at the corresponding integral closed subspace. -/
def _root_.Stacks.AlgebraicGeometry.Space.representedFirstChernRule
    [Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme D.site D.base D.base_mem).obj U).sheaf.obj
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme D.site D.base D.base_mem).obj U).ringCatSheaf.property
      (Stacks.AlgebraicGeometry.Space.representedZariskiModule D.site D.base D.base_mem U M)]
    (k : ℤ) : Stacks.Chow.FirstChernComponentCycleRule C s₀ k := fun V hV hDim =>
  haveI := hV
  (Stacks.AlgebraicGeometry.Space.exists_rationallyEquivalent_firstChernComponentCycleRule D sQ hQ s₀ hδ M hM V hDim).choose

/-- The cycle `representedFirstChernRule` at `V` is rationally equivalent to the component cycle
`firstChernComponentCycleRule` of `ℳ_U` at `V`, and its pushforward along `V.subschemeι` is the
component cycle `firstChernComponentCycle` of the cap product on `h_U` at the integral closed
subspace corresponding to the generic point of `V`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedFirstChernRule_spec
    [Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme D.site D.base D.base_mem).obj U).sheaf.obj
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme D.site D.base D.base_mem).obj U).ringCatSheaf.property
      (Stacks.AlgebraicGeometry.Space.representedZariskiModule D.site D.base D.base_mem U M)]
    {k : ℤ} (V : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme D.site D.base D.base_mem).obj U).IdealSheafData)
    [hV : IsIntegral V.subscheme]
    (hDim : Stacks.Chow.schemeDeltaDimension C (V.subschemeι ≫ s₀) = ((k + 1 : ℤ) : EInt)) :
      Stacks.Chow.RationallyEquivalent C (V.subschemeι ≫ s₀) k
        (Stacks.AlgebraicGeometry.Space.representedFirstChernRule D sQ hQ s₀ hδ M hM k V hV hDim)
        (Stacks.Chow.firstChernComponentCycleRule C s₀ k
          (Stacks.AlgebraicGeometry.Space.representedZariskiModule D.site D.base D.base_mem U M) V hV hDim) ∧
      ∀ x, AlgebraicCycle.map V.subschemeι
          (Stacks.Chow.relativeDimension C.dimensionFunction (V.subschemeι ≫ s₀))
          (Stacks.Chow.relativeDimension C.dimensionFunction s₀)
          (Stacks.AlgebraicGeometry.Space.representedFirstChernRule D sQ hQ s₀ hδ M hM k V hV hDim).val x =
        (Stacks.AlgebraicGeometry.Space.firstChernComponentCycle D sQ hQ k (Stacks.AlgebraicGeometry.Space.canonicalFirstChernRule D sQ hQ M hM k)
          ((Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.equivSchemePoints D.site D.base D.base_mem U).symm
            (Stacks.Chow.genericPointOf V hV))).val
          ((Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.equivSchemePoints D.site D.base D.base_mem U).symm x) :=
  (Stacks.AlgebraicGeometry.Space.exists_rationallyEquivalent_firstChernComponentCycleRule D sQ hQ s₀ hδ M hM V
    hDim).choose_spec

/-- **The cap product with the first Chern class on a represented space is the scheme cap
product.**  Let `h_U → B` be good with a δ-compatible scheme situation `s₀ : U → C.S` and `ℳ` an
invertible module on `h_U` whose reading `ℳ_U` on `U` is invertible.  For every `(k+1)`-cycle `β`
on `h_U` the class in `A_k(U)` of the cap product `c₁(ℳ) ∩ β` of Stacks 0EQJ at the canonical
choices, read on `U` through `Z_k(h_U) ≅ Z_k(U)`, is the cap product `c₁(ℳ_U) ∩ β` of Stacks 02SO
on the scheme. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.mk_cycleGroupEquivScheme_firstChernCapCycleMap
    [Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme D.site D.base D.base_mem).obj U).sheaf.obj
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme D.site D.base D.base_mem).obj U).ringCatSheaf.property
      (Stacks.AlgebraicGeometry.Space.representedZariskiModule D.site D.base D.base_mem U M)]
    (k : ℤ) (β : Stacks.AlgebraicGeometry.Space.CycleGroup D sQ (k + 1)) :
    (QuotientAddGroup.mk (Stacks.AlgebraicGeometry.Space.cycleGroupEquivScheme sQ s₀ hδ k
        (Stacks.AlgebraicGeometry.Space.firstChernCapCycleMap D sQ hQ k (Stacks.AlgebraicGeometry.Space.canonicalFirstChernRule D sQ hQ M hM k) β)) :
        Stacks.Chow.chowGroup C s₀ k) =
      Stacks.Chow.firstChernClassCapOfInvertible C s₀ k
        (Stacks.AlgebraicGeometry.Space.representedZariskiModule D.site D.base D.base_mem U M)
        (Stacks.AlgebraicGeometry.Space.cycleGroupEquivScheme sQ s₀ hδ (k + 1) β) := by
  classical
  have hcongr := Stacks.Chow.firstChernClassCap_congr C s₀ k
    (Stacks.AlgebraicGeometry.Space.representedFirstChernRule D sQ hQ s₀ hδ M hM k)
    (Stacks.Chow.firstChernComponentCycleRule C s₀ k
      (Stacks.AlgebraicGeometry.Space.representedZariskiModule D.site D.base D.base_mem U M))
    (fun V hV hDim => have := hV; (Stacks.AlgebraicGeometry.Space.representedFirstChernRule_spec D sQ hQ s₀ hδ M hM V hDim).1)
    (Stacks.AlgebraicGeometry.Space.cycleGroupEquivScheme sQ s₀ hδ (k + 1) β)
  refine Eq.trans ?_ hcongr
  change _ = QuotientAddGroup.mk ((Stacks.Chow.firstChernCapRule C s₀ k
    (Stacks.AlgebraicGeometry.Space.representedFirstChernRule D sQ hQ s₀ hδ M hM k)).extendCycleGroup
      (Stacks.AlgebraicGeometry.Space.cycleGroupEquivScheme sQ s₀ hδ (k + 1) β))
  congr 1
  refine Subtype.ext (Function.locallyFinsuppWithin.ext fun y => ?_)
  set e := Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.equivSchemePoints D.site D.base D.base_mem U
  rw [Stacks.Chow.IntegralComponentRule.extendCycleGroup_apply,
    Stacks.Chow.ComponentRule.extend_apply, Stacks.AlgebraicGeometry.Space.cycleGroupEquivScheme_apply,
    Stacks.AlgebraicGeometry.Space.firstChernCapCycleMap_apply, ← finsum_comp_equiv e.symm]
  refine finsum_congr fun x => ?_
  rw [Stacks.AlgebraicGeometry.Space.cycleGroupEquivScheme_apply]
  by_cases hβx : β.val (e.symm x) = 0
  · rw [hβx, zero_mul, zero_mul]
  · congr 1
    have hWd : Stacks.AlgebraicGeometry.Space.deltaDimension D sQ (e.symm x) = k + 1 := β.property.2 _ hβx
    have hDim : Stacks.Chow.schemeDeltaDimension C
        ((Stacks.Chow.integralComponentAt x).subschemeι ≫ s₀) = ((k + 1 : ℤ) : EInt) := by
      have h := hδ.deltaDimension_eq (e.symm x)
      rw [Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.schemeGenericPoint_equivSchemePoints_symm] at h
      rw [Stacks.Chow.schemeDeltaDimension_integralComponentAt, ← h, hWd]
    have := Stacks.Chow.isIntegral_integralComponentAt x
    symm
    change (Stacks.Chow.firstChernCapRule C s₀ k
        (Stacks.AlgebraicGeometry.Space.representedFirstChernRule D sQ hQ s₀ hδ M hM k)).totalize
          (Stacks.Chow.integralComponentAt x) y = _
    rw [Stacks.Chow.IntegralComponentRule.totalize_eq _ _ inferInstance hDim]
    refine ((Stacks.AlgebraicGeometry.Space.representedFirstChernRule_spec D sQ hQ s₀ hδ M hM _ hDim).2 y).trans ?_
    rw [Stacks.Chow.genericPointOf_integralComponentAt]

end Component

end AlgebraicGeometry.Space
