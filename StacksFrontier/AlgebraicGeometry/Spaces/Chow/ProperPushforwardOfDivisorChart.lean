module

public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.FlatChartSectionOrderTransport
public import StacksFrontier.AlgebraicGeometry.Spaces.ChartPrimeAffine
public import StacksFrontier.AlgebraicGeometry.Spaces.ModulePullbackChartFreeGenerator
public import StacksFrontier.AlgebraicGeometry.Spaces.ProperFiniteAffineChartFree
public import StacksFrontier.RingTheory.Length.FiniteAlgebraGenericRank
public import StacksFrontier.RingTheory.UniqueFactorizationDomain.HeightOneOrders
public import StacksFrontier.AlgebraicGeometry.Properties.Dimension
public import StacksFrontier.AlgebraicGeometry.Spaces.CodimensionZeroPoints
public import StacksFrontier.AlgebraicGeometry.Spaces.Decent.CodimensionZeroCriterion
public import StacksFrontier.AlgebraicGeometry.Spaces.GenericRationalFunctions
public import StacksFrontier.AlgebraicGeometry.Spaces.NormalizationFiniteness
public import StacksFrontier.AlgebraicGeometry.Spaces.CoherentGenericFreeChart
public import StacksFrontier.AlgebraicGeometry.Spaces.CoherentSubmoduleColimitNoetherian

/-!
# The pushforward of the divisor of a pulled-back section, on one chart

This file is the chart computation behind Stacks 0EQS. Let `f : X ⟶ Y` be a morphism of
algebraic spaces, `d` a cartesian square of affine étale charts of `f` with finite vertical
morphism `U → V`, `ℒ` an invertible `𝒪_Y`-module free over `V` and `s` a regular meromorphic
section of `ℒ`, and `e` a point of `V`. Writing the chart ratio of `s` over `V` as `a / b` with
`a, b` regular functions on `V`, the chart ratio of `f^*s` over `U` against the inverse image of
the generator is `f^♯a / f^♯b`, and both orders of vanishing read on the charts become orders of
vanishing in localizations of `A = Γ(V, 𝒪_V)` and `B = Γ(U, 𝒪_U)`, where the fibre formula
`Stacks.Length.finsum_primeResidueDegree_mul_ord_eq_mul_ord` applies.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open scoped nonZeroDivisors

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] Stacks.AlgebraicGeometry.Space.pointTopology

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Orders of vanishing at a point of an affine chart, read in a localization of its ring -/

section ChartOrder

variable {X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S hS X)
    (W : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X) (hW : IsAffine (Stacks.AlgebraicGeometry.Space.chartScheme W)) (w : Stacks.AlgebraicGeometry.Space.chartScheme W)

/-- The germ at a point of a chart, as a ring homomorphism out of the ring of the chart. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.chartGermHom : Stacks.AlgebraicGeometry.Space.chartRing B S hS X hX W →+* (Stacks.AlgebraicGeometry.Space.chartScheme W).presheaf.stalk w :=
  ((Stacks.AlgebraicGeometry.Space.chartScheme W).presheaf.germ ⊤ w trivial).hom

include hW in
/-- The local ring of an affine chart at a point is the localization of the ring of the chart at
the prime of the point. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isLocalization_stalk_chartPrimeAt :
    letI := (Stacks.AlgebraicGeometry.Space.chartGermHom B S hS hX W w).toAlgebra
    IsLocalization (Stacks.AlgebraicGeometry.Space.chartPrimeAt B S hS hX W w).primeCompl ((Stacks.AlgebraicGeometry.Space.chartScheme W).presheaf.stalk w) := by
  let : Algebra Γ(Stacks.AlgebraicGeometry.Space.chartScheme W, ⊤) ((Stacks.AlgebraicGeometry.Space.chartScheme W).presheaf.stalk w) :=
    ((Stacks.AlgebraicGeometry.Space.chartScheme W).presheaf.germ ⊤ w trivial).hom.toAlgebra
  have hU : IsAffineOpen (⊤ : (Stacks.AlgebraicGeometry.Space.chartScheme W).Opens) := isAffineOpen_top _
  have hw : w ∈ (⊤ : (Stacks.AlgebraicGeometry.Space.chartScheme W).Opens) := by simp
  have hloc₀ : IsLocalization.AtPrime ((Stacks.AlgebraicGeometry.Space.chartScheme W).presheaf.stalk w)
      (hU.primeIdealOf ⟨w, hw⟩).asIdeal :=
    hU.isLocalization_stalk ⟨w, hw⟩
  have hP : (hU.primeIdealOf ⟨w, hw⟩).asIdeal =
      Ideal.comap ((Stacks.AlgebraicGeometry.Space.chartScheme W).presheaf.germ ⊤ w trivial).hom
        (IsLocalRing.maximalIdeal ((Stacks.AlgebraicGeometry.Space.chartScheme W).presheaf.stalk w)) :=
    (IsLocalization.AtPrime.under_maximalIdeal ((Stacks.AlgebraicGeometry.Space.chartScheme W).presheaf.stalk w) _).symm
  have hSm : (hU.primeIdealOf ⟨w, hw⟩).asIdeal.primeCompl =
      (Ideal.comap ((Stacks.AlgebraicGeometry.Space.chartScheme W).presheaf.germ ⊤ w trivial).hom
        (IsLocalRing.maximalIdeal ((Stacks.AlgebraicGeometry.Space.chartScheme W).presheaf.stalk w))).primeCompl :=
    Submonoid.ext fun a => by simp only [Ideal.mem_primeCompl_iff, hP]
  have : IsLocalization (Ideal.comap ((Stacks.AlgebraicGeometry.Space.chartScheme W).presheaf.germ ⊤ w trivial).hom
        (IsLocalRing.maximalIdeal ((Stacks.AlgebraicGeometry.Space.chartScheme W).presheaf.stalk w))).primeCompl
      ((Stacks.AlgebraicGeometry.Space.chartScheme W).presheaf.stalk w) := by
    rw [← hSm]
    exact hloc₀
  exact this

include hW in
/-- The order of vanishing at a point of an affine chart is the order of vanishing in the
localization of the ring of the chart at the prime of the point. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.ord_germ_eq_ord_localization (a : Stacks.AlgebraicGeometry.Space.chartRing B S hS X hX W) :
    Ring.ord ((Stacks.AlgebraicGeometry.Space.chartScheme W).presheaf.stalk w) (Stacks.AlgebraicGeometry.Space.chartGermHom B S hS hX W w a) =
      Ring.ord (Localization.AtPrime (Stacks.AlgebraicGeometry.Space.chartPrimeAt B S hS hX W w))
        (algebraMap _ (Localization.AtPrime (Stacks.AlgebraicGeometry.Space.chartPrimeAt B S hS hX W w)) a) := by
  let := (Stacks.AlgebraicGeometry.Space.chartGermHom B S hS hX W w).toAlgebra
  have := Stacks.AlgebraicGeometry.Space.isLocalization_stalk_chartPrimeAt B S hS hX W hW w
  let e := IsLocalization.algEquiv (Stacks.AlgebraicGeometry.Space.chartPrimeAt B S hS hX W w).primeCompl
    (Localization.AtPrime (Stacks.AlgebraicGeometry.Space.chartPrimeAt B S hS hX W w)) ((Stacks.AlgebraicGeometry.Space.chartScheme W).presheaf.stalk w)
  have he : e (algebraMap _ _ a) = Stacks.AlgebraicGeometry.Space.chartGermHom B S hS hX W w a := e.commutes a
  rw [← he]
  exact Stacks.RingTheory.HeightOneOrders.ord_ringEquiv e.toRingEquiv _

end ChartOrder

section ChartReading

attribute [local instance] Stacks.AlgebraicGeometry.Space.chartMeromorphicFunctionAlgebra

variable (Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) (W : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj) (hW : IsAffine (Stacks.AlgebraicGeometry.Space.chartScheme W))
    (hK : IsFractionRing ((Stacks.AlgebraicGeometry.Space.structurePresheaf B S hS Y.obj).obj (op W))
      ((Stacks.AlgebraicGeometry.Space.meromorphicFunctionSheaf B S hS Y.obj Y.property).obj.obj (op W)))
    (w : Stacks.AlgebraicGeometry.Space.chartScheme W)
    [IsNoetherianRing ((Stacks.AlgebraicGeometry.Space.chartScheme W).presheaf.stalk w)]
    [Ring.KrullDimLE 1 ((Stacks.AlgebraicGeometry.Space.chartScheme W).presheaf.stalk w)]

/-- The order of vanishing of a fraction of regular functions read at a point of an affine chart:
for `a, b` nonzerodivisors of `Γ(W, 𝒪_W)`, the order of vanishing at `w` of the reading of `a / b`
is the difference of the orders of vanishing of `a` and `b` in the localization of `Γ(W, 𝒪_W)` at
the prime of `w`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.ordTotalFracInt_chartPointMeromorphicMap_mul_eq (a b : Stacks.AlgebraicGeometry.Space.chartRing B S hS Y.obj Y.property W)
    (ha : a ∈ (Stacks.AlgebraicGeometry.Space.chartRing B S hS Y.obj Y.property W)⁰) (hb : b ∈
        (Stacks.AlgebraicGeometry.Space.chartRing B S hS Y.obj Y.property W)⁰)
    (c : (Stacks.AlgebraicGeometry.Space.meromorphicFunctionSheaf B S hS Y.obj Y.property).obj.obj (op W))
    (hc : c * algebraMap ((Stacks.AlgebraicGeometry.Space.structurePresheaf B S hS Y.obj).obj (op W)) _ b =
      algebraMap ((Stacks.AlgebraicGeometry.Space.structurePresheaf B S hS Y.obj).obj (op W)) _ a)
    (hu : IsUnit (Stacks.AlgebraicGeometry.Space.chartPointMeromorphicMap B S hS Y W hW hK w c)) :
    Stacks.Ring.ordTotalFracInt ((Stacks.AlgebraicGeometry.Space.chartScheme W).presheaf.stalk w)
        (Stacks.AlgebraicGeometry.Space.chartPointMeromorphicMap B S hS Y W hW hK w c) hu =
      ((Ring.ord (Localization.AtPrime (Stacks.AlgebraicGeometry.Space.chartPrimeAt B S hS Y.property W w))
          (algebraMap _ (Localization.AtPrime (Stacks.AlgebraicGeometry.Space.chartPrimeAt B S hS Y.property W w)) a)).toNat : ℤ) -
        ((Ring.ord (Localization.AtPrime (Stacks.AlgebraicGeometry.Space.chartPrimeAt B S hS Y.property W w))
          (algebraMap _ (Localization.AtPrime (Stacks.AlgebraicGeometry.Space.chartPrimeAt B S hS Y.property W w))
              b)).toNat : ℤ) := by
  have := hW
  have hga : Stacks.AlgebraicGeometry.Space.chartGermHom B S hS Y.property W w a ∈ ((Stacks.AlgebraicGeometry.Space.chartScheme W).presheaf.stalk w)⁰ :=
    (Stacks.AlgebraicGeometry.Scheme.nonZeroDivisors_le_comap_germ_top (Stacks.AlgebraicGeometry.Space.chartScheme W) w ha)
  have hgb : Stacks.AlgebraicGeometry.Space.chartGermHom B S hS Y.property W w b ∈ ((Stacks.AlgebraicGeometry.Space.chartScheme W).presheaf.stalk w)⁰ :=
    (Stacks.AlgebraicGeometry.Scheme.nonZeroDivisors_le_comap_germ_top (Stacks.AlgebraicGeometry.Space.chartScheme W) w hb)
  have hua : IsUnit (algebraMap ((Stacks.AlgebraicGeometry.Space.chartScheme W).presheaf.stalk w)
      (FractionRing ((Stacks.AlgebraicGeometry.Space.chartScheme W).presheaf.stalk w)) (Stacks.AlgebraicGeometry.Space.chartGermHom B S hS Y.property W w a)) :=
    IsLocalization.map_units _ ⟨_, hga⟩
  have hub : IsUnit (algebraMap ((Stacks.AlgebraicGeometry.Space.chartScheme W).presheaf.stalk w)
      (FractionRing ((Stacks.AlgebraicGeometry.Space.chartScheme W).presheaf.stalk w)) (Stacks.AlgebraicGeometry.Space.chartGermHom B S hS Y.property W w b)) :=
    IsLocalization.map_units _ ⟨_, hgb⟩
  have hread : Stacks.AlgebraicGeometry.Space.chartPointMeromorphicMap B S hS Y W hW hK w c *
      algebraMap ((Stacks.AlgebraicGeometry.Space.chartScheme W).presheaf.stalk w)
        (FractionRing ((Stacks.AlgebraicGeometry.Space.chartScheme W).presheaf.stalk w)) (Stacks.AlgebraicGeometry.Space.chartGermHom B S hS Y.property W w b) =
      algebraMap ((Stacks.AlgebraicGeometry.Space.chartScheme W).presheaf.stalk w)
        (FractionRing ((Stacks.AlgebraicGeometry.Space.chartScheme W).presheaf.stalk w)) (Stacks.AlgebraicGeometry.Space.chartGermHom B S hS Y.property W
            w a) := by
    rw [show Stacks.AlgebraicGeometry.Space.chartGermHom B S hS Y.property W w b =
        ((Stacks.AlgebraicGeometry.Space.chartScheme W).presheaf.germ ⊤ w trivial).hom b
        from rfl, show Stacks.AlgebraicGeometry.Space.chartGermHom B S hS Y.property W w a =
          ((Stacks.AlgebraicGeometry.Space.chartScheme W).presheaf.germ ⊤ w trivial).hom a from rfl,
      ← Stacks.AlgebraicGeometry.Space.chartPointMeromorphicMap_algebraMap B S hS Y W hW hK w b,
      ← Stacks.AlgebraicGeometry.Space.chartPointMeromorphicMap_algebraMap B S hS Y W hW hK w a, ← map_mul, hc]
  have key := (Stacks.Ring.ordTotalFracInt_congr ((Stacks.AlgebraicGeometry.Space.chartScheme W).presheaf.stalk w)
    (K := FractionRing ((Stacks.AlgebraicGeometry.Space.chartScheme W).presheaf.stalk w)) (hu.mul hub) hua hread).symm.trans
    (Stacks.Ring.ordTotalFracInt_mul ((Stacks.AlgebraicGeometry.Space.chartScheme W).presheaf.stalk w) _ _ hu hub)
  rw [Stacks.Ring.ordTotalFracInt_algebraMap ((Stacks.AlgebraicGeometry.Space.chartScheme W).presheaf.stalk w) _ hga,
    Stacks.Ring.ordTotalFracInt_algebraMap ((Stacks.AlgebraicGeometry.Space.chartScheme W).presheaf.stalk w) _ hgb,
    Stacks.AlgebraicGeometry.Space.ord_germ_eq_ord_localization B S hS Y.property W hW w a,
    Stacks.AlgebraicGeometry.Space.ord_germ_eq_ord_localization B S hS Y.property W hW w b] at key
  omega

end ChartReading


/-! ### The order of vanishing of a section, read on a trivializing affine chart -/

section SectionOrderChart

attribute [local instance] Stacks.AlgebraicGeometry.Space.chartMeromorphicFunctionAlgebra

variable (Z : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) (hdec : Stacks.AlgebraicGeometry.Space.IsDecentSpace B S hS Z.obj)
    (hInt : Stacks.AlgebraicGeometry.Space.IsIntegralSpace B S hS Z.obj)
    (hN : Stacks.AlgebraicGeometry.Space.HasEtaleLocalProperty B S hS Z.obj (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))

include hInt hN in
/-- The order of vanishing of a meromorphic section along a prime divisor, on an affine chart
trivializing the module, as a difference of lengths: if over the affine étale chart `V` the chart
ratio of `t` is `a / b` for nonzerodivisors `a, b` of `Γ(V, 𝒪_V)`, and `v` is a point of `V` over
the generic point of the prime divisor `P`, then `ord_{P, ℳ}(t)` is the difference of the orders
of vanishing of `a` and `b` in the localization of `Γ(V, 𝒪_V)` at the prime of `v`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.orderOfVanishingSection_eq_ord_sub_ord_of_chart (P : Stacks.AlgebraicGeometry.Space.PrimeDivisor B S hS Z.obj)
    (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS Z.obj Z.property) (hM : Stacks.AlgebraicGeometry.Space.IsInvertibleModule (B := B) Z M)
    (t : Stacks.AlgebraicGeometry.Space.MeromorphicSection.{u, u} B S hS Z.obj Z.property M)
    (ht : Stacks.AlgebraicGeometry.Space.IsRegularMeromorphicSection.{u, u} B S hS Z.obj Z.property M t)
    (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Z.obj) (hV : IsAffine (Stacks.AlgebraicGeometry.Space.chartScheme V))
    (e : (W : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Z.obj) → (W ⟶ V) → M.val.obj (op W))
    (hecompat : ∀ (W W' : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Z.obj) (k : W ⟶ V) (g : W' ⟶ W),
      (M.val.map g.op).hom (e W k) = e W' (g ≫ k))
    (hebij : ∀ (W : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Z.obj) (k : W ⟶ V),
      Function.Bijective fun r : Stacks.AlgebraicGeometry.Space.chartRing B S hS Z.obj Z.property W ↦ r • e W k)
    (v : Stacks.AlgebraicGeometry.Space.chartScheme V) (hv : Stacks.AlgebraicGeometry.Space.chartSchemeToPoints B S hS Z.obj V v = P.genericPoint B S hS Z.obj)
    (a b : Stacks.AlgebraicGeometry.Space.chartRing B S hS Z.obj Z.property V) (ha : a ∈ (Stacks.AlgebraicGeometry.Space.chartRing B S hS Z.obj Z.property V)⁰)
    (hb : b ∈ (Stacks.AlgebraicGeometry.Space.chartRing B S hS Z.obj Z.property V)⁰)
    (c : (Stacks.AlgebraicGeometry.Space.meromorphicFunctionSheaf B S hS Z.obj Z.property).obj.obj (op V))
    (hct : Stacks.AlgebraicGeometry.Space.chartRatio B S hS Z.obj Z.property M V e hecompat hebij t = c)
    (hc : c * algebraMap ((Stacks.AlgebraicGeometry.Space.structurePresheaf B S hS Z.obj).obj (op V)) _ b =
      algebraMap ((Stacks.AlgebraicGeometry.Space.structurePresheaf B S hS Z.obj).obj (op V)) _ a) :
    haveI : ∀ W : Stacks.AlgebraicGeometry.Space.PrimeDivisor B S hS Z.obj,
        Nontrivial ↥(W.genericHenselianLocalRing B S hS Z.property hdec) := fun W =>
      W.nontrivial_genericHenselianLocalRing B S hS Z.property hdec hInt hN
    haveI : ∀ W : Stacks.AlgebraicGeometry.Space.PrimeDivisor B S hS Z.obj,
        IsNoetherianRing ↥(W.genericHenselianLocalRing B S hS Z.property hdec) := fun W =>
      W.isNoetherianRing_genericHenselianLocalRing B S hS Z.property hdec hInt hN
    haveI : ∀ W : Stacks.AlgebraicGeometry.Space.PrimeDivisor B S hS Z.obj,
        Ring.KrullDimLE 1 ↥(W.genericHenselianLocalRing B S hS Z.property hdec) := fun W =>
      W.krullDimLE_genericHenselianLocalRing B S hS Z.property hdec hInt hN
    Stacks.AlgebraicGeometry.Space.orderOfVanishingSection.{u, u} B S hS Z.property hdec P M t
        (P.canonicalLocalRatio B S hS Z.property hdec M hM hInt hN) =
      ((Ring.ord (Localization.AtPrime (Stacks.AlgebraicGeometry.Space.chartPrimeAt B S hS Z.property V v))
          (algebraMap _ (Localization.AtPrime (Stacks.AlgebraicGeometry.Space.chartPrimeAt B S hS Z.property V v)) a)).toNat : ℤ) -
        ((Ring.ord (Localization.AtPrime (Stacks.AlgebraicGeometry.Space.chartPrimeAt B S hS Z.property V v))
          (algebraMap _ (Localization.AtPrime (Stacks.AlgebraicGeometry.Space.chartPrimeAt B S hS Z.property V v))
              b)).toNat : ℤ) := by
  have hwa := Stacks.AlgebraicGeometry.Space.localRingDimension_eq_zero_of_mem_weaklyAssociatedPointsOfSpace_of_isIntegralSpace
    B S hS Z.property hInt
  have hfin :=
    Stacks.AlgebraicGeometry.Space.hasLocallyFiniteIrreducibleComponents_of_isLocallyNoetherian B S hS Z.obj Z.property hN
  have : IsLocallyNoetherian (Stacks.AlgebraicGeometry.Space.chartScheme V) := Stacks.AlgebraicGeometry.Space.isLocallyNoetherian_chartScheme B S hS (X := Z) hN V
  have : Ring.KrullDimLE 1 ((Stacks.AlgebraicGeometry.Space.chartScheme V).presheaf.stalk v) :=
    P.krullDimLE_chartStalk B S hS Z.property hdec V v hv
  have hcu := IsUnit.map
    (Stacks.AlgebraicGeometry.Space.chartPointMeromorphicMap B S hS Z V hV
      (Stacks.AlgebraicGeometry.Space.isFractionRing_meromorphicFunctionSheaf_obj B S hS Z hwa hfin V hV) v)
    (Stacks.AlgebraicGeometry.Space.isUnit_chartRatio_of_isRegularMeromorphicSection B S hS Z hwa hfin M V hV e hecompat hebij
      t ht)
  have hcu' : IsUnit (Stacks.AlgebraicGeometry.Space.chartPointMeromorphicMap B S hS Z V hV
      (Stacks.AlgebraicGeometry.Space.isFractionRing_meromorphicFunctionSheaf_obj B S hS Z hwa hfin V hV) v c) := by
    rw [← hct]
    exact hcu
  rw [P.orderOfVanishingSection_canonicalLocalRatio_eq_ordTotalFracInt B S hS hdec hInt hN hwa hfin
    M hM t ht V hV e hecompat hebij v hv hcu,
    Stacks.Ring.ordTotalFracInt_congr _ hcu hcu' (congrArg _ hct)]
  exact Stacks.AlgebraicGeometry.Space.ordTotalFracInt_chartPointMeromorphicMap_mul_eq B S hS Z V hV
    (Stacks.AlgebraicGeometry.Space.isFractionRing_meromorphicFunctionSheaf_obj B S hS Z hwa hfin V hV) v a b ha hb c hc hcu'

end SectionOrderChart

/-! ### Generic points of charts and minimal primes of their rings -/

section ChartGeneric

variable {X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S hS X)

/-- On an affine chart, the prime of a point is minimal exactly when the point is a generic
point of an irreducible component of the chart. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartPrimeAt_mem_minimalPrimes_iff (W : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X)
    (hW : IsAffine (Stacks.AlgebraicGeometry.Space.chartScheme W)) (w : Stacks.AlgebraicGeometry.Space.chartScheme W) :
    Stacks.AlgebraicGeometry.Space.chartPrimeAt B S hS hX W w ∈ minimalPrimes (Stacks.AlgebraicGeometry.Space.chartRing B S hS X hX W) ↔
      w ∈ genericPoints (Stacks.AlgebraicGeometry.Space.chartScheme W) := by
  let := (Stacks.AlgebraicGeometry.Space.chartGermHom B S hS hX W w).toAlgebra
  have : IsLocalization.AtPrime ((Stacks.AlgebraicGeometry.Space.chartScheme W).presheaf.stalk w) (Stacks.AlgebraicGeometry.Space.chartPrimeAt B S hS hX W w) :=
    Stacks.AlgebraicGeometry.Space.isLocalization_stalk_chartPrimeAt B S hS hX W hW w
  rw [← Stacks.AlgebraicGeometry.ringKrullDim_stalk_eq_zero_iff_mem_genericPoints,
    IsLocalization.AtPrime.ringKrullDim_eq_height (Stacks.AlgebraicGeometry.Space.chartPrimeAt B S hS hX W w)
      ((Stacks.AlgebraicGeometry.Space.chartScheme W).presheaf.stalk w), ← Ideal.height_eq_zero_iff]
  exact ⟨fun h => by rw [h]; rfl, fun h => by exact_mod_cast h⟩

include hX in
/-- A point of an étale chart lies over a point of codimension zero exactly when it is a generic
point of an irreducible component of the chart (Stacks 0BAQ). -/
theorem _root_.Stacks.AlgebraicGeometry.Space.localRingDimension_chartSchemeToPoints_eq_zero_iff (W : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X)
    (w : Stacks.AlgebraicGeometry.Space.chartScheme W) :
    Stacks.AlgebraicGeometry.Space.localRingDimension B S hS (Stacks.AlgebraicGeometry.Space.chartSchemeToPoints B S hS X W w) = 0 ↔
      w ∈ genericPoints (Stacks.AlgebraicGeometry.Space.chartScheme W) := by
  have hEt : Stacks.AlgebraicGeometry.Space.IsEtale B S hS W.obj.hom :=
    (Stacks.AlgebraicGeometry.Space.isEtale_iff_presheaf_of_yoneda B S hS W.obj.hom).mpr W.property
  refine ⟨fun h => (Stacks.AlgebraicGeometry.Space.localRingDimension_eq_zero_iff_all_etale_genericPoints B S hS hX _).mp h
    W.obj.left W.obj.hom w hEt (Stacks.AlgebraicGeometry.Space.chartPoint_chartSchemeToPoints B S hS (X := ⟨X, hX⟩) W w),
    fun h => ?_⟩
  exact (Stacks.AlgebraicGeometry.Space.localRingDimension_eq_zero_iff_exists_etale_genericPoint B S hS hX _).mpr
    ⟨W.obj.left, W.obj.hom, w, hEt, Stacks.AlgebraicGeometry.Space.chartPoint_chartSchemeToPoints B S hS (X := ⟨X, hX⟩) W w, h⟩

/-- On an integral algebraic space, a point of an étale chart lies over the generic point exactly
when it is a generic point of an irreducible component of the chart. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartSchemeToPoints_eq_genericPoint_iff (hInt : Stacks.AlgebraicGeometry.Space.IsIntegralSpace B S hS X)
    (W : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X) (w : Stacks.AlgebraicGeometry.Space.chartScheme W) :
    Stacks.AlgebraicGeometry.Space.chartSchemeToPoints B S hS X W w = Stacks.AlgebraicGeometry.Space.genericPoint B S hS hX hInt ↔
      w ∈ genericPoints (Stacks.AlgebraicGeometry.Space.chartScheme W) := by
  rw [← Stacks.AlgebraicGeometry.Space.localRingDimension_chartSchemeToPoints_eq_zero_iff B S hS hX W w,
    ← Stacks.AlgebraicGeometry.Space.mem_genericPoints_iff_localRingDimension_eq_zero B S hS hX hInt.2.1]
  let : QuasiSober (Stacks.AlgebraicGeometry.Space.points B S hS X) := Stacks.AlgebraicGeometry.Space.quasiSober_points_of_isDecentSpace B S hS hX hInt.2.1
  let : IrreducibleSpace (Stacks.AlgebraicGeometry.Space.points B S hS X) := hInt.2.2
  let : T0Space (Stacks.AlgebraicGeometry.Space.points B S hS X) := Stacks.AlgebraicGeometry.Space.t0Space_points_of_isDecentSpace B S hS hX hInt.2.1
  rw [genericPoints_eq_singleton]
  rfl

omit hX in
/-- The ring of an étale chart of an integral algebraic space is reduced. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isReduced_chartRing_of_isIntegralSpace (Z : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (hInt : Stacks.AlgebraicGeometry.Space.IsIntegralSpace B S hS Z.obj) (W : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Z.obj) :
    _root_.IsReduced (Stacks.AlgebraicGeometry.Space.chartRing B S hS Z.obj Z.property W) := by
  have hred : IsReduced (Stacks.AlgebraicGeometry.Space.chartScheme W) :=
    (Stacks.AlgebraicGeometry.Space.exists_atlas_iff_forall_etale B S hS Z.obj (fun V : Scheme.{u} => IsReduced V) Z.property).mp
      (Stacks.AlgebraicGeometry.Space.IsIntegralSpace.hasEtaleLocalProperty_isReduced B S hS Z.obj hInt) W.obj.left W.obj.hom
      W.property
  exact @IsReduced.component_reduced _ hred ⊤

omit hX in
/-- Minimal primes of the chart of `X` lie over minimal primes of the chart of `Y`, along a chart
diagram over a morphism of integral algebraic spaces carrying the generic point to the generic
point. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.comap_mem_minimalPrimes_chartDiagramRestrict {Z Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}
    (hZint : Stacks.AlgebraicGeometry.Space.IsIntegralSpace B S hS Z.obj) (hYint : Stacks.AlgebraicGeometry.Space.IsIntegralSpace B S hS Y.obj) (f : Z ⟶ Y)
    (hgen : Stacks.AlgebraicGeometry.Space.pointsMap B S hS Z.obj f.hom (Stacks.AlgebraicGeometry.Space.genericPoint B S hS Z.property hZint) =
      Stacks.AlgebraicGeometry.Space.genericPoint B S hS Y.property hYint)
    (d : Stacks.AlgebraicGeometry.Space.ChartDiagram B S hS Z.obj Y.obj f.hom) (hU : IsAffine (Stacks.AlgebraicGeometry.Space.chartScheme d.U))
    (hV : IsAffine (Stacks.AlgebraicGeometry.Space.chartScheme d.V)) :
    ∀ Q ∈ minimalPrimes (Stacks.AlgebraicGeometry.Space.chartRing B S hS Z.obj Z.property d.U),
      Q.comap (Stacks.AlgebraicGeometry.Space.chartDiagramRestrict B S hS f d) ∈ minimalPrimes (Stacks.AlgebraicGeometry.Space.chartRing B S hS Y.obj Y.property
          d.V) := by
  intro Q hQ
  have : Q.IsPrime := hQ.1.1
  obtain ⟨w, hw⟩ := (Stacks.AlgebraicGeometry.Space.bijective_chartPrimeAt B S hS Z.property d.U hU).2 ⟨Q, inferInstance⟩
  have hQw : Stacks.AlgebraicGeometry.Space.chartPrimeAt B S hS Z.property d.U w = Q := congrArg PrimeSpectrum.asIdeal hw
  subst hQw
  rw [Stacks.AlgebraicGeometry.Space.comap_chartPrimeAt B S hS f d w, Stacks.AlgebraicGeometry.Space.chartPrimeAt_mem_minimalPrimes_iff B S hS Y.property d.V hV,
    ← Stacks.AlgebraicGeometry.Space.chartSchemeToPoints_eq_genericPoint_iff B S hS Y.property hYint,
    Stacks.AlgebraicGeometry.Space.chartSchemeToPoints_map_chartDiagram B S hS d w,
    (Stacks.AlgebraicGeometry.Space.chartSchemeToPoints_eq_genericPoint_iff B S hS Z.property hZint d.U w).mpr
      ((Stacks.AlgebraicGeometry.Space.chartPrimeAt_mem_minimalPrimes_iff B S hS Z.property d.U hU w).mp hQ), hgen]

/-- The localization of the ring of an affine chart at the prime of a point has the Krull
dimension of the local ring of the chart at that point. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.krullDimLE_localization_chartPrimeAt (W : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X)
    (hW : IsAffine (Stacks.AlgebraicGeometry.Space.chartScheme W)) (w : Stacks.AlgebraicGeometry.Space.chartScheme W) (n : ℕ)
    [Ring.KrullDimLE n ((Stacks.AlgebraicGeometry.Space.chartScheme W).presheaf.stalk w)] :
    Ring.KrullDimLE n (Localization.AtPrime (Stacks.AlgebraicGeometry.Space.chartPrimeAt B S hS hX W w)) := by
  let := (Stacks.AlgebraicGeometry.Space.chartGermHom B S hS hX W w).toAlgebra
  have := Stacks.AlgebraicGeometry.Space.isLocalization_stalk_chartPrimeAt B S hS hX W hW w
  rw [Ring.krullDimLE_iff, ringKrullDim_eq_of_ringEquiv (IsLocalization.algEquiv
    (Stacks.AlgebraicGeometry.Space.chartPrimeAt B S hS hX W w).primeCompl (Localization.AtPrime (Stacks.AlgebraicGeometry.Space.chartPrimeAt B S hS hX W w))
    ((Stacks.AlgebraicGeometry.Space.chartScheme W).presheaf.stalk w)).toRingEquiv]
  exact Ring.krullDimLE_iff.mp ‹_›

omit hX in
/-- Pullbacks of meromorphic functions are defined along a morphism of integral algebraic spaces
carrying the generic point to the generic point (Stacks 0EN9, part (1)). -/
theorem _root_.Stacks.AlgebraicGeometry.Space.pullbacksMeromorphicSections_of_genericPoint {Z Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}
    (hZint : Stacks.AlgebraicGeometry.Space.IsIntegralSpace B S hS Z.obj) (hYint : Stacks.AlgebraicGeometry.Space.IsIntegralSpace B S hS
        Y.obj) (f : Z.obj ⟶ Y.obj)
    (hgen : Stacks.AlgebraicGeometry.Space.pointsMap B S hS Z.obj f (Stacks.AlgebraicGeometry.Space.genericPoint B S hS Z.property hZint) =
      Stacks.AlgebraicGeometry.Space.genericPoint B S hS Y.property hYint) :
    Stacks.AlgebraicGeometry.Space.PullbacksMeromorphicSections B S hS f := by
  refine Stacks.AlgebraicGeometry.Space.pullbacksMeromorphicSections_of_mapsTo_codimensionZero B S hS f fun x hx => ?_
  have h0 := Stacks.AlgebraicGeometry.Space.localRingDimension_eq_zero_of_mem_weaklyAssociatedPointsOfSpace_of_isIntegralSpace
    B S hS Z.property hZint x hx
  let : QuasiSober (Stacks.AlgebraicGeometry.Space.points B S hS
      Z.obj) := Stacks.AlgebraicGeometry.Space.quasiSober_points_of_isDecentSpace B S hS Z.property hZint.2.1
  let : IrreducibleSpace (Stacks.AlgebraicGeometry.Space.points B S hS Z.obj) := hZint.2.2
  let : T0Space (Stacks.AlgebraicGeometry.Space.points B S hS Z.obj) := Stacks.AlgebraicGeometry.Space.t0Space_points_of_isDecentSpace B S hS Z.property hZint.2.1
  let : QuasiSober (Stacks.AlgebraicGeometry.Space.points B S hS
      Y.obj) := Stacks.AlgebraicGeometry.Space.quasiSober_points_of_isDecentSpace B S hS Y.property hYint.2.1
  let : IrreducibleSpace (Stacks.AlgebraicGeometry.Space.points B S hS Y.obj) := hYint.2.2
  let : T0Space (Stacks.AlgebraicGeometry.Space.points B S hS Y.obj) := Stacks.AlgebraicGeometry.Space.t0Space_points_of_isDecentSpace B S hS Y.property hYint.2.1
  have hx : x = Stacks.AlgebraicGeometry.Space.genericPoint B S hS Z.property hZint := by
    have := (Stacks.AlgebraicGeometry.Space.mem_genericPoints_iff_localRingDimension_eq_zero B S hS Z.property hZint.2.1 x).mpr h0
    rwa [genericPoints_eq_singleton] at this
  rw [hx, hgen, ← Stacks.AlgebraicGeometry.Space.mem_genericPoints_iff_localRingDimension_eq_zero B S hS Y.property hYint.2.1,
    genericPoints_eq_singleton]
  rfl

end ChartGeneric

/-! ### The chart identity -/

section ChartIdentity

attribute [local instance] Stacks.AlgebraicGeometry.Space.chartMeromorphicFunctionAlgebra

/-- A finite sum in `ℕ∞` of finite products, read in `ℤ`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.finsum_mem_natCast_mul_toNat_eq {ι : Type*} {s : Set ι} (hs : s.Finite) (n : ι → ℕ)
    (m : ι → ℕ∞) {K : ℕ∞} (hK : K ≠ ⊤) (h : ∑ᶠ i ∈ s, (n i : ℕ∞) * m i = K) :
    ∑ᶠ i ∈ s, (n i : ℤ) * ((m i).toNat : ℤ) = (K.toNat : ℤ) := by
  classical
  rw [finsum_mem_eq_finite_toFinset_sum _ hs] at h ⊢
  have hterm : ∀ i ∈ hs.toFinset, (n i : ℕ∞) * m i ≠ ⊤ := fun i hi =>
    ne_top_of_le_ne_top (h ▸ hK) (Finset.single_le_sum (f := fun i => (n i : ℕ∞) * m i)
      (fun _ _ => zero_le) hi)
  rw [← h, ENat.toNat_sum hterm, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENat.toNat_mul, ENat.toNat_natCast, Nat.cast_mul]

/-- A ring map into a reduced ring whose contraction preserves minimal primes preserves
nonzerodivisors. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.map_mem_nonZeroDivisors_of_comap_mem_minimalPrimes {R T : Type*} [CommRing R]
    [CommRing T] [_root_.IsReduced T] (φ : R →+* T)
    (hmin : ∀ Q ∈ minimalPrimes T, Q.comap φ ∈ minimalPrimes R) {x : R} (hx : x ∈ R⁰) :
    φ x ∈ T⁰ :=
  Stacks.Length.mem_nonZeroDivisors_of_forall_notMem_minimalPrimes fun Q hQ hxQ =>
    notMem_nonZeroDivisors_of_mem_mem_minimalPrimes (show x ∈ Q.comap φ from hxQ) (hmin Q hQ) hx

variable {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hfm : Stacks.AlgebraicGeometry.Space.PullbacksMeromorphicSections B S hS f.hom)
    (d : Stacks.AlgebraicGeometry.Space.ChartDiagram B S hS X.obj Y.obj f.hom) (hU : IsAffine (Stacks.AlgebraicGeometry.Space.chartScheme d.U))
    (hV : IsAffine (Stacks.AlgebraicGeometry.Space.chartScheme d.V))
    (hKU : IsFractionRing ((Stacks.AlgebraicGeometry.Space.structurePresheaf B S hS X.obj).obj (op d.U))
      ((Stacks.AlgebraicGeometry.Space.meromorphicFunctionSheaf B S hS X.obj X.property).obj.obj (op d.U)))
    (hKV : IsFractionRing ((Stacks.AlgebraicGeometry.Space.structurePresheaf B S hS Y.obj).obj (op d.V))
      ((Stacks.AlgebraicGeometry.Space.meromorphicFunctionSheaf B S hS Y.obj Y.property).obj.obj (op d.V)))

include hU hV in
/-- The chart identity of Stacks 0EQS, in the rings of the charts. Let `d` be a square of
affine étale charts over `f` with finite vertical morphism `g : U → V`, and `e` a point of `V`.
Write `A = Γ(V, 𝒪_V)`, `B = Γ(U, 𝒪_U)`, `φ : A → B` and `𝔭 ⊂ A` for the prime of `e`, and
assume `B` reduced with its minimal primes over minimal primes of `A`, `A_𝔭` reduced of
dimension at most one, and `B` of generic rank `deg` over `A` at the minimal primes inside `𝔭`.
For nonzerodivisors `a, b` of `A`,

`∑_{g(w) = e} [κ(w) : κ(e)] · (ord_{B_w}(φ a) - ord_{B_w}(φ b)) =
  deg · (ord_{A_𝔭}(a) - ord_{A_𝔭}(b))`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.finsum_primeResidueDegree_mul_ord_sub_eq
    (hfinite : _root_.AlgebraicGeometry.IsFinite ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map d.g))
    [IsNoetherianRing (Stacks.AlgebraicGeometry.Space.chartRing B S hS Y.obj Y.property d.V)]
    (e : Stacks.AlgebraicGeometry.Space.chartScheme d.V)
    [_root_.IsReduced (Stacks.AlgebraicGeometry.Space.chartRing B S hS X.obj X.property d.U)]
    (hmin : ∀ Q ∈ minimalPrimes (Stacks.AlgebraicGeometry.Space.chartRing B S hS X.obj X.property d.U),
      Q.comap (Stacks.AlgebraicGeometry.Space.chartDiagramRestrict B S hS f d) ∈
          minimalPrimes (Stacks.AlgebraicGeometry.Space.chartRing B S hS Y.obj Y.property d.V))
    [_root_.IsReduced (Localization.AtPrime (Stacks.AlgebraicGeometry.Space.chartPrimeAt B S hS Y.property d.V e))]
    [Ring.KrullDimLE 1 (Localization.AtPrime (Stacks.AlgebraicGeometry.Space.chartPrimeAt B S hS Y.property d.V e))]
    (deg : ℕ)
    (hrank : letI := (Stacks.AlgebraicGeometry.Space.chartDiagramRestrict B S hS f d).toAlgebra
      ∀ P : PrimeSpectrum (Stacks.AlgebraicGeometry.Space.chartRing B S hS Y.obj Y.property d.V), P.asIdeal ∈ minimalPrimes _ →
        P.asIdeal ≤ Stacks.AlgebraicGeometry.Space.chartPrimeAt B S hS Y.property d.V e →
        Module.length (Localization.AtPrime P.asIdeal)
            (LocalizedModule P.asIdeal.primeCompl (Stacks.AlgebraicGeometry.Space.chartRing B S hS X.obj X.property d.U)) =
          deg * Module.length (Localization.AtPrime P.asIdeal)
            (LocalizedModule P.asIdeal.primeCompl (Stacks.AlgebraicGeometry.Space.chartRing B S hS Y.obj Y.property d.V)))
    (hfinw : {w : Stacks.AlgebraicGeometry.Space.chartScheme d.U | ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map d.g).base w = e}.Finite)
    (a b : Stacks.AlgebraicGeometry.Space.chartRing B S hS Y.obj Y.property d.V) (ha : a ∈
        (Stacks.AlgebraicGeometry.Space.chartRing B S hS Y.obj Y.property d.V)⁰)
    (hb : b ∈ (Stacks.AlgebraicGeometry.Space.chartRing B S hS Y.obj Y.property d.V)⁰) :
    ∑ᶠ w ∈ {w : Stacks.AlgebraicGeometry.Space.chartScheme d.U | ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map d.g).base w = e},
        (Stacks.Length.primeResidueDegree (Stacks.AlgebraicGeometry.Space.chartDiagramRestrict B S hS f d)
            (Stacks.AlgebraicGeometry.Space.chartPrimeAt B S hS Y.property d.V e) (Stacks.AlgebraicGeometry.Space.chartPrimeAt B S hS X.property d.U w) : ℤ) *
          (((Ring.ord (Localization.AtPrime (Stacks.AlgebraicGeometry.Space.chartPrimeAt B S hS X.property d.U w))
              (algebraMap _ (Localization.AtPrime (Stacks.AlgebraicGeometry.Space.chartPrimeAt B S hS X.property d.U w))
                (Stacks.AlgebraicGeometry.Space.chartDiagramRestrict B S hS f d a))).toNat : ℤ) -
            ((Ring.ord (Localization.AtPrime (Stacks.AlgebraicGeometry.Space.chartPrimeAt B S hS X.property d.U w))
              (algebraMap _ (Localization.AtPrime (Stacks.AlgebraicGeometry.Space.chartPrimeAt B S hS X.property d.U w))
                (Stacks.AlgebraicGeometry.Space.chartDiagramRestrict B S hS f d b))).toNat : ℤ)) =
      (deg : ℤ) * (((Ring.ord (Localization.AtPrime (Stacks.AlgebraicGeometry.Space.chartPrimeAt B S hS Y.property d.V e))
            (algebraMap _ (Localization.AtPrime (Stacks.AlgebraicGeometry.Space.chartPrimeAt B S hS Y.property d.V e))
                a)).toNat : ℤ) -
          ((Ring.ord (Localization.AtPrime (Stacks.AlgebraicGeometry.Space.chartPrimeAt B S hS Y.property d.V e))
            (algebraMap _ (Localization.AtPrime (Stacks.AlgebraicGeometry.Space.chartPrimeAt B S hS Y.property d.V e))
              b)).toNat : ℤ)) := by
  classical
  set r := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map d.g
  set φ := Stacks.AlgebraicGeometry.Space.chartDiagramRestrict B S hS f d
  let : Algebra (Stacks.AlgebraicGeometry.Space.chartRing B S hS Y.obj Y.property d.V) (Stacks.AlgebraicGeometry.Space.chartRing B S hS X.obj X.property
      d.U) := φ.toAlgebra
  have : IsAffine (Stacks.AlgebraicGeometry.Space.chartScheme d.V) := hV
  have : IsAffine (Stacks.AlgebraicGeometry.Space.chartScheme d.U) := hU
  have : _root_.AlgebraicGeometry.IsFinite r := hfinite
  have : Module.Finite (Stacks.AlgebraicGeometry.Space.chartRing B S hS Y.obj Y.property d.V) (Stacks.AlgebraicGeometry.Space.chartRing B S hS X.obj
      X.property d.U) :=
    (Scheme.Hom.finite_appTop r : φ.Finite)
  set p := Stacks.AlgebraicGeometry.Space.chartPrimeAt B S hS Y.property d.V e
  have hnzdp : ∀ x ∈ (Stacks.AlgebraicGeometry.Space.chartRing B S hS Y.obj Y.property d.V)⁰,
      algebraMap _ (Localization.AtPrime p) x ∈ (Localization.AtPrime p)⁰ :=
    fun x hx => Stacks.AlgebraicGeometry.Space.map_mem_nonZeroDivisors_of_comap_mem_minimalPrimes _
      (fun _ hP => Stacks.Length.comap_mem_minimalPrimes_of_isLocalization p.primeCompl
        (Localization.AtPrime p) hP) hx
  simp only [mul_sub]
  have hbij := Stacks.AlgebraicGeometry.Space.bijective_chartPrimeAt B S hS X.property d.U hU
  have hbijV := Stacks.AlgebraicGeometry.Space.bijective_chartPrimeAt B S hS Y.property d.V hV
  have hcomap : ∀ w, (Stacks.AlgebraicGeometry.Space.chartPrimeAt B S hS X.property d.U w).comap φ =
      Stacks.AlgebraicGeometry.Space.chartPrimeAt B S hS Y.property d.V (r.base w) := fun w => Stacks.AlgebraicGeometry.Space.comap_chartPrimeAt B S hS f d w
  let Qof : Stacks.AlgebraicGeometry.Space.chartScheme d.U → PrimeSpectrum (Stacks.AlgebraicGeometry.Space.chartRing B S hS X.obj X.property d.U) := fun w =>
    ⟨Stacks.AlgebraicGeometry.Space.chartPrimeAt B S hS X.property d.U w, inferInstance⟩
  have hbijOn : Set.BijOn Qof {w | r.base w = e}
      {Q : PrimeSpectrum (Stacks.AlgebraicGeometry.Space.chartRing B S hS X.obj X.property d.U) |
        Q.asIdeal.comap (algebraMap (Stacks.AlgebraicGeometry.Space.chartRing B S hS Y.obj Y.property d.V) _) = p} := by
    refine ⟨fun w hw => ?_, hbij.1.injOn, fun Q hQ => ?_⟩
    · change (Stacks.AlgebraicGeometry.Space.chartPrimeAt B S hS X.property d.U w).comap φ = p
      rw [hcomap w, show r.base w = e from hw]
    · obtain ⟨w, rfl⟩ := hbij.2 Q
      exact ⟨w, hbijV.1 (PrimeSpectrum.ext ((hcomap w).symm.trans hQ)), rfl⟩
  have hfinQ : {Q : PrimeSpectrum (Stacks.AlgebraicGeometry.Space.chartRing B S hS X.obj X.property d.U) |
      Q.asIdeal.comap (algebraMap (Stacks.AlgebraicGeometry.Space.chartRing B S hS Y.obj Y.property d.V) _) = p}.Finite := by
    rw [← hbijOn.image_eq]
    exact hfinw.image _
  have key : ∀ x ∈ (Stacks.AlgebraicGeometry.Space.chartRing B S hS Y.obj Y.property d.V)⁰,
      ∑ᶠ w ∈ {w : Stacks.AlgebraicGeometry.Space.chartScheme d.U | r.base w = e},
          (Stacks.Length.primeResidueDegree φ p (Stacks.AlgebraicGeometry.Space.chartPrimeAt B S hS X.property d.U w) : ℤ) *
            ((Ring.ord (Localization.AtPrime (Stacks.AlgebraicGeometry.Space.chartPrimeAt B S hS X.property d.U w))
              (algebraMap _ (Localization.AtPrime (Stacks.AlgebraicGeometry.Space.chartPrimeAt B S hS X.property d.U w))
                  (φ x))).toNat
                : ℤ) =
        (deg : ℤ) * ((Ring.ord (Localization.AtPrime p)
          (algebraMap _ (Localization.AtPrime p) x)).toNat : ℤ) := by
    intro x hx
    have hA3 := Stacks.Length.finsum_primeResidueDegree_mul_ord_eq_mul_ord p hmin deg hrank
      (hnzdp x hx)
    have hconv := finsum_mem_eq_of_bijOn (s := {w : Stacks.AlgebraicGeometry.Space.chartScheme d.U | r.base w = e})
      (g := fun Q : PrimeSpectrum (Stacks.AlgebraicGeometry.Space.chartRing B S hS X.obj X.property d.U) =>
        (Stacks.Length.primeResidueDegree (algebraMap (Stacks.AlgebraicGeometry.Space.chartRing B S hS Y.obj Y.property d.V) _) p
          Q.asIdeal : ℤ) * ((Ring.ord (Localization.AtPrime Q.asIdeal)
            (algebraMap _ (Localization.AtPrime Q.asIdeal)
              (algebraMap (Stacks.AlgebraicGeometry.Space.chartRing B S hS Y.obj Y.property d.V) _ x))).toNat : ℤ))
      (f := fun w : Stacks.AlgebraicGeometry.Space.chartScheme d.U =>
        (Stacks.Length.primeResidueDegree φ p (Stacks.AlgebraicGeometry.Space.chartPrimeAt B S hS X.property d.U w) : ℤ) *
            ((Ring.ord (Localization.AtPrime (Stacks.AlgebraicGeometry.Space.chartPrimeAt B S hS X.property d.U w))
              (algebraMap _ (Localization.AtPrime (Stacks.AlgebraicGeometry.Space.chartPrimeAt B S hS X.property d.U w))
                  (φ x))).toNat
                : ℤ)) Qof hbijOn (fun w _ => rfl)
    refine hconv.trans ?_
    have hK : (deg : ℕ∞) * Ring.ord (Localization.AtPrime p)
        (algebraMap _ (Localization.AtPrime p) x) ≠ ⊤ :=
      WithTop.mul_ne_top (ENat.natCast_ne_top deg) (Ring.ord_ne_top (hnzdp x hx))
    rw [Stacks.AlgebraicGeometry.Space.finsum_mem_natCast_mul_toNat_eq hfinQ _ _ hK hA3, ENat.toNat_mul, ENat.toNat_natCast,
      Nat.cast_mul]
  refine (finsum_mem_sub_distrib _ _ hfinw).trans ?_
  rw [key a ha, key b hb]


omit hU hV in
/-- An element of a ring whose image in a total ring of fractions is a unit is a nonzerodivisor. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.mem_nonZeroDivisors_of_isUnit_algebraMap {R K : Type*} [CommRing R] [CommRing K]
    [Algebra R K] [IsFractionRing R K] {r : R} (h : IsUnit (algebraMap R K r)) : r ∈ R⁰ := by
  have key : ∀ y : R, y * r = 0 → y = 0 := fun y hy => by
    have h1 : algebraMap R K y * algebraMap R K r = 0 := by rw [← map_mul, hy, map_zero]
    exact IsFractionRing.injective R K ((h.mul_left_eq_zero).mp h1 |>.trans (map_zero _).symm)
  rw [mem_nonZeroDivisors_iff]
  exact ⟨fun y hy => key y (by rw [mul_comm]; exact hy), fun y hy => key y hy⟩

omit hU hV in
/-- Along a chart diagram whose minimal primes lie over minimal primes, with reduced source ring,
nonzerodivisors are carried to nonzerodivisors. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartDiagramRestrict_mem_nonZeroDivisors
    [_root_.IsReduced (Stacks.AlgebraicGeometry.Space.chartRing B S hS X.obj X.property d.U)]
    (hmin : ∀ Q ∈ minimalPrimes (Stacks.AlgebraicGeometry.Space.chartRing B S hS X.obj X.property d.U),
      Q.comap (Stacks.AlgebraicGeometry.Space.chartDiagramRestrict B S hS f d) ∈
          minimalPrimes (Stacks.AlgebraicGeometry.Space.chartRing B S hS Y.obj Y.property d.V))
    {x : Stacks.AlgebraicGeometry.Space.chartRing B S hS Y.obj Y.property d.V} (hx : x ∈
        (Stacks.AlgebraicGeometry.Space.chartRing B S hS Y.obj Y.property d.V)⁰) :
    Stacks.AlgebraicGeometry.Space.chartDiagramRestrict B S hS f d x ∈ (Stacks.AlgebraicGeometry.Space.chartRing B S hS X.obj X.property d.U)⁰ :=
  Stacks.AlgebraicGeometry.Space.map_mem_nonZeroDivisors_of_comap_mem_minimalPrimes _ hmin hx

omit hU hV in
/-- The chart pullback of a fraction `a / b` is `f^♯a / f^♯b`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartMeromorphicFunctionPullback_mul_algebraMap
    (c : (Stacks.AlgebraicGeometry.Space.meromorphicFunctionSheaf B S hS Y.obj Y.property).obj.obj (op d.V))
    (a b : Stacks.AlgebraicGeometry.Space.chartRing B S hS Y.obj Y.property d.V)
    (hc : c * algebraMap ((Stacks.AlgebraicGeometry.Space.structurePresheaf B S hS Y.obj).obj (op d.V)) _ b =
      algebraMap ((Stacks.AlgebraicGeometry.Space.structurePresheaf B S hS Y.obj).obj (op d.V)) _ a) :
    Stacks.AlgebraicGeometry.Space.chartMeromorphicFunctionPullback B S hS f hfm d c *
        algebraMap ((Stacks.AlgebraicGeometry.Space.structurePresheaf B S hS X.obj).obj (op d.U)) _
          (Stacks.AlgebraicGeometry.Space.chartDiagramRestrict B S hS f d b) =
      algebraMap ((Stacks.AlgebraicGeometry.Space.structurePresheaf B S hS X.obj).obj (op d.U)) _
        (Stacks.AlgebraicGeometry.Space.chartDiagramRestrict B S hS f d a) := by
  have hpull : ∀ x, Stacks.AlgebraicGeometry.Space.chartMeromorphicFunctionPullback B S hS f hfm d
      (algebraMap ((Stacks.AlgebraicGeometry.Space.structurePresheaf B S hS Y.obj).obj (op d.V)) _ x) =
      algebraMap ((Stacks.AlgebraicGeometry.Space.structurePresheaf B S hS X.obj).obj (op d.U)) _
        (Stacks.AlgebraicGeometry.Space.chartDiagramRestrict B S hS f d x) := fun x =>
    RingHom.congr_fun (Stacks.AlgebraicGeometry.Space.chartMeromorphicFunctionPullback_algebraMap B S hS f hfm d) x
  have h := congrArg (Stacks.AlgebraicGeometry.Space.chartMeromorphicFunctionPullback B S hS f hfm d) hc
  rw [map_mul, hpull b, hpull a] at h
  exact h

include hU hV in
/-- Stacks 0EQS on one chart, for a pulled-back section. Let `f : X ⟶ Y` be a morphism of
decent, locally Noetherian, integral algebraic spaces along which pullbacks of meromorphic
functions are defined, `ℒ` an invertible `𝒪_Y`-module free over the chart `V` of the square `d`,
`s` a regular meromorphic section of `ℒ`, `W` a prime divisor of `Y` and `e` a point of `V` over
its generic point. Let `α` assign to each point `w` of `U` over `e` the order of vanishing of
`f^*s` along a prime divisor of `X` with generic point the image of `w`. Under the ring
hypotheses of `AlgebraicGeometry.Space.finsum_primeResidueDegree_mul_ord_sub_eq`,

`∑_{g(w) = e} [κ(w) : κ(e)] · α(w) = deg · ord_{W, ℒ}(s)`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.finsum_primeResidueDegree_mul_orderOfVanishingSection_eq
    (hXdec : Stacks.AlgebraicGeometry.Space.IsDecentSpace B S hS X.obj) (hYdec : Stacks.AlgebraicGeometry.Space.IsDecentSpace B S hS Y.obj)
    (hXint : Stacks.AlgebraicGeometry.Space.IsIntegralSpace B S hS X.obj) (hYint : Stacks.AlgebraicGeometry.Space.IsIntegralSpace B S hS Y.obj)
    (hXN : Stacks.AlgebraicGeometry.Space.HasEtaleLocalProperty B S hS X.obj (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    (hYN : Stacks.AlgebraicGeometry.Space.HasEtaleLocalProperty B S hS Y.obj (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    (hfinite : _root_.AlgebraicGeometry.IsFinite ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map d.g))
    (L : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS Y.obj Y.property) (hL : Stacks.AlgebraicGeometry.Space.IsInvertibleModule (B := B) Y L)
    (σ : Stacks.AlgebraicGeometry.Space.MeromorphicSection.{u, u} B S hS Y.obj Y.property L)
    (hσ : Stacks.AlgebraicGeometry.Space.IsRegularMeromorphicSection.{u, u} B S hS Y.obj Y.property L σ)
    (eM : (W : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj) → (W ⟶ d.V) → L.val.obj (op W))
    (hMcompat : ∀ (W W' : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj) (k : W ⟶ d.V) (g : W' ⟶ W),
      (L.val.map g.op).hom (eM W k) = eM W' (g ≫ k))
    (hMfree : ∀ (W : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj) (k : W ⟶ d.V),
      Function.Bijective fun r : Stacks.AlgebraicGeometry.Space.chartRing B S hS Y.obj Y.property W ↦ r • eM W k)
    (WY : Stacks.AlgebraicGeometry.Space.PrimeDivisor B S hS Y.obj) (e : Stacks.AlgebraicGeometry.Space.chartScheme d.V)
    (he : Stacks.AlgebraicGeometry.Space.chartSchemeToPoints B S hS Y.obj d.V e = WY.genericPoint B S hS Y.obj)
    (hmin : ∀ Q ∈ minimalPrimes (Stacks.AlgebraicGeometry.Space.chartRing B S hS X.obj X.property d.U),
      Q.comap (Stacks.AlgebraicGeometry.Space.chartDiagramRestrict B S hS f d) ∈
          minimalPrimes (Stacks.AlgebraicGeometry.Space.chartRing B S hS Y.obj Y.property d.V))
    (deg : ℕ)
    (hrank : letI := (Stacks.AlgebraicGeometry.Space.chartDiagramRestrict B S hS f d).toAlgebra
      ∀ P : PrimeSpectrum (Stacks.AlgebraicGeometry.Space.chartRing B S hS Y.obj Y.property d.V), P.asIdeal ∈ minimalPrimes _ →
        P.asIdeal ≤ Stacks.AlgebraicGeometry.Space.chartPrimeAt B S hS Y.property d.V e →
        Module.length (Localization.AtPrime P.asIdeal)
            (LocalizedModule P.asIdeal.primeCompl (Stacks.AlgebraicGeometry.Space.chartRing B S hS X.obj X.property d.U)) =
          deg * Module.length (Localization.AtPrime P.asIdeal)
            (LocalizedModule P.asIdeal.primeCompl (Stacks.AlgebraicGeometry.Space.chartRing B S hS Y.obj Y.property d.V)))
    (hfinw : {w : Stacks.AlgebraicGeometry.Space.chartScheme d.U | ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map d.g).base w = e}.Finite)
    (α : Stacks.AlgebraicGeometry.Space.chartScheme d.U → ℤ)
    (hα : ∀ w, ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map d.g).base w = e →
      ∃ P : Stacks.AlgebraicGeometry.Space.PrimeDivisor B S hS X.obj,
        P.genericPoint B S hS X.obj = Stacks.AlgebraicGeometry.Space.chartSchemeToPoints B S hS X.obj d.U w ∧
        haveI : ∀ W : Stacks.AlgebraicGeometry.Space.PrimeDivisor B S hS X.obj,
            Nontrivial ↥(W.genericHenselianLocalRing B S hS X.property hXdec) := fun W =>
          W.nontrivial_genericHenselianLocalRing B S hS X.property hXdec hXint hXN
        haveI : ∀ W : Stacks.AlgebraicGeometry.Space.PrimeDivisor B S hS X.obj,
            IsNoetherianRing ↥(W.genericHenselianLocalRing B S hS X.property hXdec) := fun W =>
          W.isNoetherianRing_genericHenselianLocalRing B S hS X.property hXdec hXint hXN
        haveI : ∀ W : Stacks.AlgebraicGeometry.Space.PrimeDivisor B S hS X.obj,
            Ring.KrullDimLE 1 ↥(W.genericHenselianLocalRing B S hS X.property hXdec) := fun W =>
          W.krullDimLE_genericHenselianLocalRing B S hS X.property hXdec hXint hXN
        α w = Stacks.AlgebraicGeometry.Space.orderOfVanishingSection.{u, u} B S hS X.property hXdec P
            ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS f).obj L)
          (Stacks.AlgebraicGeometry.Space.pullbackMeromorphicSection B S hS f L hfm σ)
          (P.canonicalLocalRatio B S hS X.property hXdec ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS f).obj L)
            (Stacks.AlgebraicGeometry.Space.modulePullbackInvertible f L hL) hXint hXN)) :
    haveI : ∀ W : Stacks.AlgebraicGeometry.Space.PrimeDivisor B S hS Y.obj,
        Nontrivial ↥(W.genericHenselianLocalRing B S hS Y.property hYdec) := fun W =>
      W.nontrivial_genericHenselianLocalRing B S hS Y.property hYdec hYint hYN
    haveI : ∀ W : Stacks.AlgebraicGeometry.Space.PrimeDivisor B S hS Y.obj,
        IsNoetherianRing ↥(W.genericHenselianLocalRing B S hS Y.property hYdec) := fun W =>
      W.isNoetherianRing_genericHenselianLocalRing B S hS Y.property hYdec hYint hYN
    haveI : ∀ W : Stacks.AlgebraicGeometry.Space.PrimeDivisor B S hS Y.obj,
        Ring.KrullDimLE 1 ↥(W.genericHenselianLocalRing B S hS Y.property hYdec) := fun W =>
      W.krullDimLE_genericHenselianLocalRing B S hS Y.property hYdec hYint hYN
    ∑ᶠ w ∈ {w : Stacks.AlgebraicGeometry.Space.chartScheme d.U | ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map d.g).base w = e},
        (Stacks.Length.primeResidueDegree (Stacks.AlgebraicGeometry.Space.chartDiagramRestrict B S hS f d)
            (Stacks.AlgebraicGeometry.Space.chartPrimeAt B S hS Y.property d.V e)
                (Stacks.AlgebraicGeometry.Space.chartPrimeAt B S hS X.property d.U w) : ℤ) * α w =
      (deg : ℤ) * Stacks.AlgebraicGeometry.Space.orderOfVanishingSection.{u, u} B S hS Y.property hYdec WY L σ
        (WY.canonicalLocalRatio B S hS Y.property hYdec L hL hYint hYN) := by
  classical
  have hwaY := Stacks.AlgebraicGeometry.Space.localRingDimension_eq_zero_of_mem_weaklyAssociatedPointsOfSpace_of_isIntegralSpace
    B S hS Y.property hYint
  have hfinY :=
    Stacks.AlgebraicGeometry.Space.hasLocallyFiniteIrreducibleComponents_of_isLocallyNoetherian B S hS Y.obj Y.property hYN
  have hKV := Stacks.AlgebraicGeometry.Space.isFractionRing_meromorphicFunctionSheaf_obj B S hS Y hwaY hfinY d.V hV
  set c : (Stacks.AlgebraicGeometry.Space.meromorphicFunctionSheaf B S hS Y.obj Y.property).obj.obj (op d.V) :=
    Stacks.AlgebraicGeometry.Space.chartRatio B S hS Y.obj Y.property L d.V eM hMcompat hMfree σ
  have hcu : IsUnit c :=
    Stacks.AlgebraicGeometry.Space.isUnit_chartRatio_of_isRegularMeromorphicSection B S hS Y hwaY hfinY L d.V hV eM hMcompat
      hMfree σ hσ
  obtain ⟨⟨a₀, b₀⟩, hab₀⟩ := IsLocalization.surj ((Stacks.AlgebraicGeometry.Space.structurePresheaf B S hS Y.obj).obj (op d.V))⁰ c
  simp only at hab₀
  obtain ⟨a, rfl⟩ : ∃ a : Stacks.AlgebraicGeometry.Space.chartRing B S hS Y.obj Y.property d.V, a = a₀ := ⟨_, rfl⟩
  obtain ⟨b, hbb⟩ : ∃ b : Stacks.AlgebraicGeometry.Space.chartRing B S hS Y.obj Y.property d.V,
      b = (b₀ : (Stacks.AlgebraicGeometry.Space.structurePresheaf B S hS Y.obj).obj (op d.V)) := ⟨_, rfl⟩
  have hb : b ∈ (Stacks.AlgebraicGeometry.Space.chartRing B S hS Y.obj Y.property d.V)⁰ := hbb ▸ b₀.property
  have hab : c * algebraMap ((Stacks.AlgebraicGeometry.Space.structurePresheaf B S hS Y.obj).obj (op d.V)) _ b =
      algebraMap ((Stacks.AlgebraicGeometry.Space.structurePresheaf B S hS Y.obj).obj (op d.V)) _ a := by
    rw [hbb]
    exact hab₀
  have ha : a ∈ (Stacks.AlgebraicGeometry.Space.chartRing B S hS Y.obj Y.property d.V)⁰ := by
    have hu : IsUnit (algebraMap ((Stacks.AlgebraicGeometry.Space.structurePresheaf B S hS Y.obj).obj (op d.V))
        ((Stacks.AlgebraicGeometry.Space.meromorphicFunctionSheaf B S hS Y.obj Y.property).obj.obj (op d.V)) a) := by
      rw [← hab, hbb]
      exact hcu.mul (IsLocalization.map_units _ b₀)
    exact Stacks.AlgebraicGeometry.Space.mem_nonZeroDivisors_of_isUnit_algebraMap
      (R := (Stacks.AlgebraicGeometry.Space.structurePresheaf B S hS Y.obj).obj (op d.V))
      (K := (Stacks.AlgebraicGeometry.Space.meromorphicFunctionSheaf B S hS Y.obj Y.property).obj.obj (op d.V)) hu
  have hY := Stacks.AlgebraicGeometry.Space.orderOfVanishingSection_eq_ord_sub_ord_of_chart B S hS Y hYdec hYint hYN WY L hL σ hσ
    d.V hV eM hMcompat hMfree e he a b ha hb c rfl hab
  have : IsNoetherianRing (Stacks.AlgebraicGeometry.Space.chartRing B S hS Y.obj Y.property d.V) :=
    Stacks.AlgebraicGeometry.Space.isNoetherianRing_chartRing_of_isAffine (hX := Y.property) hYN hV
  have : _root_.IsReduced (Stacks.AlgebraicGeometry.Space.chartRing B S hS X.obj X.property d.U) :=
    Stacks.AlgebraicGeometry.Space.isReduced_chartRing_of_isIntegralSpace B S hS X hXint d.U
  have : _root_.IsReduced (Stacks.AlgebraicGeometry.Space.chartRing B S hS Y.obj Y.property d.V) :=
    Stacks.AlgebraicGeometry.Space.isReduced_chartRing_of_isIntegralSpace B S hS Y hYint d.V
  have : Ring.KrullDimLE 1 ((Stacks.AlgebraicGeometry.Space.chartScheme d.V).presheaf.stalk e) :=
    WY.krullDimLE_chartStalk B S hS Y.property hYdec d.V e he
  have : Ring.KrullDimLE 1 (Localization.AtPrime (Stacks.AlgebraicGeometry.Space.chartPrimeAt B S hS Y.property d.V e)) :=
    Stacks.AlgebraicGeometry.Space.krullDimLE_localization_chartPrimeAt B S hS Y.property d.V hV e 1
  have hchart := Stacks.AlgebraicGeometry.Space.finsum_primeResidueDegree_mul_ord_sub_eq B S hS f d hU hV hfinite e hmin deg
    hrank hfinw a b ha hb
  rw [hY, ← hchart]
  refine finsum_mem_congr rfl fun w hw => ?_
  congr 1
  obtain ⟨P, hP, hαw⟩ := hα w hw
  rw [hαw]
  have hL' := Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ hL
  have hLcompat := Stacks.AlgebraicGeometry.Space.modulePullbackChartGenerator_compat B S hS f L d eM
  have hLfree := Stacks.AlgebraicGeometry.Space.bijective_smul_modulePullbackChartGenerator B S hS f L hL' d eM hMcompat hMfree
  have hratio := Stacks.AlgebraicGeometry.Space.chartRatio_pullbackMeromorphicSection_chartDiagram B S hS f hfm L d eM hMcompat
    hMfree (Stacks.AlgebraicGeometry.Space.modulePullbackChartGenerator B S hS f L d eM) hLcompat hLfree
    (Stacks.AlgebraicGeometry.Space.modulePullbackChartGenerator_id B S hS f L d eM) σ
  exact Stacks.AlgebraicGeometry.Space.orderOfVanishingSection_eq_ord_sub_ord_of_chart B S hS X hXdec hXint hXN P _
    (Stacks.AlgebraicGeometry.Space.modulePullbackInvertible f L hL) _
    (Stacks.AlgebraicGeometry.Space.isRegularMeromorphicSection_pullbackMeromorphicSection B S hS f hfm L hL' σ hσ) d.U hU
    (Stacks.AlgebraicGeometry.Space.modulePullbackChartGenerator B S hS f L d eM) hLcompat hLfree w hP.symm _ _
    (Stacks.AlgebraicGeometry.Space.chartDiagramRestrict_mem_nonZeroDivisors B S hS f d hmin ha)
    (Stacks.AlgebraicGeometry.Space.chartDiagramRestrict_mem_nonZeroDivisors B S hS f d hmin hb) _ hratio
    (Stacks.AlgebraicGeometry.Space.chartMeromorphicFunctionPullback_mul_algebraMap B S hS f hfm d c a b hab)

end ChartIdentity

end AlgebraicGeometry.Space

end
