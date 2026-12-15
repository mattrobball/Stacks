module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.PoincarePairingDegreeTwoBase
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.PoincarePairingDegreeTwoCount
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.PoincarePairingDegreeTwoInjective
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GaloisCompactSupportTraceClass
public import StacksFrontier.Homology.DerivedCategory.MapCyclesHomologyPi

/-!
# The base case of the derived Poincaré duality of Tag 03VM: `H²` of the pairing is invertible

For a member `i = (M, I)` of the Poincaré family, an injective resolution `K₀` of `j_! μ_n` in
degrees `≥ 0` (`n = #Λ`, invertible in `k̄`) and a lift `t : Γ^Gal(res_ℤ K₀) ⟶ T` of the trace
`H²_c(X_k̄, μ_n) → ℚ/ℤ`, the chain map `Γ^Gal(I) ⟶ Hom^•(Γ^Gal(ℋom^•(I, res_ℤ K₀)), T)` of the
Poincaré pairing is an isomorphism on `H²`
(`AlgebraicGeometry.isIso_homologyMap_poincarePairing_two_of_fintypeCard`): this is the base case
`hbase` of `AlgebraicGeometry.quasiIso_poincarePairing`.

The top-degree pairing `H²(Γ^Gal(I)) × H⁰(Γ^Gal(ℋom^•(I, K))) → ℚ/ℤ` is, on classes of cocycles
`x`, `β`, the degree-zero duality pairing `T₀(M) × Hom_N(M, μ_n) → ℚ/ℤ`
(`AlgebraicGeometry.compactSupportDegreeZeroPairing`, perfect by Tag 03VK) of the class of `x`
with the restriction to `X_k̄` of the map `θ_β` under `β`. The map `β ↦ θ_β|` is injective on
`H⁰` (BC2-inj) between groups of the same order (BC2-count), so the pairing is perfect
(`Stacks.ContinuousCohomology.bijective_of_pairing_transport_of_natCard_eq`).

## References

* [Stacks Project, Tag 03VM](https://stacks.math.columbia.edu/tag/03VM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Frobenius Opposite

universe u

namespace AlgebraicGeometry

open Stacks.GroupCohomology Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance] etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits
  Stacks.GroupCohomology.preservesFiniteLimits_continuousModuleToModuleCat
  Stacks.GroupCohomology.preservesFiniteColimits_continuousModuleToModuleCat
attribute [local instance 3000] Stacks.EtaleCohomology.etaleModules_enoughInjectives_galoisAction
  Stacks.EtaleCohomology.galoisModules_enoughInjectives_galoisAction

universe v w in
/-- Reading a degree-two class at the index `2` or `((2 : ℕ) : ℤ)` gives the same element, here
after a linear map, an additive map and `ULift.down ∘ ULift.up`. -/
theorem _root_.Stacks.AlgebraicGeometry.ulift_down_up_hom_homologyπ_two_natCast {R : Type} [Ring R]
    {C : CochainComplex (ModuleCat.{v} R) ℤ} {Y : ModuleCat.{v} R}
    (e : C.homology ((2 : ℕ) : ℤ) ⟶ Y) {A : Type*} [AddCommGroup A] (g : Y →+ A) (z : C.cycles 2) :
    (ULift.up.{w} (g (e.hom ((C.homologyπ 2).hom z)))).down =
      g (e.hom ((C.homologyπ ((2 : ℕ) : ℤ)).hom z)) :=
  rfl

section TraceLiftSpelling

variable {k : Type u} [Field k] (kbar : Type u) [Field kbar] [Algebra k kbar]

/-- The trace of the class of a cycle, read through `Stacks.Injectives.ContinuousModule` (as in
`Stacks.ContinuousCohomology.postcomp_topDegreePairing_homologyπ_of_traceLift`), is the same read
through `Stacks.EtaleCohomology.GaloisModules` (as in
`AlgebraicGeometry.trace_mapHomologyIso_homologyπ`). -/
theorem _root_.Stacks.AlgebraicGeometry.forgetAb_map_traceLift_galoisModules
    (G : CochainComplex (Stacks.Injectives.ContinuousModule.{0, u, u + 1} ℤ (kbar ≃ₐ[k] kbar)) ℤ)
    (tr : (DerivedCategory.homologyFunctor
        (Stacks.Injectives.ContinuousModule.{0, u, u + 1} ℤ (kbar ≃ₐ[k] kbar)) 2).obj
          (DerivedCategory.Q.obj G) ⟶ Stacks.ContinuousCohomology.ratCircle.{u, u + 1}
              (kbar ≃ₐ[k] kbar))
    (c : (Stacks.ContinuousCohomology.underlyingAb.{0, u, u + 1} ℤ G).cycles 2) :
    (Stacks.ContinuousCohomology.forgetAb.{0, u, u + 1} ℤ (kbar ≃ₐ[k] kbar)).map
        ((DerivedCategory.homologyFunctorFactors _ 2).inv.app G ≫ tr)
      (((G.sc 2).mapHomologyIso
          (Stacks.ContinuousCohomology.forgetAb.{0, u, u + 1} ℤ (kbar ≃ₐ[k] kbar))).hom
        ((Stacks.ContinuousCohomology.underlyingAb.{0, u, u + 1} ℤ G).homologyπ 2 c)) =
    ((Stacks.ContinuousCohomology.forgetAb.{0, u, u + 1} ℤ (kbar ≃ₐ[k] kbar)).map
        ((DerivedCategory.homologyFunctorFactors (GaloisModules ℤ k kbar) 2).inv.app
          (show CochainComplex (GaloisModules ℤ k kbar) ℤ from G) ≫ tr)).hom
      ((((show CochainComplex
          (Stacks.Injectives.ContinuousModule.{0, u, u + 1} ℤ (kbar ≃ₐ[k] kbar)) ℤ from
          (show CochainComplex (GaloisModules ℤ k kbar) ℤ from G)).sc 2).mapHomologyIso
            (Stacks.ContinuousCohomology.forgetAb.{0, u, u + 1} ℤ (kbar ≃ₐ[k] kbar))).hom
        (((Stacks.ContinuousCohomology.underlyingAb.{0, u, u + 1} ℤ
          (show CochainComplex (GaloisModules ℤ k kbar) ℤ from G)).homologyπ 2).hom c)) :=
  rfl

end TraceLiftSpelling

variable (B : Stacks.AlgebraicGeometry.BigEtaleSite.{u}) (X : B.Scheme) {k : Type u} [Field k] (f : X.obj ⟶ Spec (.of k))
  [Stacks.AlgebraicGeometry.IsCurve k f] [Smooth f] [GeometricallyConnected f] (kbar : Type u) [Field kbar]
  [Algebra k kbar] [IsAlgClosed kbar] [Algebra.IsAlgebraic k kbar] [Algebra.IsSeparable k kbar]
  [CompactSpace (kbar ≃ₐ[k] kbar)]
  (Λ : Type) [Ring Λ] [Fintype Λ] [Algebra (ZMod (Fintype.card Λ)) Λ]
  (y : Stacks.AlgebraicGeometry.GeometricPoint (fieldBaseChange (Over.mk f) kbar)) (j : Stacks.AlgebraicGeometry.CompactificationOf (Over.mk f))
  (K₀ : letI := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
    haveI : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
    Stacks.CochainComplex.InjectiveResolution
      ((CochainComplex.singleFunctor (EtaleModules.{u, 0} (ZMod (Fintype.card Λ)) _) 0).obj
        ((etaleModuleExtensionByZero.{u, 0} (ZMod (Fintype.card Λ)) j.immersion).obj
          ((Stacks.AlgebraicGeometry.representationSheaf.{u, 0} B X _ (ZMod (Fintype.card Λ))).obj
              (Stacks.AlgebraicGeometry.cyclotomicContinuousModule B X f kbar y (Fintype.card Λ))))))
  [K₀.cocomplex.IsStrictlyGE 0]

/-! The objects below are spelled with the `NeZero (#Λ)` instance `⟨Fintype.card_ne_zero⟩` and the
universe `u + 2` of the declarations they are compared with, so that the kernel meets syntactically
equal terms. -/

/-- The class in `H²_c(X_k̄, ℱ_μ)` of a degree-two cycle of `Γ(X̄_k̄, K₀|)`. -/
abbrev _root_.Stacks.AlgebraicGeometry.poincareCompactSupportClassK (zμ : letI := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
      haveI : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
      (((etaleModuleGlobalSections.{u, 0} (ZMod (Fintype.card Λ))
        (fieldBaseChange (Over.mk j.toBase) kbar)).mapHomologicalComplex _).obj
          (((etaleModuleInverseImage.{u, 0} (ZMod (Fintype.card Λ))
            (fieldBaseChangeProj (Over.mk j.toBase) kbar)).mapHomologicalComplex _).obj
              K₀.cocomplex)).cycles ((2 : ℕ) : ℤ)) :
    letI := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
    haveI : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
    galoisCompactSupportCohomologyGroup.{u, 0} (ZMod (Fintype.card Λ)) f j kbar
      ((Stacks.DerivedIndexing.singlePlusFunctor _ 0).obj
          ((Stacks.AlgebraicGeometry.representationSheaf.{u, 0} B X _ (ZMod (Fintype.card Λ))).obj
          (Stacks.AlgebraicGeometry.cyclotomicContinuousModule B X f kbar y (Fintype.card Λ)))) ((2 : ℕ) : ℤ) :=
  letI := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
  haveI : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
  (galoisCompactSupportResolutionIso (f := f) kbar _ K₀ ((2 : ℕ) : ℤ)).hom.hom
    ((HomologicalComplex.homologyπ (((etaleModuleGlobalSections.{u, 0} (ZMod (Fintype.card Λ))
        (fieldBaseChange (Over.mk j.toBase) kbar)).mapHomologicalComplex _).obj
          (((etaleModuleInverseImage.{u, 0} (ZMod (Fintype.card Λ))
            (fieldBaseChangeProj (Over.mk j.toBase) kbar)).mapHomologicalComplex _).obj
              K₀.cocomplex)) ((2 : ℕ) : ℤ)).hom zμ)

/-- The class in `H²_c(X_k̄, ℱ_M)` of a degree-two cycle of `Γ(X̄_k̄, I|)`. -/
abbrev _root_.Stacks.AlgebraicGeometry.poincareCompactSupportClassI (i : letI := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
      haveI : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
      Stacks.AlgebraicGeometry.PoincareIndex B X (y.map (Stacks.AlgebraicGeometry.fieldBaseChangeObjProj B X f kbar
        (Stacks.AlgebraicGeometry.contains_fieldBaseChange_of_isCurve B X f kbar)).hom) Λ f j)
    (xΛ : letI := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
      haveI : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
      (((etaleModuleGlobalSections.{u, 0} Λ
        (fieldBaseChange (Over.mk j.toBase) kbar)).mapHomologicalComplex _).obj
          (((etaleModuleInverseImage.{u, 0} Λ
            (fieldBaseChangeProj (Over.mk j.toBase) kbar)).mapHomologicalComplex _).obj
              i.I.cocomplex)).cycles ((2 : ℕ) : ℤ)) :
    letI := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
    haveI : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
    galoisCompactSupportCohomologyGroup.{u, 0} Λ f j kbar
      ((Stacks.DerivedIndexing.singlePlusFunctor _ 0).obj
        ((Stacks.AlgebraicGeometry.representationSheaf.{u, 0} B X _ Λ).obj i.M)) ((2 : ℕ) : ℤ) :=
  letI := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
  haveI : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
  (galoisCompactSupportResolutionIso (f := f) kbar _ i.I ((2 : ℕ) : ℤ)).hom.hom
    ((HomologicalComplex.homologyπ (((etaleModuleGlobalSections.{u, 0} Λ
        (fieldBaseChange (Over.mk j.toBase) kbar)).mapHomologicalComplex _).obj
          (((etaleModuleInverseImage.{u, 0} Λ
            (fieldBaseChangeProj (Over.mk j.toBase) kbar)).mapHomologicalComplex _).obj
              i.I.cocomplex)) ((2 : ℕ) : ℤ)).hom xΛ)

/-- The `ℤ/n`-linear lift of `θ_z` (`AlgebraicGeometry.poincareCocycleH0`), for a degree-zero cycle
`z` of `Γ^Gal(ℋom^•(I, res_ℤ K₀))`. -/
abbrev _root_.Stacks.AlgebraicGeometry.poincareTheta (i : letI := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
      haveI : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
      Stacks.AlgebraicGeometry.PoincareIndex B X (y.map (Stacks.AlgebraicGeometry.fieldBaseChangeObjProj B X f kbar
        (Stacks.AlgebraicGeometry.contains_fieldBaseChange_of_isCurve B X f kbar)).hom) Λ f j)
    (z : letI := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
      haveI : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
      (Stacks.ContinuousCohomology.underlyingAb.{0, u, u + 1} Λᵐᵒᵖ
        (galoisHomOpE (Over.mk j.toBase) kbar i.I.cocomplex
            (Stacks.AlgebraicGeometry.cyclotomicIntResolution B X f kbar y (Fintype.card Λ) j K₀))).cycles 0) :
    letI := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
    haveI : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
    (etaleModuleRestrictScalars (algebraMap (ZMod (Fintype.card Λ)) Λ)
        (pullback j.toBase (specAlgebraMap k kbar))).obj
        ((etaleModuleInverseImage.{u, 0} Λ (pullback.fst j.toBase (specAlgebraMap k kbar))).obj
          ((etaleModuleExtensionByZero.{u, 0} Λ j.immersion).obj
            ((Stacks.AlgebraicGeometry.representationSheaf.{u, 0} B X _ Λ).obj i.M))) ⟶
      (etaleModuleInverseImage.{u, 0} (ZMod (Fintype.card Λ))
          (pullback.fst j.toBase (specAlgebraMap k kbar))).obj
        ((etaleModuleExtensionByZero.{u, 0} (ZMod (Fintype.card Λ)) j.immersion).obj
            ((Stacks.AlgebraicGeometry.representationSheaf.{u, 0} B X _ (ZMod (Fintype.card Λ))).obj
            (Stacks.AlgebraicGeometry.cyclotomicContinuousModule B X f kbar y (Fintype.card Λ)))) :=
  letI := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
  haveI : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
  restrictScalarsIntLift (algebraMap (ZMod (Fintype.card Λ)) Λ) _ ZMod.intCast_surjective
    (Stacks.AlgebraicGeometry.poincareCocycleH0 B X f kbar Λ y j K₀ i _
        (Stacks.AlgebraicGeometry.galoisHomOpE_d_iCycles_zero B X f kbar Λ y j K₀ i z))

omit [CompactSpace (kbar ≃ₐ[k] kbar)] in
/-- The trace of the class of the pairing, by BC3. -/
theorem _root_.Stacks.AlgebraicGeometry.trace_poincareCompactSupportClassK_eq (hn : IsUnit (((Fintype.card Λ) : ℕ) : kbar))
    (i : letI := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
      haveI : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
      Stacks.AlgebraicGeometry.PoincareIndex B X (y.map (Stacks.AlgebraicGeometry.fieldBaseChangeObjProj B X f kbar
        (Stacks.AlgebraicGeometry.contains_fieldBaseChange_of_isCurve B X f kbar)).hom) Λ f j)
    (x : letI := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
      haveI : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
      (Stacks.ContinuousCohomology.underlyingAb.{0, u, u + 1} Λ
        (galoisHomOpA (Over.mk j.toBase) kbar i.I.cocomplex)).cycles 2)
    (xΛ : letI := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
      haveI : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
      (((etaleModuleGlobalSections.{u, 0} Λ
        (fieldBaseChange (Over.mk j.toBase) kbar)).mapHomologicalComplex _).obj
          (((etaleModuleInverseImage.{u, 0} Λ
            (fieldBaseChangeProj (Over.mk j.toBase) kbar)).mapHomologicalComplex _).obj
              i.I.cocomplex)).cycles ((2 : ℕ) : ℤ))
    (hx : letI := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
      haveI : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
      (HomologicalComplex.iCycles (((etaleModuleGlobalSections.{u, 0} Λ
        (fieldBaseChange (Over.mk j.toBase) kbar)).mapHomologicalComplex _).obj
          (((etaleModuleInverseImage.{u, 0} Λ
            (fieldBaseChangeProj (Over.mk j.toBase) kbar)).mapHomologicalComplex _).obj
              i.I.cocomplex)) ((2 : ℕ) : ℤ)).hom xΛ =
        ((Stacks.ContinuousCohomology.underlyingAb.{0, u, u + 1} Λ
        (galoisHomOpA (Over.mk j.toBase) kbar i.I.cocomplex)).iCycles 2).hom x)
    (z : letI := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
      haveI : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
      (Stacks.ContinuousCohomology.underlyingAb.{0, u, u + 1} Λᵐᵒᵖ
        (galoisHomOpE (Over.mk j.toBase) kbar i.I.cocomplex
            (Stacks.AlgebraicGeometry.cyclotomicIntResolution B X f kbar y (Fintype.card Λ) j K₀))).cycles 0)
    (zμ : letI := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
      haveI : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
      (((etaleModuleGlobalSections.{u, 0} (ZMod (Fintype.card Λ))
        (fieldBaseChange (Over.mk j.toBase) kbar)).mapHomologicalComplex _).obj
          (((etaleModuleInverseImage.{u, 0} (ZMod (Fintype.card Λ))
            (fieldBaseChangeProj (Over.mk j.toBase) kbar)).mapHomologicalComplex _).obj
              K₀.cocomplex)).cycles ((2 : ℕ) : ℤ))
    (hzμ : letI := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
      haveI : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
      (fieldBaseChangeGlobalSectionsRestrictScalarsIso (Int.castRingHom (ZMod (Fintype.card Λ)))
        (Over.mk j.toBase) kbar (K₀.cocomplex.X 2)).hom.hom
          (galoisHomOpPair (Over.mk j.toBase) kbar i.I.cocomplex
              (Stacks.AlgebraicGeometry.cyclotomicIntResolution B X f kbar y (Fintype.card Λ) j K₀) 2 0 2 (zero_add 2)
            ((Stacks.ContinuousCohomology.underlyingAb.{0, u, u + 1} Λ
        (galoisHomOpA (Over.mk j.toBase) kbar i.I.cocomplex)).iCycles 2 x)
            ((Stacks.ContinuousCohomology.underlyingAb.{0, u, u + 1} Λᵐᵒᵖ
        (galoisHomOpE (Over.mk j.toBase) kbar i.I.cocomplex
            (Stacks.AlgebraicGeometry.cyclotomicIntResolution B X f kbar y (Fintype.card Λ) j K₀))).iCycles 0 z)) =
        (HomologicalComplex.iCycles (((etaleModuleGlobalSections.{u, 0} (ZMod (Fintype.card Λ))
        (fieldBaseChange (Over.mk j.toBase) kbar)).mapHomologicalComplex _).obj
          (((etaleModuleInverseImage.{u, 0} (ZMod (Fintype.card Λ))
            (fieldBaseChangeProj (Over.mk j.toBase) kbar)).mapHomologicalComplex _).obj
              K₀.cocomplex)) ((2 : ℕ) : ℤ)).hom zμ) :
    letI := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
    haveI : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
    Stacks.AlgebraicGeometry.compactSupportCyclotomicTrace B X f kbar y (Fintype.card Λ) j hn
        (Stacks.AlgebraicGeometry.poincareCompactSupportClassK B X f kbar Λ y j K₀ zμ) =
      Stacks.AlgebraicGeometry.compactSupportCyclotomicTrace B X f kbar y (Fintype.card Λ) j hn
        (galoisCompactSupportRestrictScalarsMapOfBar f j kbar
            (algebraMap (ZMod (Fintype.card Λ)) Λ) _ _
          (Stacks.AlgebraicGeometry.poincareTheta B X f kbar Λ y j K₀ i z)
              (Stacks.AlgebraicGeometry.poincareCompactSupportClassI B X f kbar Λ y j i xΛ)) := by
  let := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
  have : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
  with_reducible
    exact congrArg (Stacks.AlgebraicGeometry.compactSupportCyclotomicTrace B X f kbar y (Fintype.card Λ) j hn)
      (Stacks.AlgebraicGeometry.galoisCompactSupportResolutionIso_homologyπ_pair_eq_restrictScalarsMapOfBar B X f kbar
        Λ y j K₀ i x xΛ hx z zμ hzμ)

omit [CompactSpace (kbar ≃ₐ[k] kbar)] in
/-- The trace of the map induced by `θ_z`, by the S6a bridge. -/
theorem _root_.Stacks.AlgebraicGeometry.trace_restrictScalarsMapOfBar_poincareTheta (hn : IsUnit (((Fintype.card Λ) : ℕ) : kbar))
    (i : letI := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
      haveI : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
      Stacks.AlgebraicGeometry.PoincareIndex B X (y.map (Stacks.AlgebraicGeometry.fieldBaseChangeObjProj B X f kbar
        (Stacks.AlgebraicGeometry.contains_fieldBaseChange_of_isCurve B X f kbar)).hom) Λ f j)
    (xΛ : letI := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
      haveI : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
      (((etaleModuleGlobalSections.{u, 0} Λ
        (fieldBaseChange (Over.mk j.toBase) kbar)).mapHomologicalComplex _).obj
          (((etaleModuleInverseImage.{u, 0} Λ
            (fieldBaseChangeProj (Over.mk j.toBase) kbar)).mapHomologicalComplex _).obj
              i.I.cocomplex)).cycles ((2 : ℕ) : ℤ))
    (z : letI := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
      haveI : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
      (Stacks.ContinuousCohomology.underlyingAb.{0, u, u + 1} Λᵐᵒᵖ
        (galoisHomOpE (Over.mk j.toBase) kbar i.I.cocomplex
            (Stacks.AlgebraicGeometry.cyclotomicIntResolution B X f kbar y (Fintype.card Λ) j K₀))).cycles 0) :
    letI := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
    haveI : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
    Stacks.AlgebraicGeometry.compactSupportCyclotomicTrace B X f kbar y (Fintype.card Λ) j hn
        (galoisCompactSupportRestrictScalarsMapOfBar f j kbar
            (algebraMap (ZMod (Fintype.card Λ)) Λ) _ _
          (Stacks.AlgebraicGeometry.poincareTheta B X f kbar Λ y j K₀ i z)
              (Stacks.AlgebraicGeometry.poincareCompactSupportClassI B X f kbar Λ y j i xΛ)) =
      Stacks.AlgebraicGeometry.compactSupportDegreeZeroPairing B X f kbar Λ y j hn i.M
        ((Stacks.AlgebraicGeometry.compactSupportRepresentationHomologyZeroIso B X _ Λ f j kbar i.M).inv.hom
            (Stacks.AlgebraicGeometry.poincareCompactSupportClassI B X f kbar Λ y j i xΛ))
        (Stacks.AlgebraicGeometry.geometricCyclotomicDualHomEquiv B X f kbar Λ y i.M
          (compactSupportOpenRestriction f j kbar (algebraMap (ZMod (Fintype.card Λ)) Λ) _ _
            (Stacks.AlgebraicGeometry.poincareTheta B X f kbar Λ y j K₀ i z))) := by
  let := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
  have : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
  with_reducible
    exact Stacks.AlgebraicGeometry.compactSupportCyclotomicTrace_restrictScalarsMapOfBar B X f kbar Λ y j hn i.M
      (Stacks.AlgebraicGeometry.poincareTheta B X f kbar Λ y j K₀ i z) (Stacks.AlgebraicGeometry.poincareCompactSupportClassI B X f kbar Λ y j i xΛ)

omit [CompactSpace (kbar ≃ₐ[k] kbar)] in
/-- **The trace of the class of the pairing is the degree-zero duality pairing** (BC3 and the
trace formula of the S6a bridge): for a degree-two cycle `x` of `Γ^Gal(I)`, a degree-zero cycle `z`
of `Γ^Gal(ℋom^•(I, K))` and the cocycle `zμ` of `Γ(X̄_k̄, K₀|)` with underlying element `⟨x, z⟩`,
`tr` of the class of `zμ` is the pairing of the class of `x` in `T₀(M)` with the class of `θ_z`. -/
theorem _root_.Stacks.AlgebraicGeometry.trace_poincareCompactSupportClassK_eq_compactSupportDegreeZeroPairing
    (hn : IsUnit (((Fintype.card Λ) : ℕ) : kbar)) (i : letI := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
      haveI : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
      Stacks.AlgebraicGeometry.PoincareIndex B X (y.map (Stacks.AlgebraicGeometry.fieldBaseChangeObjProj B X f kbar
        (Stacks.AlgebraicGeometry.contains_fieldBaseChange_of_isCurve B X f kbar)).hom) Λ f j)
    (x : letI := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
      haveI : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
      (Stacks.ContinuousCohomology.underlyingAb.{0, u, u + 1} Λ
        (galoisHomOpA (Over.mk j.toBase) kbar i.I.cocomplex)).cycles 2)
    (xΛ : letI := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
      haveI : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
      (((etaleModuleGlobalSections.{u, 0} Λ
        (fieldBaseChange (Over.mk j.toBase) kbar)).mapHomologicalComplex _).obj
          (((etaleModuleInverseImage.{u, 0} Λ
            (fieldBaseChangeProj (Over.mk j.toBase) kbar)).mapHomologicalComplex _).obj
              i.I.cocomplex)).cycles ((2 : ℕ) : ℤ))
    (hx : letI := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
      haveI : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
      (HomologicalComplex.iCycles (((etaleModuleGlobalSections.{u, 0} Λ
        (fieldBaseChange (Over.mk j.toBase) kbar)).mapHomologicalComplex _).obj
          (((etaleModuleInverseImage.{u, 0} Λ
            (fieldBaseChangeProj (Over.mk j.toBase) kbar)).mapHomologicalComplex _).obj
              i.I.cocomplex)) ((2 : ℕ) : ℤ)).hom xΛ =
        ((Stacks.ContinuousCohomology.underlyingAb.{0, u, u + 1} Λ
        (galoisHomOpA (Over.mk j.toBase) kbar i.I.cocomplex)).iCycles 2).hom x)
    (z : letI := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
      haveI : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
      (Stacks.ContinuousCohomology.underlyingAb.{0, u, u + 1} Λᵐᵒᵖ
        (galoisHomOpE (Over.mk j.toBase) kbar i.I.cocomplex
            (Stacks.AlgebraicGeometry.cyclotomicIntResolution B X f kbar y (Fintype.card Λ) j K₀))).cycles 0)
    (zμ : letI := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
      haveI : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
      (((etaleModuleGlobalSections.{u, 0} (ZMod (Fintype.card Λ))
        (fieldBaseChange (Over.mk j.toBase) kbar)).mapHomologicalComplex _).obj
          (((etaleModuleInverseImage.{u, 0} (ZMod (Fintype.card Λ))
            (fieldBaseChangeProj (Over.mk j.toBase) kbar)).mapHomologicalComplex _).obj
              K₀.cocomplex)).cycles ((2 : ℕ) : ℤ))
    (hzμ : letI := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
      haveI : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
      (fieldBaseChangeGlobalSectionsRestrictScalarsIso (Int.castRingHom (ZMod (Fintype.card Λ)))
        (Over.mk j.toBase) kbar (K₀.cocomplex.X 2)).hom.hom
          (galoisHomOpPair (Over.mk j.toBase) kbar i.I.cocomplex
              (Stacks.AlgebraicGeometry.cyclotomicIntResolution B X f kbar y (Fintype.card Λ) j K₀) 2 0 2 (zero_add 2)
            ((Stacks.ContinuousCohomology.underlyingAb.{0, u, u + 1} Λ
        (galoisHomOpA (Over.mk j.toBase) kbar i.I.cocomplex)).iCycles 2 x)
            ((Stacks.ContinuousCohomology.underlyingAb.{0, u, u + 1} Λᵐᵒᵖ
        (galoisHomOpE (Over.mk j.toBase) kbar i.I.cocomplex
            (Stacks.AlgebraicGeometry.cyclotomicIntResolution B X f kbar y (Fintype.card Λ) j K₀))).iCycles 0 z)) =
        (HomologicalComplex.iCycles (((etaleModuleGlobalSections.{u, 0} (ZMod (Fintype.card Λ))
        (fieldBaseChange (Over.mk j.toBase) kbar)).mapHomologicalComplex _).obj
          (((etaleModuleInverseImage.{u, 0} (ZMod (Fintype.card Λ))
            (fieldBaseChangeProj (Over.mk j.toBase) kbar)).mapHomologicalComplex _).obj
              K₀.cocomplex)) ((2 : ℕ) : ℤ)).hom zμ) :
    letI := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
    haveI : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
    Stacks.AlgebraicGeometry.compactSupportCyclotomicTrace B X f kbar y (Fintype.card Λ) j hn
        (Stacks.AlgebraicGeometry.poincareCompactSupportClassK B X f kbar Λ y j K₀ zμ) =
      Stacks.AlgebraicGeometry.compactSupportDegreeZeroPairing B X f kbar Λ y j hn i.M
        ((Stacks.AlgebraicGeometry.compactSupportRepresentationHomologyZeroIso B X _ Λ f j kbar i.M).inv.hom
            (Stacks.AlgebraicGeometry.poincareCompactSupportClassI B X f kbar Λ y j i xΛ))
        (Stacks.AlgebraicGeometry.geometricCyclotomicDualHomEquiv B X f kbar Λ y i.M
          (compactSupportOpenRestriction f j kbar (algebraMap (ZMod (Fintype.card Λ)) Λ) _ _
            (Stacks.AlgebraicGeometry.poincareTheta B X f kbar Λ y j K₀ i z))) :=
  (Stacks.AlgebraicGeometry.trace_poincareCompactSupportClassK_eq B X f kbar Λ y j K₀ hn i x xΛ hx z zμ hzμ).trans
    (Stacks.AlgebraicGeometry.trace_restrictScalarsMapOfBar_poincareTheta B X f kbar Λ y j K₀ hn i xΛ z)

omit [Smooth f] [GeometricallyConnected f] [IsAlgClosed kbar] [CompactSpace (kbar ≃ₐ[k] kbar)]
  [Algebra (ZMod (Fintype.card Λ)) Λ] in
/-- The class in `H²(Γ^Gal(I))` of a cycle `a`, read in `H²_c(X_k̄, ℱ_M)`, is the class of the
same sections in `Γ(X̄_k̄, I|)`. -/
theorem _root_.Stacks.AlgebraicGeometry.poincareAHomologyIso_hom_homologyπ (i : letI := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
      haveI : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
      Stacks.AlgebraicGeometry.PoincareIndex B X (y.map (Stacks.AlgebraicGeometry.fieldBaseChangeObjProj B X f kbar
        (Stacks.AlgebraicGeometry.contains_fieldBaseChange_of_isCurve B X f kbar)).hom) Λ f j)
    (a : letI := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
      haveI : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
      (Stacks.ContinuousCohomology.underlyingAb.{0, u, u + 1} Λ
        (galoisHomOpA (Over.mk j.toBase) kbar i.I.cocomplex)).cycles 2) :
    letI := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
    haveI : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
    (Stacks.AlgebraicGeometry.poincareAHomologyIso kbar i 2).hom ((Stacks.ContinuousCohomology.underlyingAb.{0, u, u + 1} Λ
        (galoisHomOpA (Over.mk j.toBase) kbar i.I.cocomplex)).homologyπ 2 a) =
      Stacks.AlgebraicGeometry.poincareCompactSupportClassI B X f kbar Λ y j i
          (((HomologicalComplex.sc (((etaleModuleGlobalSections.{u, 0} Λ
        (fieldBaseChange (Over.mk j.toBase) kbar)).mapHomologicalComplex _).obj
          (((etaleModuleInverseImage.{u, 0} Λ
            (fieldBaseChangeProj (Over.mk j.toBase) kbar)).mapHomologicalComplex _).obj
              i.I.cocomplex)) 2).mapCyclesIso (forget₂ (ModuleCat Λ) AddCommGrpCat)).hom a) := by
  let := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
  have : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
  have h := ConcreteCategory.congr_hom
    (Stacks.StacksDraft.DerivedCategoryHomology.mapCyclesIso_hom_map_homologyπ
      (HomologicalComplex.sc (((etaleModuleGlobalSections.{u, 0} Λ
        (fieldBaseChange (Over.mk j.toBase) kbar)).mapHomologicalComplex _).obj
          (((etaleModuleInverseImage.{u, 0} Λ
            (fieldBaseChangeProj (Over.mk j.toBase) kbar)).mapHomologicalComplex _).obj
              i.I.cocomplex)) 2) (forget₂ (ModuleCat Λ) AddCommGrpCat)) a
  exact (congrArg (fun w => (forget₂ (ModuleCat Λ) AddCommGrpCat).map
    (galoisCompactSupportResolutionIso (f := f) kbar _ i.I 2).hom w) h).symm

omit [Smooth f] [GeometricallyConnected f] [IsAlgClosed kbar] [CompactSpace (kbar ≃ₐ[k] kbar)]
  [Fintype Λ] [Algebra (ZMod (Fintype.card Λ)) Λ] in
/-- The cycle of `Γ(X̄_k̄, I|)` underlying a cycle `a` of `Γ^Gal(I)` has the same sections. -/
theorem _root_.Stacks.AlgebraicGeometry.iCycles_mapCyclesIso_hom_poincare [Finite Λ] (i : letI := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
      Stacks.AlgebraicGeometry.PoincareIndex B X (y.map (Stacks.AlgebraicGeometry.fieldBaseChangeObjProj B X f kbar
        (Stacks.AlgebraicGeometry.contains_fieldBaseChange_of_isCurve B X f kbar)).hom) Λ f j)
    (a : letI := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
      (Stacks.ContinuousCohomology.underlyingAb.{0, u, u + 1} Λ
        (galoisHomOpA (Over.mk j.toBase) kbar i.I.cocomplex)).cycles 2) :
    letI := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
    (HomologicalComplex.iCycles (((etaleModuleGlobalSections.{u, 0} Λ
        (fieldBaseChange (Over.mk j.toBase) kbar)).mapHomologicalComplex _).obj
          (((etaleModuleInverseImage.{u, 0} Λ
            (fieldBaseChangeProj (Over.mk j.toBase) kbar)).mapHomologicalComplex _).obj
              i.I.cocomplex)) ((2 : ℕ) : ℤ)).hom
                  (((HomologicalComplex.sc (((etaleModuleGlobalSections.{u, 0} Λ
        (fieldBaseChange (Over.mk j.toBase) kbar)).mapHomologicalComplex _).obj
          (((etaleModuleInverseImage.{u, 0} Λ
            (fieldBaseChangeProj (Over.mk j.toBase) kbar)).mapHomologicalComplex _).obj
              i.I.cocomplex)) 2).mapCyclesIso (forget₂ (ModuleCat Λ) AddCommGrpCat)).hom a) =
      ((Stacks.ContinuousCohomology.underlyingAb.{0, u, u + 1} Λ
        (galoisHomOpA (Over.mk j.toBase) kbar i.I.cocomplex)).iCycles 2).hom a := by
  let := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
  exact ConcreteCategory.congr_hom (ShortComplex.mapCyclesIso_hom_iCycles
    (HomologicalComplex.sc (((etaleModuleGlobalSections.{u, 0} Λ
        (fieldBaseChange (Over.mk j.toBase) kbar)).mapHomologicalComplex _).obj
          (((etaleModuleInverseImage.{u, 0} Λ
            (fieldBaseChangeProj (Over.mk j.toBase) kbar)).mapHomologicalComplex _).obj
              i.I.cocomplex)) 2) (forget₂ (ModuleCat Λ) AddCommGrpCat)) a


/-- **The top-degree pairing of the Poincaré pairing is the degree-zero duality pairing**: for a
degree-two cycle `a` of `Γ^Gal(I)` and a degree-zero cycle `z` of `Γ^Gal(ℋom^•(I, K))`, the pairing
of their classes, read in `ℚ/ℤ` through a trace lift `t`, is the pairing
`AlgebraicGeometry.compactSupportDegreeZeroPairing` of the class of `a` in `T₀(M)` with the class
of `θ_z` in `Hom_N(M, μ_n)`. -/
theorem _root_.Stacks.AlgebraicGeometry.poincarePairing_topDegreePairing_homologyπ (hn : IsUnit (((Fintype.card Λ) : ℕ) : kbar))
    (t : letI := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
      haveI : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
      (show CochainComplex
          (Stacks.Injectives.ContinuousModule.{0, u, max u (u + 1)} ℤ (kbar ≃ₐ[k] kbar)) ℤ from
        galoisHomOpG (Over.mk j.toBase) kbar
            (Stacks.AlgebraicGeometry.cyclotomicIntResolution B X f kbar y (Fintype.card Λ) j K₀)) ⟶
        Stacks.ContinuousCohomology.traceTarget.{u, u + 1} (kbar ≃ₐ[k] kbar) 2)
    (ht : letI := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
      haveI : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
      DerivedCategory.Q.map t =
        @Stacks.ContinuousCohomology.derivedTraceOfIsLE.{u, u + 1} (kbar ≃ₐ[k] kbar) _ _ _
          (show CochainComplex
              (Stacks.Injectives.ContinuousModule.{0, u, max u (u + 1)} ℤ (kbar ≃ₐ[k] kbar)) ℤ from
        galoisHomOpG (Over.mk j.toBase) kbar
            (Stacks.AlgebraicGeometry.cyclotomicIntResolution B X f kbar y (Fintype.card Λ) j K₀)) 2
          (Stacks.AlgebraicGeometry.isLE_galoisHomOpG_cyclotomic B X f kbar y (Fintype.card Λ) j K₀)
          (Stacks.AlgebraicGeometry.galoisHomOpCyclotomicTrace B X f kbar y (Fintype.card Λ) j K₀ hn) ≫
        (@DerivedCategory.Q
            (Stacks.Injectives.ContinuousModule.{0, u, max u (u + 1)} ℤ (kbar ≃ₐ[k] kbar))
          _ _ (HasDerivedCategory.standard _)).map
            (Stacks.ContinuousCohomology.traceTargetι.{u, u + 1} (kbar ≃ₐ[k] kbar) 2))
    (i : letI := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
      haveI : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
      Stacks.AlgebraicGeometry.PoincareIndex B X (y.map (Stacks.AlgebraicGeometry.fieldBaseChangeObjProj B X f kbar
        (Stacks.AlgebraicGeometry.contains_fieldBaseChange_of_isCurve B X f kbar)).hom) Λ f j)
    (a : letI := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
      haveI : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
      (Stacks.ContinuousCohomology.underlyingAb.{0, u, u + 1} Λ
        (galoisHomOpA (Over.mk j.toBase) kbar i.I.cocomplex)).cycles 2)
    (z : letI := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
      haveI : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
      (Stacks.ContinuousCohomology.underlyingAb.{0, u, u + 1} Λᵐᵒᵖ
        (galoisHomOpE (Over.mk j.toBase) kbar i.I.cocomplex
            (Stacks.AlgebraicGeometry.cyclotomicIntResolution B X f kbar y (Fintype.card Λ) j K₀))).cycles 0) :
    letI := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
    haveI : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
    ((Stacks.ContinuousCohomology.traceTargetShiftHomologyIso.{u, u + 1}
      (kbar ≃ₐ[k] kbar) 2).addCommGroupIsoToAddEquiv.trans AddEquiv.ulift)
        (((Stacks.AlgebraicGeometry.poincarePairing kbar (Stacks.AlgebraicGeometry.cyclotomicIntResolution B X f kbar y (Fintype.card Λ) j K₀) t
            i).topDegreePairing 2 ((Stacks.ContinuousCohomology.underlyingAb.{0, u, u + 1} Λ
        (galoisHomOpA (Over.mk j.toBase) kbar i.I.cocomplex)).homologyπ 2 a)).hom
            ((Stacks.ContinuousCohomology.underlyingAb.{0, u, u + 1} Λᵐᵒᵖ
        (galoisHomOpE (Over.mk j.toBase) kbar i.I.cocomplex
            (Stacks.AlgebraicGeometry.cyclotomicIntResolution B X f kbar y (Fintype.card Λ) j K₀))).homologyπ 0 z)) =
      Stacks.AlgebraicGeometry.compactSupportDegreeZeroPairing B X f kbar Λ y j hn i.M
          (((Stacks.AlgebraicGeometry.poincareAHomologyIso kbar i 2).addCommGroupIsoToAddEquiv.toEquiv.trans
          (Stacks.AlgebraicGeometry.compactSupportRepresentationHomologyZeroIso B X _ Λ f j kbar
              i.M).symm.toLinearEquiv.toEquiv)
              ((Stacks.ContinuousCohomology.underlyingAb.{0, u, u + 1} Λ
        (galoisHomOpA (Over.mk j.toBase) kbar i.I.cocomplex)).homologyπ 2 a))
        (Stacks.AlgebraicGeometry.geometricCyclotomicDualHomEquiv B X f kbar Λ y i.M
          (compactSupportOpenRestriction f j kbar (algebraMap (ZMod (Fintype.card Λ)) Λ) _ _
            (Stacks.AlgebraicGeometry.poincareTheta B X f kbar Λ y j K₀ i z))) := by
  let := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
  have : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
  obtain ⟨cG, hcG⟩ := Stacks.CochainComplex.exists_iCycles_eq
      (Stacks.ContinuousCohomology.underlyingAb.{0, u, u + 1} ℤ
        (galoisHomOpG (Over.mk j.toBase) kbar
            (Stacks.AlgebraicGeometry.cyclotomicIntResolution B X f kbar y (Fintype.card Λ) j K₀))) 2
    ((galoisHomOpComplexPairing (Over.mk j.toBase) kbar i.I.cocomplex
        (Stacks.AlgebraicGeometry.cyclotomicIntResolution B X f kbar y (Fintype.card Λ) j K₀)).pair 2 0 2
      (zero_add 2) ((Stacks.ContinuousCohomology.underlyingAb.{0, u, u + 1} Λ
        (galoisHomOpA (Over.mk j.toBase) kbar i.I.cocomplex)).iCycles 2 a)
            ((Stacks.ContinuousCohomology.underlyingAb.{0, u, u + 1} Λᵐᵒᵖ
        (galoisHomOpE (Over.mk j.toBase) kbar i.I.cocomplex
            (Stacks.AlgebraicGeometry.cyclotomicIntResolution B X f kbar y (Fintype.card Λ) j K₀))).iCycles 0 z))
    (Stacks.ContinuousCohomology.ComplexPairing.d_pair_iCycles.{u, u + 1}
      (galoisHomOpComplexPairing (Over.mk j.toBase) kbar i.I.cocomplex
          (Stacks.AlgebraicGeometry.cyclotomicIntResolution B X f kbar y (Fintype.card Λ) j K₀)) 2 a z)
  have hdμ : ((((etaleModuleGlobalSections.{u, 0} (ZMod (Fintype.card Λ))
        (fieldBaseChange (Over.mk j.toBase) kbar)).mapHomologicalComplex _).obj
          (((etaleModuleInverseImage.{u, 0} (ZMod (Fintype.card Λ))
            (fieldBaseChangeProj (Over.mk j.toBase) kbar)).mapHomologicalComplex _).obj
              K₀.cocomplex)).d 2 (2 + 1)).hom
      ((fieldBaseChangeGlobalSectionsRestrictScalarsIso (Int.castRingHom (ZMod (Fintype.card Λ)))
        (Over.mk j.toBase) kbar (K₀.cocomplex.X 2)).hom.hom
            ((Stacks.ContinuousCohomology.underlyingAb.{0, u, u + 1} ℤ
        (galoisHomOpG (Over.mk j.toBase) kbar
            (Stacks.AlgebraicGeometry.cyclotomicIntResolution B X f kbar y (Fintype.card Λ) j K₀))).iCycles 2 cG)) = 0 := by
    have e := congrArg
        (fun φ => ModuleCat.Hom.hom φ ((Stacks.ContinuousCohomology.underlyingAb.{0, u, u + 1} ℤ
        (galoisHomOpG (Over.mk j.toBase) kbar
            (Stacks.AlgebraicGeometry.cyclotomicIntResolution B X f kbar y (Fintype.card Λ) j K₀))).iCycles 2 cG))
      (fieldBaseChangeGlobalSectionsRestrictScalarsIso_hom_naturality
        (Int.castRingHom (ZMod (Fintype.card Λ))) (Over.mk j.toBase) kbar
            (K₀.cocomplex.d 2 (2 + 1)))
    have hw : (Stacks.ContinuousCohomology.underlyingAb.{0, u, u + 1} ℤ
        (galoisHomOpG (Over.mk j.toBase) kbar
            (Stacks.AlgebraicGeometry.cyclotomicIntResolution B X f kbar y (Fintype.card Λ) j K₀))).d 2 (2 + 1)
            ((Stacks.ContinuousCohomology.underlyingAb.{0, u, u + 1} ℤ
        (galoisHomOpG (Over.mk j.toBase) kbar
            (Stacks.AlgebraicGeometry.cyclotomicIntResolution B X f kbar y (Fintype.card Λ) j K₀))).iCycles 2 cG) = 0 :=
      congrArg (fun φ => AddCommGrpCat.Hom.hom φ cG)
          ((Stacks.ContinuousCohomology.underlyingAb.{0, u, u + 1} ℤ
        (galoisHomOpG (Over.mk j.toBase) kbar
            (Stacks.AlgebraicGeometry.cyclotomicIntResolution B X f kbar y (Fintype.card Λ) j K₀))).iCycles_d 2 (2 + 1))
    exact e.symm.trans ((congrArg (fieldBaseChangeGlobalSectionsRestrictScalarsIso
      (Int.castRingHom (ZMod (Fintype.card Λ))) (Over.mk j.toBase) kbar
        (K₀.cocomplex.X (2 + 1))).hom.hom hw).trans (map_zero _))
  obtain ⟨zμ, hzμ⟩ := Stacks.CochainComplex.exists_iCycles_eq_moduleCat
      (((etaleModuleGlobalSections.{u, 0} (ZMod (Fintype.card Λ))
        (fieldBaseChange (Over.mk j.toBase) kbar)).mapHomologicalComplex _).obj
          (((etaleModuleInverseImage.{u, 0} (ZMod (Fintype.card Λ))
            (fieldBaseChangeProj (Over.mk j.toBase) kbar)).mapHomologicalComplex _).obj
              K₀.cocomplex)) 2 _ hdμ
  have hx := Stacks.AlgebraicGeometry.iCycles_mapCyclesIso_hom_poincare B X f kbar Λ y j i a
  have s1 :=
      @Stacks.ContinuousCohomology.postcomp_topDegreePairing_homologyπ_of_traceLift.{u, u + 1}
    (kbar ≃ₐ[k] kbar) _ _ _ _ _ _ _ _ _ _ _
    (galoisHomOpComplexPairing (Over.mk j.toBase) kbar i.I.cocomplex
        (Stacks.AlgebraicGeometry.cyclotomicIntResolution B X f kbar y (Fintype.card Λ) j K₀)) 2
    (Stacks.AlgebraicGeometry.isLE_galoisHomOpG_cyclotomic B X f kbar y (Fintype.card Λ) j K₀)
    (Stacks.AlgebraicGeometry.galoisHomOpCyclotomicTrace B X f kbar y (Fintype.card Λ) j K₀ hn) t ht a z cG hcG
  have sT := Stacks.AlgebraicGeometry.trace_mapHomologyIso_homologyπ B X f kbar y (Fintype.card Λ) j K₀ hn cG zμ hzμ.symm
  have s3 := Stacks.AlgebraicGeometry.trace_poincareCompactSupportClassK_eq_compactSupportDegreeZeroPairing B X f
      kbar Λ y j K₀ hn i a
    (((HomologicalComplex.sc (((etaleModuleGlobalSections.{u, 0} Λ
        (fieldBaseChange (Over.mk j.toBase) kbar)).mapHomologicalComplex _).obj
          (((etaleModuleInverseImage.{u, 0} Λ
            (fieldBaseChangeProj (Over.mk j.toBase) kbar)).mapHomologicalComplex _).obj
              i.I.cocomplex)) 2).mapCyclesIso (forget₂ (ModuleCat Λ) AddCommGrpCat)).hom a) hx z zμ
                  ((congrArg (fieldBaseChangeGlobalSectionsRestrictScalarsIso
      (Int.castRingHom (ZMod (Fintype.card Λ))) (Over.mk j.toBase) kbar (K₀.cocomplex.X 2)).hom.hom
        hcG).symm.trans hzμ.symm)
  have s5 := congrArg (Stacks.AlgebraicGeometry.compactSupportRepresentationHomologyZeroIso B X _ Λ f j kbar i.M).inv.hom
    (Stacks.AlgebraicGeometry.poincareAHomologyIso_hom_homologyπ B X f kbar Λ y j i a)
  have sB := Stacks.AlgebraicGeometry.forgetAb_map_traceLift_galoisModules kbar
    (galoisHomOpG (Over.mk j.toBase) kbar
        (Stacks.AlgebraicGeometry.cyclotomicIntResolution B X f kbar y (Fintype.card Λ) j K₀))
    (Stacks.AlgebraicGeometry.galoisHomOpCyclotomicTrace B X f kbar y (Fintype.card Λ) j K₀ hn) cG
  refine ((congrArg ULift.down ((s1.trans sB).trans sT)).trans ?_).trans (s3.trans
    (congrArg
        (fun α => Stacks.AlgebraicGeometry.compactSupportDegreeZeroPairing B X f kbar Λ y j hn i.M α
        (Stacks.AlgebraicGeometry.geometricCyclotomicDualHomEquiv B X f kbar Λ y i.M
          (compactSupportOpenRestriction f j kbar (algebraMap (ZMod (Fintype.card Λ)) Λ) _ _
            (Stacks.AlgebraicGeometry.poincareTheta B X f kbar Λ y j K₀ i z)))) s5.symm))
  with_reducible exact Stacks.AlgebraicGeometry.ulift_down_up_hom_homologyπ_two_natCast _ _ zμ

/-- **The base case of the Poincaré duality of Tag 03VM, for `n = Fintype.card Λ`**: for a lift
`t` of the trace, the map of the Poincaré pairing of a member `i` of the family is an isomorphism
on `H²`. The top-degree pairing is the perfect degree-zero duality pairing
(`AlgebraicGeometry.poincarePairing_topDegreePairing_homologyπ`), read through the injective map
`β ↦ θ_β|` between groups of the same order. -/
theorem _root_.Stacks.AlgebraicGeometry.isIso_homologyMap_poincarePairing_two_of_fintypeCard
    (hn : IsUnit (((Fintype.card Λ) : ℕ) : kbar)) (t : letI := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
      haveI : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
      (show CochainComplex
          (Stacks.Injectives.ContinuousModule.{0, u, max u (u + 1)} ℤ (kbar ≃ₐ[k] kbar)) ℤ from
        galoisHomOpG (Over.mk j.toBase) kbar
            (Stacks.AlgebraicGeometry.cyclotomicIntResolution B X f kbar y (Fintype.card Λ) j K₀)) ⟶
        Stacks.ContinuousCohomology.traceTarget.{u, u + 1} (kbar ≃ₐ[k] kbar) 2)
    (ht : letI := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
      haveI : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
      DerivedCategory.Q.map t =
        @Stacks.ContinuousCohomology.derivedTraceOfIsLE.{u, u + 1} (kbar ≃ₐ[k] kbar) _ _ _
          (show CochainComplex
              (Stacks.Injectives.ContinuousModule.{0, u, max u (u + 1)} ℤ (kbar ≃ₐ[k] kbar)) ℤ from
        galoisHomOpG (Over.mk j.toBase) kbar
            (Stacks.AlgebraicGeometry.cyclotomicIntResolution B X f kbar y (Fintype.card Λ) j K₀)) 2
          (Stacks.AlgebraicGeometry.isLE_galoisHomOpG_cyclotomic B X f kbar y (Fintype.card Λ) j K₀)
          (Stacks.AlgebraicGeometry.galoisHomOpCyclotomicTrace B X f kbar y (Fintype.card Λ) j K₀ hn) ≫
        (@DerivedCategory.Q
            (Stacks.Injectives.ContinuousModule.{0, u, max u (u + 1)} ℤ (kbar ≃ₐ[k] kbar))
          _ _ (HasDerivedCategory.standard _)).map
            (Stacks.ContinuousCohomology.traceTargetι.{u, u + 1} (kbar ≃ₐ[k] kbar) 2))
    (i : letI := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
      haveI : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
      Stacks.AlgebraicGeometry.PoincareIndex B X (y.map (Stacks.AlgebraicGeometry.fieldBaseChangeObjProj B X f kbar
        (Stacks.AlgebraicGeometry.contains_fieldBaseChange_of_isCurve B X f kbar)).hom) Λ f j) :
    letI := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
    haveI : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
    IsIso (HomologicalComplex.homologyMap
      (Stacks.ContinuousCohomology.internalHomComplexOfPairing
          (Stacks.AlgebraicGeometry.poincarePairing kbar
            (Stacks.AlgebraicGeometry.cyclotomicIntResolution B X f kbar y (Fintype.card Λ) j K₀) t i)) 2) := by
  let := Stacks.AlgebraicGeometry.connectedSpace_of_isCurve B X f
  have : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
  refine
    Stacks.ContinuousCohomology.isIso_homologyMap_internalHomComplexOfPairing_of_bijective 2 _ ?_
  have hcard := Stacks.AlgebraicGeometry.natCard_homology_zero_galoisHomOpE_poincare B X f kbar Λ y j K₀ hn i
  have := Stacks.AlgebraicGeometry.finite_homology_zero_galoisHomOpE_poincare B X f kbar Λ y j K₀ hn i
  have : Finite ((Stacks.AlgebraicGeometry.geometricCyclotomicDualInvariants B X f kbar Λ y).obj (op i.M)) :=
    Nat.finite_of_card_ne_zero (hcard ▸ Nat.card_ne_zero.2 ⟨inferInstance, inferInstance⟩)
  refine Stacks.ContinuousCohomology.bijective_of_pairing_transport_of_natCard_eq
    (fun x => (Stacks.AlgebraicGeometry.poincarePairing kbar
      (Stacks.AlgebraicGeometry.cyclotomicIntResolution B X f kbar y (Fintype.card Λ) j K₀) t i).topDegreePairing 2 x)
    (fun α => Stacks.AlgebraicGeometry.compactSupportDegreeZeroPairing B X f kbar Λ y j hn i.M α)
    ((Stacks.AlgebraicGeometry.poincareAHomologyIso kbar i 2).addCommGroupIsoToAddEquiv.toEquiv.trans
          (Stacks.AlgebraicGeometry.compactSupportRepresentationHomologyZeroIso B X _ Λ f j kbar
              i.M).symm.toLinearEquiv.toEquiv)
    ((Stacks.ContinuousCohomology.traceTargetShiftHomologyIso.{u, u + 1}
      (kbar ≃ₐ[k] kbar) 2).addCommGroupIsoToAddEquiv.trans AddEquiv.ulift)
    ((Stacks.ContinuousCohomology.underlyingAb.{0, u, u + 1} Λᵐᵒᵖ
        (galoisHomOpE (Over.mk j.toBase) kbar i.I.cocomplex
            (Stacks.AlgebraicGeometry.cyclotomicIntResolution B X f kbar y (Fintype.card Λ) j K₀))).homologyπ 0).hom
    ((AddCommGrpCat.epi_iff_surjective _).1 inferInstance)
    (fun z => Stacks.AlgebraicGeometry.geometricCyclotomicDualHomEquiv B X f kbar Λ y i.M
          (compactSupportOpenRestriction f j kbar (algebraMap (ZMod (Fintype.card Λ)) Λ) _ _
            (Stacks.AlgebraicGeometry.poincareTheta B X f kbar Λ y j K₀ i z)))
    ?_ (Stacks.AlgebraicGeometry.bijective_compactSupportDegreeZeroPairing B X f kbar Λ y j hn i.M)
    (fun b hb => CharacterModule.exists_character_apply_ne_zero_of_ne_zero hb) ?_ hcard
  · intro x z
    obtain ⟨a, rfl⟩ :=
        (AddCommGrpCat.epi_iff_surjective ((Stacks.ContinuousCohomology.underlyingAb.{0, u, u + 1} Λ
        (galoisHomOpA (Over.mk j.toBase) kbar i.I.cocomplex)).homologyπ 2)).1 inferInstance x
    exact Stacks.AlgebraicGeometry.poincarePairing_topDegreePairing_homologyπ B X f kbar Λ y j K₀ hn t ht i a z
  · intro z hz
    apply Stacks.AlgebraicGeometry.homologyπ_eq_zero_of_poincareCocycleH0_eq_zero B X f kbar Λ y j K₀ i z
    have h0 : compactSupportOpenRestriction f j kbar (algebraMap (ZMod (Fintype.card Λ)) Λ)
        ((Stacks.AlgebraicGeometry.representationSheaf B X _ Λ).obj i.M)
        ((Stacks.AlgebraicGeometry.representationSheaf B X _ (ZMod (Fintype.card Λ))).obj
          (Stacks.AlgebraicGeometry.cyclotomicContinuousModule B X f kbar y (Fintype.card Λ))) 0 = 0 := by
      simp [compactSupportOpenRestriction, geometricSmoothModelCoefficientMap]
    have h1 := (Stacks.AlgebraicGeometry.geometricCyclotomicDualHomEquiv B X f kbar Λ y i.M).injective
      (hz.trans (map_zero _).symm)
    have h2 := (bijective_compactSupportOpenRestriction f j kbar
      (algebraMap (ZMod (Fintype.card Λ)) Λ) _ _).1 (h1.trans h0.symm)
    have h3 := restrictScalarsIntLift_spec (algebraMap (ZMod (Fintype.card Λ)) Λ) _
      ZMod.intCast_surjective (Stacks.AlgebraicGeometry.poincareCocycleH0 B X f kbar Λ y j K₀ i _
        (Stacks.AlgebraicGeometry.galoisHomOpE_d_iCycles_zero B X f kbar Λ y j K₀ i z))
    unfold Stacks.AlgebraicGeometry.poincareTheta at h2
    rw [h2, Functor.map_zero, Limits.comp_zero] at h3
    exact h3.symm

end AlgebraicGeometry

end
