module

public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.GenericFibreFieldPushout
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.ProperPushforwardPrincipalDivisorChart
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.ProperPushforwardOfDivisorChart

/-!
# The generic rank of the chart of a proper dominant morphism

Let `f : X ⟶ Y` be a proper dominant morphism of integral good algebraic spaces with
`dim_δ(X) = dim_δ(Y)`, and let `d` be a cartesian square of affine étale charts of `f` with `U → V`
finite. At every minimal prime `𝔭` of `A = Γ(V, 𝒪_V)` the ring `B = Γ(U, 𝒪_U)` has length
`[R(X) : R(Y)]` over the field `A_𝔭`. The fibre `G = U ×_V Spec κ(w)` at the point `w` of `𝔭` has
ring `B ⊗_A κ(w) = B_𝔭`, and it is also `R(X) ⊗_{R(Y)} κ(w)` by the generic fibre square of
`f` (`AlgebraicGeometry.Space.exists_isPullback_chartFibre`).
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped nonZeroDivisors TensorProduct

universe u

/-! ### Pure algebra -/

namespace Stacks.Length

/-- In a cocartesian square of rings `K → F`, `K → L`, `F → T`, `L → T` with `K` and `F` fields,
`T` has the rank of `L` over `F`, and is finite over `F` if `L` is finite over `K`. -/
private theorem finite_and_finrank_eq_of_isPushout_ofHom {K F L T : Type u} [Field K] [Field F]
    [CommRing L] [CommRing T] (φ : K →+* F) (ψ : K →+* L) (β : F →+* T) (α : L →+* T)
    (h : IsPushout (CommRingCat.ofHom φ) (CommRingCat.ofHom ψ) (CommRingCat.ofHom β)
      (CommRingCat.ofHom α)) :
    letI : Algebra K L := ψ.toAlgebra
    letI : Algebra F T := β.toAlgebra
    (Module.Finite K L → Module.Finite F T) ∧ Module.finrank F T = Module.finrank K L := by
  let : Algebra K F := φ.toAlgebra
  let : Algebra K L := ψ.toAlgebra
  let : Algebra F T := β.toAlgebra
  let : Algebra L T := α.toAlgebra
  let : Algebra K T := (β.comp φ).toAlgebra
  have : IsScalarTower K F T := .of_algebraMap_eq' rfl
  have : IsScalarTower K L T := .of_algebraMap_eq'
    (AlgebraicGeometry.hom_comp_eq_of_isPushout_ofHom φ ψ β α h)
  have hp : Algebra.IsPushout K F L T :=
    AlgebraicGeometry.algebraIsPushout_of_isPushout_ofHom φ ψ β α h
  exact ⟨fun _ => Module.Finite.equiv hp.out.equiv,
    by rw [← (hp.out.equiv).finrank_eq, Module.finrank_baseChange]⟩

/-- **The rank of a base change of fields.** In a cocartesian square of commutative rings
`K → F`, `K → L`, `F → T`, `L → T` with `K` and `F` fields, `T` has rank `[L : K]` over `F`. -/
theorem finrank_eq_of_isPushout_ofHom {K F L T : Type u} [Field K] [Field F] [CommRing L]
    [CommRing T] (φ : K →+* F) (ψ : K →+* L) (β : F →+* T) (α : L →+* T)
    (h : IsPushout (CommRingCat.ofHom φ) (CommRingCat.ofHom ψ) (CommRingCat.ofHom β)
      (CommRingCat.ofHom α)) :
    letI : Algebra K L := ψ.toAlgebra
    letI : Algebra F T := β.toAlgebra
    Module.finrank F T = Module.finrank K L :=
  (finite_and_finrank_eq_of_isPushout_ofHom φ ψ β α h).2

/-- The length of a finite algebra over a field, for the algebra structure of a ring map, is its
rank. -/
theorem length_eq_finrank_of_ringHom {F T : Type u} [Field F] [CommRing T] (β : F →+* T)
    (hfin : letI : Algebra F T := β.toAlgebra
      Module.Finite F T) :
    letI : Algebra F T := β.toAlgebra
    Module.length F T = Module.finrank F T := by
  let : Algebra F T := β.toAlgebra
  have := hfin
  exact Module.length_eq_finrank F T

/-- **A base change of fields of a finite extension is finite.** -/
theorem finite_of_isPushout_ofHom {K F L T : Type u} [Field K] [Field F] [CommRing L]
    [CommRing T] (φ : K →+* F) (ψ : K →+* L) (β : F →+* T) (α : L →+* T)
    (h : IsPushout (CommRingCat.ofHom φ) (CommRingCat.ofHom ψ) (CommRingCat.ofHom β)
      (CommRingCat.ofHom α))
    (hfin : letI : Algebra K L := ψ.toAlgebra
      Module.Finite K L) :
    letI : Algebra F T := β.toAlgebra
    Module.Finite F T :=
  (finite_and_finrank_eq_of_isPushout_ofHom φ ψ β α h).1 hfin

/-- **A cocartesian square of rings with a localization at a prime as a corner computes the
length of the localization of the other corner.** Let `A → B`, `A → K`, `B → T`, `K → T` be a
cocartesian square with `K` a localization of `A` at a prime `𝔭` which is a field. Then
`length_{A_𝔭}(B_𝔭) = length_K(T)`. -/
theorem length_localizedModule_eq_length_of_isPushout_ofHom {A B K T : Type u} [CommRing A]
    [CommRing B] [CommRing K] [CommRing T] (φ : A →+* B) (ψ : A →+* K) (β : B →+* T)
    (α : K →+* T)
    (h : IsPushout (CommRingCat.ofHom φ) (CommRingCat.ofHom ψ) (CommRingCat.ofHom β)
      (CommRingCat.ofHom α)) (P : Ideal A) [P.IsPrime]
    (hloc : letI : Algebra A K := ψ.toAlgebra
      IsLocalization.AtPrime K P) :
    letI : Algebra A B := φ.toAlgebra
    letI : Algebra K T := α.toAlgebra
    Module.length (Localization.AtPrime P) (LocalizedModule P.primeCompl B) =
      Module.length K T := by
  let : Algebra A B := φ.toAlgebra
  let : Algebra A K := ψ.toAlgebra
  let : Algebra B T := β.toAlgebra
  let : Algebra K T := α.toAlgebra
  let : Algebra A T := (α.comp ψ).toAlgebra
  have : IsScalarTower A K T := .of_algebraMap_eq' rfl
  have : IsScalarTower A B T := .of_algebraMap_eq'
    (AlgebraicGeometry.hom_comp_eq_of_isPushout_ofHom φ ψ β α h).symm
  have hp : Algebra.IsPushout A K B T :=
    AlgebraicGeometry.algebraIsPushout_of_isPushout_ofHom ψ φ α β h.flip
  have := hloc
  have : IsLocalizedModule P.primeCompl (IsScalarTower.toAlgHom A B T).toLinearMap :=
    (isLocalizedModule_iff_isBaseChange P.primeCompl K _).mpr hp.out
  exact Module.length_eq_of_isLocalization_of_isLocalizedModule P.primeCompl K
    (IsScalarTower.toAlgHom A B T).toLinearMap

end Stacks.Length

namespace AlgebraicGeometry

/-- **The ring map of the canonical point `Spec κ(x) ⟶ X`** on global sections is the germ at
`x` followed by the residue map. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.fromSpecResidueField_appTop_comp_ΓSpecIso_hom (X : Scheme.{u}) (x : X) :
    (X.fromSpecResidueField x).appTop ≫ (Scheme.ΓSpecIso (X.residueField x)).hom =
      X.presheaf.germ ⊤ x trivial ≫ X.residue x := by
  simp only [Scheme.fromSpecResidueField, Scheme.fromSpecStalk_appTop, Scheme.Hom.comp_appTop,
    Category.assoc]
  rw [Scheme.ΓSpecIso_naturality]
  simp

namespace Space

attribute [local instance] Stacks.AlgebraicGeometry.Space.pointTopology

section GenericRank

variable (D : Stacks.AlgebraicGeometry.Space.BaseSpaceDimensionSituation.{u})
    {X Y : (Stacks.AlgebraicGeometry.BigFppfOver D.site D.base D.base_mem)ᵒᵖ ⥤ Type u}
    (sX : X ⟶ D.space) (hX : D.IsGood sX) (sY : Y ⟶ D.space) (hY : D.IsGood sY)
    (hintX : Stacks.AlgebraicGeometry.Space.IsIntegralSpace D.site D.base D.base_mem X)
    (hintY : Stacks.AlgebraicGeometry.Space.IsIntegralSpace D.site D.base D.base_mem Y)

/-- At a generic point `w` of an affine chart of an integral algebraic space, the residue field
`κ(w)` is the localization of the ring of the chart at the prime of `w`, for the algebra
structure of the canonical point `Spec κ(w) ⟶ V`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isLocalization_residueField_chartPrimeAt (Z : Stacks.AlgebraicGeometry.AlgebraicSpaces D.site D.base D.base_mem)
    (hZint : Stacks.AlgebraicGeometry.Space.IsIntegralSpace D.site D.base D.base_mem Z.obj)
    (V : Stacks.AlgebraicGeometry.Space.SmallEtale D.site D.base D.base_mem Z.obj) (hV : IsAffine (Stacks.AlgebraicGeometry.Space.chartScheme V))
    (w : Stacks.AlgebraicGeometry.Space.chartScheme V) (hw : w ∈ genericPoints (Stacks.AlgebraicGeometry.Space.chartScheme V)) :
    letI : Algebra (Stacks.AlgebraicGeometry.Space.chartRing D.site D.base D.base_mem Z.obj Z.property V)
        ((Stacks.AlgebraicGeometry.Space.chartScheme V).residueField w) :=
      (((Stacks.AlgebraicGeometry.Space.chartScheme V).presheaf.germ ⊤ w trivial) ≫ (Stacks.AlgebraicGeometry.Space.chartScheme V).residue w).hom.toAlgebra
    IsLocalization.AtPrime ((Stacks.AlgebraicGeometry.Space.chartScheme V).residueField w)
      (Stacks.AlgebraicGeometry.Space.chartPrimeAt D.site D.base D.base_mem Z.property V w) := by
  let : Algebra (Stacks.AlgebraicGeometry.Space.chartRing D.site D.base D.base_mem Z.obj Z.property V)
      ((Stacks.AlgebraicGeometry.Space.chartScheme V).residueField w) :=
    (((Stacks.AlgebraicGeometry.Space.chartScheme V).presheaf.germ ⊤ w trivial) ≫ (Stacks.AlgebraicGeometry.Space.chartScheme V).residue w).hom.toAlgebra
  let := (Stacks.AlgebraicGeometry.Space.chartGermHom D.site D.base D.base_mem Z.property V w).toAlgebra
  have := Stacks.AlgebraicGeometry.Space.isLocalization_stalk_chartPrimeAt D.site D.base D.base_mem Z.property V hV w
  have hred : IsReduced (Stacks.AlgebraicGeometry.Space.chartScheme V) :=
    (Stacks.AlgebraicGeometry.Space.exists_atlas_iff_forall_etale D.site D.base D.base_mem Z.obj
        (fun T : Scheme.{u} => IsReduced T)
      Z.property).mp (Stacks.AlgebraicGeometry.Space.IsIntegralSpace.hasEtaleLocalProperty_isReduced D.site D.base D.base_mem
          Z.obj hZint)
      V.obj.left V.obj.hom V.property
  have : Ring.KrullDimLE 0 ((Stacks.AlgebraicGeometry.Space.chartScheme V).presheaf.stalk w) :=
    Ring.krullDimLE_iff.mpr (le_of_eq
      ((Stacks.AlgebraicGeometry.ringKrullDim_stalk_eq_zero_iff_mem_genericPoints _ _).mpr hw))
  have hfield : IsField ((Stacks.AlgebraicGeometry.Space.chartScheme V).presheaf.stalk w) := Ring.KrullDimLE.isField_of_isReduced
  have hbij : Function.Bijective ((Stacks.AlgebraicGeometry.Space.chartScheme V).residue w).hom := by
    refine ⟨fun a b hab => ?_, Ideal.Quotient.mk_surjective⟩
    have h0 : a - b ∈ IsLocalRing.maximalIdeal ((Stacks.AlgebraicGeometry.Space.chartScheme V).presheaf.stalk w) := by
      rw [← IsLocalRing.residue_eq_zero_iff]
      change ((Stacks.AlgebraicGeometry.Space.chartScheme V).residue w).hom (a - b) = 0
      rw [map_sub, hab, sub_self]
    have hmax : IsLocalRing.maximalIdeal ((Stacks.AlgebraicGeometry.Space.chartScheme V).presheaf.stalk w) = ⊥ := by
      let := hfield.toField
      exact IsLocalRing.maximalIdeal_eq_bot
    rw [hmax, Ideal.mem_bot, sub_eq_zero] at h0
    exact h0
  let e : (Stacks.AlgebraicGeometry.Space.chartScheme V).presheaf.stalk w ≃ₐ[Stacks.AlgebraicGeometry.Space.chartRing D.site D.base D.base_mem Z.obj Z.property V]
      (Stacks.AlgebraicGeometry.Space.chartScheme V).residueField w :=
    AlgEquiv.ofCommutes (RingEquiv.ofBijective ((Stacks.AlgebraicGeometry.Space.chartScheme V).residue w).hom hbij)
      fun _ => rfl
  exact IsLocalization.isLocalization_of_algEquiv
    (Stacks.AlgebraicGeometry.Space.chartPrimeAt D.site D.base D.base_mem Z.property V w).primeCompl e


include hintX hintY in
/-- **The generic rank of the chart of a proper dominant morphism.** Let `f : X ⟶ Y` be proper,
carrying the generic point to the generic point, between integral good algebraic spaces of the same
δ-dimension, and let `d` be a cartesian square of affine étale charts of `f`. Then at every minimal
prime `𝔭` of `A = Γ(V, 𝒪_V)`,

`length_{A_𝔭}(B_𝔭) = [R(X) : R(Y)] · length_{A_𝔭}(A_𝔭)`, `B = Γ(U, 𝒪_U)`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.length_localizedModule_chartRing_eq_functionFieldDegree_mul {f : X ⟶ Y}
    (hfB : f ≫ sY = sX) (hf : Stacks.AlgebraicGeometry.Space.IsProper D.site D.base D.base_mem f)
    (hdom : Stacks.AlgebraicGeometry.Space.IsDominant D.site D.base D.base_mem f)
    (hdim : Stacks.AlgebraicGeometry.Space.deltaDimensionClosed D sX hX Set.univ isClosed_univ =
      Stacks.AlgebraicGeometry.Space.deltaDimensionClosed D sY hY Set.univ isClosed_univ)
    (d : Stacks.AlgebraicGeometry.Space.ChartDiagram D.site D.base D.base_mem X Y f)
    (hd : IsPullback d.U.obj.hom (yoneda.map d.g) f d.V.obj.hom)
    (hU : IsAffine (Stacks.AlgebraicGeometry.Space.chartScheme d.U)) (hV : IsAffine (Stacks.AlgebraicGeometry.Space.chartScheme d.V))
    (P : PrimeSpectrum (Stacks.AlgebraicGeometry.Space.chartRing D.site D.base D.base_mem Y hY.1 d.V))
    (hP : P.asIdeal ∈ minimalPrimes (Stacks.AlgebraicGeometry.Space.chartRing D.site D.base D.base_mem Y hY.1 d.V)) :
    letI := (Stacks.AlgebraicGeometry.Space.chartDiagramRestrict D.site D.base D.base_mem
      (X := ⟨X, hX.1⟩) (Y := ⟨Y, hY.1⟩) ⟨f⟩ d).toAlgebra
    Module.length (Localization.AtPrime P.asIdeal)
        (LocalizedModule P.asIdeal.primeCompl (Stacks.AlgebraicGeometry.Space.chartRing D.site D.base D.base_mem X hX.1 d.U)) =
      (Stacks.AlgebraicGeometry.Space.functionFieldDegreeAtGenericPoint D sX hX sY hY hintX f : ℕ∞) *
        Module.length (Localization.AtPrime P.asIdeal)
          (LocalizedModule P.asIdeal.primeCompl
            (Stacks.AlgebraicGeometry.Space.chartRing D.site D.base D.base_mem Y hY.1 d.V)) := by
  classical
  have hgen := Stacks.AlgebraicGeometry.Space.pointsMap_genericPoint_of_isDominant D.site D.base D.base_mem hX.1 hY.1 hintX hintY
    f hdom
  -- the point `w` of `P`, a generic point of `V` over the generic point of `Y`
  obtain ⟨w, hwP⟩ := (Stacks.AlgebraicGeometry.Space.bijective_chartPrimeAt D.site D.base D.base_mem hY.1 d.V hV).2 P
  subst hwP
  have : (Stacks.AlgebraicGeometry.Space.chartPrimeAt D.site D.base D.base_mem hY.1 d.V w).IsPrime := inferInstance
  have hwgen : w ∈ genericPoints (Stacks.AlgebraicGeometry.Space.chartScheme d.V) :=
    (Stacks.AlgebraicGeometry.Space.chartPrimeAt_mem_minimalPrimes_iff D.site D.base D.base_mem hY.1 d.V hV w).mp hP
  have hw : Stacks.AlgebraicGeometry.Space.chartSchemeToPoints D.site D.base D.base_mem Y d.V w =
      Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem X f
        (Stacks.AlgebraicGeometry.Space.genericPoint D.site D.base D.base_mem hX.1 hintX) := by
    rw [hgen]
    exact (Stacks.AlgebraicGeometry.Space.chartSchemeToPoints_eq_genericPoint_iff D.site D.base D.base_mem hY.1 hintY d.V w).mpr
      hwgen
  -- the generic fibre square
  obtain ⟨g0, fp, r, h1, -, -, hsq⟩ := Stacks.AlgebraicGeometry.Space.exists_isPullback_chartFibre D sX hX sY hY hintX hintY d hfB
    hf hgen hdim hd w hw
  have hg0 := Stacks.AlgebraicGeometry.Space.eq_specMap_residueFieldHom D.site D.base D.base_mem hY.1 hintX.2.1 hintY.2.1 f _ h1
  obtain ⟨φ₀, hφ₀⟩ := Stacks.AlgebraicGeometry.Space.exists_eq_specMap_of_hom_siteObject D.site D.base D.base_mem fp
  have h0 := (IsPullback.of_map_of_faithful yoneda hsq).map (Stacks.AlgebraicGeometry.BigFppfOver.toScheme D.site D.base
    D.base_mem)
  rw [show (Stacks.AlgebraicGeometry.BigFppfOver.toScheme D.site D.base D.base_mem).map g0 = _ from hg0,
    show (Stacks.AlgebraicGeometry.BigFppfOver.toScheme D.site D.base D.base_mem).map fp = _ from hφ₀] at h0
  have hpush₁ := Stacks.AlgebraicGeometry.isPushout_of_isPullback_specMap φ₀ _ h0
  have hrank₁ := Stacks.Length.finrank_eq_of_isPushout_ofHom φ₀ _ _ _ hpush₁
  have hfin₁ := Stacks.Length.finite_of_isPushout_ofHom φ₀ _ _ _ hpush₁
    (Stacks.AlgebraicGeometry.Space.finite_residueFieldHom_genericPoint_of_hasTranscendenceDegreeAt_zero D.site D.base D.base_mem
      hX.1 hY.1 hintX hintY f hf.2.1.1 hdom
      (Stacks.AlgebraicGeometry.Space.hasTranscendenceDegreeAt_genericPoint_eq_zero D sX sY hX hY hintX hintY f hfB hgen hdim))
  -- the fibre of the chart over `w`
  have : IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme D.site D.base D.base_mem).obj
      ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver D.site D.base D.base_mem X).obj d.U)) := hU
  have : IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme D.site D.base D.base_mem).obj
      ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver D.site D.base D.base_mem Y).obj d.V)) := hV
  have hpb₂ := (IsPullback.of_hasPullback d.g (Stacks.AlgebraicGeometry.Space.fibreChartFieldPoint D d w).siteHom).map yoneda
  have hpush₂ := Stacks.AlgebraicGeometry.Space.isPushout_appTop_of_isPullback_yoneda_fieldValuedPoint D.site D.base D.base_mem
    hpb₂
  have hψeq : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme D.site D.base D.base_mem).map
      (Stacks.AlgebraicGeometry.Space.fibreChartFieldPoint D d w).siteHom =
      (Stacks.AlgebraicGeometry.Space.chartScheme d.V).fromSpecResidueField w :=
    Stacks.AlgebraicGeometry.Space.map_siteFieldPointOfSchemeMap_value_left D.site D.base D.base_mem _ _ _
  set ψ : Stacks.AlgebraicGeometry.Space.chartRing D.site D.base D.base_mem Y hY.1 d.V →+* (Stacks.AlgebraicGeometry.Space.fibreChartFieldPoint D d w).carrier :=
    (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme D.site D.base D.base_mem).map
      (Stacks.AlgebraicGeometry.Space.fibreChartFieldPoint D d w).siteHom).appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of (Stacks.AlgebraicGeometry.Space.fibreChartFieldPoint D d w).carrier)).hom).hom with hψ
  have hψ' :
      ψ = ((Stacks.AlgebraicGeometry.Space.chartScheme d.V).presheaf.germ ⊤ w trivial ≫ (Stacks.AlgebraicGeometry.Space.chartScheme d.V).residue w).hom := by
    rw [hψ]
    refine congrArg CommRingCat.Hom.hom ?_
    refine (congrArg (fun g => Scheme.Hom.appTop g ≫
      (Scheme.ΓSpecIso (CommRingCat.of (Stacks.AlgebraicGeometry.Space.fibreChartFieldPoint D d w).carrier)).hom) hψeq).trans ?_
    exact Stacks.AlgebraicGeometry.Scheme.fromSpecResidueField_appTop_comp_ΓSpecIso_hom _ _
  let : Algebra (Stacks.AlgebraicGeometry.Space.chartRing D.site D.base D.base_mem Y hY.1 d.V)
      (Stacks.AlgebraicGeometry.Space.fibreChartFieldPoint D d w).carrier :=
    ψ.toAlgebra
  have hloc : IsLocalization.AtPrime (Stacks.AlgebraicGeometry.Space.fibreChartFieldPoint D d w).carrier
      (Stacks.AlgebraicGeometry.Space.chartPrimeAt D.site D.base D.base_mem hY.1 d.V w) := by
    have h := Stacks.AlgebraicGeometry.Space.isLocalization_residueField_chartPrimeAt D ⟨Y, hY.1⟩ hintY d.V hV w hwgen
    let : Algebra (Stacks.AlgebraicGeometry.Space.chartRing D.site D.base D.base_mem Y hY.1 d.V)
        ((Stacks.AlgebraicGeometry.Space.chartScheme d.V).residueField w) :=
      (((Stacks.AlgebraicGeometry.Space.chartScheme d.V).presheaf.germ ⊤ w trivial) ≫ (Stacks.AlgebraicGeometry.Space.chartScheme d.V).residue w).hom.toAlgebra
    let e : (Stacks.AlgebraicGeometry.Space.chartScheme d.V).residueField w ≃ₐ[Stacks.AlgebraicGeometry.Space.chartRing D.site D.base D.base_mem Y hY.1 d.V]
        (Stacks.AlgebraicGeometry.Space.fibreChartFieldPoint D d w).carrier :=
      AlgEquiv.ofCommutes (RingEquiv.refl _) fun a => (RingHom.congr_fun hψ' a).symm
    exact IsLocalization.isLocalization_of_algEquiv
      (Stacks.AlgebraicGeometry.Space.chartPrimeAt D.site D.base D.base_mem hY.1 d.V w).primeCompl e
  have hlen := Stacks.Length.length_localizedModule_eq_length_of_isPushout_ofHom
    (A := Stacks.AlgebraicGeometry.Space.chartRing D.site D.base D.base_mem Y hY.1 d.V)
    (B := Stacks.AlgebraicGeometry.Space.chartRing D.site D.base D.base_mem X hX.1 d.U)
    (K := (Stacks.AlgebraicGeometry.Space.fibreChartFieldPoint D d w).carrier)
    (T := Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme D.site D.base D.base_mem).obj (Stacks.AlgebraicGeometry.Space.chartGenericFibre D d w), ⊤))
    ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme D.site D.base D.base_mem).map d.g).appTop.hom ψ _ _ hpush₂
    (Stacks.AlgebraicGeometry.Space.chartPrimeAt D.site D.base D.base_mem hY.1 d.V w) hloc
  have hone :
      Module.length (Localization.AtPrime (Stacks.AlgebraicGeometry.Space.chartPrimeAt D.site D.base D.base_mem hY.1 d.V w))
        (LocalizedModule (Stacks.AlgebraicGeometry.Space.chartPrimeAt D.site D.base D.base_mem hY.1 d.V w).primeCompl
          (Stacks.AlgebraicGeometry.Space.chartRing D.site D.base D.base_mem Y hY.1 d.V)) = 1 := by
    rw [Stacks.Module.length_eq_of_isLocalization_of_isLocalizedModule
      (Stacks.AlgebraicGeometry.Space.chartPrimeAt D.site D.base D.base_mem hY.1 d.V w).primeCompl
      (Stacks.AlgebraicGeometry.Space.fibreChartFieldPoint D d w).carrier
      (Algebra.linearMap (Stacks.AlgebraicGeometry.Space.chartRing D.site D.base D.base_mem Y hY.1 d.V)
        (Stacks.AlgebraicGeometry.Space.fibreChartFieldPoint D d w).carrier), Module.length_eq_finrank, Module.finrank_self]
    rfl
  change _ = _ *
    Module.length (Localization.AtPrime (Stacks.AlgebraicGeometry.Space.chartPrimeAt D.site D.base D.base_mem hY.1 d.V w))
      (LocalizedModule (Stacks.AlgebraicGeometry.Space.chartPrimeAt D.site D.base D.base_mem hY.1 d.V w).primeCompl
        (Stacks.AlgebraicGeometry.Space.chartRing D.site D.base D.base_mem Y hY.1 d.V))
  rw [hone, mul_one]
  refine hlen.trans ?_
  refine (Stacks.Length.length_eq_finrank_of_ringHom _ hfin₁).trans ?_
  exact_mod_cast hrank₁.trans
    (Stacks.AlgebraicGeometry.Space.functionFieldDegreeAtGenericPoint_eq_finrank D sX hX sY hY hintX f).symm

end GenericRank

end Space

end AlgebraicGeometry

end
