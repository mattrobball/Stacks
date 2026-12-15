module

public import StacksFrontier.AlgebraicGeometry.Spaces.GrothendieckExistence.HomBijection.BaseIdealSheaf
public import StacksFrontier.AlgebraicGeometry.Spaces.ClosedSubspaceIdealBijection
public import StacksFrontier.AlgebraicGeometry.Spaces.ClosedSubspaceIdeals
public import StacksFrontier.AlgebraicGeometry.Spaces.ClosedSubspaceRange
public import StacksFrontier.AlgebraicGeometry.Spaces.ClosedSubspaceIdealQuasicoherent
public import StacksFrontier.AlgebraicGeometry.Spaces.GrothendieckExistence.HomBijection.CompletionFullyFaithfulProperSupport
public import StacksFrontier.AlgebraicGeometry.Spaces.IdealPowerModuleCoherent
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ImageSubsheafUniversal
public import StacksFrontier.AlgebraicGeometry.Spaces.UniversalFirstOrderThickening
public import StacksFrontier.AlgebraicGeometry.Spaces.Properness.ProperMorphismSupport
public import StacksFrontier.AlgebraicGeometry.Spaces.FactorThroughClosedSubspace
public import StacksFrontier.AlgebraicGeometry.Spaces.FormalAlgebraization
public import StacksFrontier.AlgebraicGeometry.Spaces.SpecQuotientOverAffineBase
public import StacksFrontier.AlgebraicGeometry.Spaces.SubspacePreimage
public import StacksFrontier.AlgebraicGeometry.Spaces.CompletionFullyFaithfulProperSupport

/-!
# The adic fibres of an algebraic space as closed subspaces

Let `A` be a ring, `I ⊆ A` an ideal and `P` an algebraic space over `Spec A`. The `n`-th adic
fibre `P_n = P ×_{Spec A} Spec (A / I^{n+1})` is the inverse image in `P` of the closed subscheme
`Spec (A / I^{n+1})` of the base, so it is a closed subspace of `P`. Its defining ideal sheaf is
`I^{n+1} 𝒪_P`: on an affine étale chart `U = Spec R` of `P` the inverse image is
`Spec (R / I^{n+1} R)`.

## Main definitions

* `AlgebraicGeometry.Space.adicThickeningSubspace`: the closed subspace `Spec (A / I^{n+1})` of
  the base.
* `AlgebraicGeometry.Space.adicFibreSubspace`: its inverse image in an algebraic space over the
  base.

## Main results

* `AlgebraicGeometry.Space.range_adicFibre_fst`: the adic fibre is the inverse image, as a
  subfunctor.
* `AlgebraicGeometry.Space.definingIdealSheaf_adicFibreSubspace`: the defining ideal sheaf of the
  adic fibre is `I^{n+1} 𝒪_P`.
-/

attribute [local instance] Stacks.AlgebraicGeometry.Space.hasCokernel_modules
attribute [local instance] Stacks.AlgebraicGeometry.Space.isCoherent_structureSheaf
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (A : Type u) [CommRing A] (I : Ideal A) (B : Stacks.AlgebraicGeometry.BigFppfSite.{u})
  (hS : B.Contains (Spec (.of A))) (hSn : ∀ n, B.Contains (Stacks.AlgebraicGeometry.adicThickening A I n))

local notation "𝒯" => Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of A)) hS

/-- The `n`-th adic thickening of the base is a closed immersion of schemes. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isClosedImmersion_toScheme_map_adicThickeningMap (n : ℕ) :
    _root_.AlgebraicGeometry.IsClosedImmersion ((𝒯).map (Stacks.AlgebraicGeometry.Space.adicThickeningMap A I B hS hSn n)) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

/-- **The closed subspace `Spec (A / I^{n+1})` of the base.** -/
def _root_.Stacks.AlgebraicGeometry.Space.adicThickeningSubspace (n : ℕ) :
    Stacks.AlgebraicGeometry.Space.ClosedSubspaces B (Spec (.of A)) hS (yoneda.obj (Stacks.AlgebraicGeometry.Space.baseObject A B hS)) :=
  ⟨Subfunctor.range (yoneda.map (Stacks.AlgebraicGeometry.Space.adicThickeningMap A I B hS hSn n)),
    Stacks.AlgebraicGeometry.Space.isClosedSubspace_range_yoneda_map B _ hS _
      (Stacks.AlgebraicGeometry.Space.isClosedImmersion_toScheme_map_adicThickeningMap A I B hS hSn n)⟩

/-- **The `n`-th adic fibre of an algebraic space over the base, as a closed subspace**: the
inverse image of `Spec (A / I^{n+1})`. -/
def _root_.Stacks.AlgebraicGeometry.Space.adicFibreSubspace (P : Stacks.AlgebraicGeometry.AlgebraicSpaces B (Spec (.of A)) hS)
    (f : P.obj ⟶ yoneda.obj (Stacks.AlgebraicGeometry.Space.baseObject A B hS)) (n : ℕ) :
    Stacks.AlgebraicGeometry.Space.ClosedSubspaces B (Spec (.of A)) hS P.obj :=
  ⟨(Stacks.AlgebraicGeometry.Space.adicThickeningSubspace A I B hS hSn n).val.preimage f,
    Stacks.AlgebraicGeometry.Space.isClosedSubspace_preimage B _ hS f _ (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B _ hS _) P.property
      (Stacks.AlgebraicGeometry.Space.adicThickeningSubspace A I B hS hSn n).property⟩

/-- The adic fibre, as a subfunctor, is the range of the projection from the fibre product. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.range_adicFibre_fst {P : (Stacks.AlgebraicGeometry.BigFppfOver B (Spec (.of A)) hS)ᵒᵖ ⥤ Type u}
    (f : P ⟶ yoneda.obj (Stacks.AlgebraicGeometry.Space.baseObject A B hS)) (n : ℕ) :
    Subfunctor.range (pullback.fst f (yoneda.map (Stacks.AlgebraicGeometry.Space.adicThickeningMap A I B hS hSn n))) =
      (Subfunctor.range (yoneda.map (Stacks.AlgebraicGeometry.Space.adicThickeningMap A I B hS hSn n))).preimage f :=
  Stacks.CategoryTheory.Subfunctor.range_eq_preimage_of_isPullback (IsPullback.of_hasPullback _ _)

/-- An element of `A` dies in `Spec (A / I^{n+1})`'s global functions iff it lies in `I^{n+1}`. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.appTop_adicThickeningMap_eq_zero_iff (n : ℕ) (a : A) :
    ((𝒯).map (Stacks.AlgebraicGeometry.Space.adicThickeningMap A I B hS hSn n)).appTop.hom
      ((Scheme.ΓSpecIso (.of A)).inv.hom a) = 0 ↔ a ∈ I ^ (n + 1) := by
  have h1 := congrArg (fun φ => φ.hom a) (Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ (n + 1))) : CommRingCat.of A ⟶ _))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h1
  refine ⟨fun h2 => Ideal.Quotient.eq_zero_iff_mem.1 ?_, fun h2 => h1.symm.trans ?_⟩
  · have h3 : (Scheme.ΓSpecIso (CommRingCat.of (A ⧸ I ^ (n + 1)))).inv.hom
        (Ideal.Quotient.mk (I ^ (n + 1)) a) = 0 := h1.trans h2
    have := congrArg (Scheme.ΓSpecIso _).hom.hom h3
    rwa [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply, map_zero] at this
  · rw [Ideal.Quotient.eq_zero_iff_mem.2 h2, map_zero]
    rfl

/-- **A morphism to the base factors through `Spec (A / I^{n+1})` once `I^{n+1}` dies on its
global functions.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.exists_comp_eq_adicThickeningMap (n : ℕ) {T : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (.of A)) hS}
    (k : T ⟶ Stacks.AlgebraicGeometry.Space.baseObject A B hS)
    (h : ∀ a ∈ I ^ (n + 1), ((Scheme.ΓSpecIso (.of A)).inv ≫ ((𝒯).map k).appTop).hom a = 0) :
    ∃ t : T ⟶ Stacks.AlgebraicGeometry.Space.adicThickeningObject A I B hS hSn n, t ≫ Stacks.AlgebraicGeometry.Space.adicThickeningMap A I B hS hSn n = k := by
  have := Stacks.AlgebraicGeometry.Space.isClosedImmersion_toScheme_map_adicThickeningMap A I B hS hSn n
  have : IsAffine ((𝒯).obj (Stacks.AlgebraicGeometry.Space.baseObject A B hS)) :=
    inferInstanceAs (IsAffine (Spec (.of A)))
  refine Stacks.AlgebraicGeometry.Space.exists_comp_eq_of_ker_le B _ hS _ k inferInstance ?_
  rw [Stacks.AlgebraicGeometry.Scheme.ker_le_ker_iff_of_isAffine]
  intro x hx
  rw [RingHom.mem_ker] at hx ⊢
  obtain ⟨a, rfl⟩ : ∃ a, (Scheme.ΓSpecIso (.of A)).inv.hom a = x :=
    ⟨(Scheme.ΓSpecIso (.of A)).hom.hom x, by
      rw [← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply]⟩
  exact h a ((Stacks.AlgebraicGeometry.Space.appTop_adicThickeningMap_eq_zero_iff A I B hS hSn n a).1 hx)

/-- Two morphisms into the base object agree. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.eq_of_hom_baseObject {T : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (.of A)) hS}
    (a b : T ⟶ Stacks.AlgebraicGeometry.Space.baseObject A B hS) : a = b :=
  Over.mkIdTerminal.hom_ext a b

/-- The underlying morphism of schemes of a morphism to the base object is the structure
morphism of its source. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.toScheme_map_hom_baseObject {T : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (.of A)) hS}
    (k : T ⟶ Stacks.AlgebraicGeometry.Space.baseObject A B hS) : (𝒯).map k = B.inclusion.map T.hom := by
  have h := congrArg B.inclusion.map (Over.w k)
  simp only [Stacks.AlgebraicGeometry.Space.baseObject, Over.mk_hom] at h
  exact h

/-- A morphism of presheaves from a representable presheaf lands in the adic fibre subspace as
soon as its source maps to `Spec (A / I^{n+1})`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.range_le_adicFibreSubspace (P : Stacks.AlgebraicGeometry.AlgebraicSpaces B (Spec (.of A)) hS)
    (f : P.obj ⟶ yoneda.obj (Stacks.AlgebraicGeometry.Space.baseObject A B hS)) (n : ℕ) {T : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (.of A)) hS}
    (g : yoneda.obj T ⟶ P.obj) (t : T ⟶ Stacks.AlgebraicGeometry.Space.adicThickeningObject A I B hS hSn n) :
    Subfunctor.range g ≤ (Stacks.AlgebraicGeometry.Space.adicFibreSubspace A I B hS hSn P f n).val := by
  rintro W _ ⟨h, rfl⟩
  change (f.app W (g.app W h)) ∈ Set.range ((yoneda.map (Stacks.AlgebraicGeometry.Space.adicThickeningMap A I B hS hSn n)).app W)
  exact ⟨h ≫ t, Stacks.AlgebraicGeometry.Space.eq_of_hom_baseObject A B hS _ _⟩

/-- The ring map from `A` to the global functions of an object of the site over `Spec A`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.baseFunctionsHom (T : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (.of A)) hS) : A →+* Γ((𝒯).obj T, ⊤) :=
  ((Scheme.ΓSpecIso (.of A)).inv ≫ (B.inclusion.map T.hom).appTop).hom

/-- On an affine étale chart `U = Spec R` of `P`, the closed immersion `P_n ×_P U ⟶ U` kills no
more than `I^{n+1} R`: the closed subscheme of `U` cut out by `I^{n+1} R` maps to `P_n`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.ker_appTop_adicFibreSubspace_snd_le (P : Stacks.AlgebraicGeometry.AlgebraicSpaces B (Spec (.of A)) hS)
    (f : P.obj ⟶ yoneda.obj (Stacks.AlgebraicGeometry.Space.baseObject A B hS)) (n : ℕ) (U : Stacks.AlgebraicGeometry.Space.SmallEtale B (Spec (.of A)) hS P.obj)
    [IsAffine ((𝒯).obj U.obj.left)] :
    RingHom.ker ((𝒯).map
        ((Stacks.AlgebraicGeometry.Space.adicFibreSubspace A I B hS hSn P f n).property.2.rep.snd U.obj.hom)).appTop.hom ≤
      Ideal.map (Stacks.AlgebraicGeometry.Space.baseFunctionsHom A B hS U.obj.left) (I ^ (n + 1)) := by
  set Z := Stacks.AlgebraicGeometry.Space.adicFibreSubspace A I B hS hSn P f n
  have sq := Z.property.2.rep.isPullback U.obj.hom
  set J' : Ideal Γ((𝒯).obj U.obj.left, ⊤) :=
    Ideal.map (Stacks.AlgebraicGeometry.Space.baseFunctionsHom A B hS U.obj.left) (I ^ (n + 1))
  set q := Stacks.AlgebraicGeometry.Space.specQuotientSiteHom B _ hS U.obj.left J'
  obtain ⟨t, -⟩ := Stacks.AlgebraicGeometry.Space.exists_comp_eq_adicThickeningMap A I B hS hSn n
    (Over.mkIdTerminal.from (Stacks.AlgebraicGeometry.Space.specQuotientOverSite B _ hS U.obj.left J')) (by
      intro a ha
      rw [Stacks.AlgebraicGeometry.Space.toScheme_map_hom_baseObject]
      have hw : B.inclusion.map (Stacks.AlgebraicGeometry.Space.specQuotientOverSite B _ hS U.obj.left J').hom =
          (𝒯).map q ≫ B.inclusion.map U.obj.left.hom := by
        have := congrArg B.inclusion.map (Over.w q)
        rw [Functor.map_comp] at this
        exact this.symm
      rw [hw, Scheme.Hom.comp_appTop, ← Category.assoc, CommRingCat.hom_comp,
        RingHom.comp_apply]
      exact (Stacks.AlgebraicGeometry.Space.ker_appTop_specQuotientSiteHom B _ hS U.obj.left J').ge
        (Ideal.mem_map_of_mem _ ha))
  have hle := Stacks.AlgebraicGeometry.Space.range_le_adicFibreSubspace A I B hS hSn P f n (yoneda.map q ≫ U.obj.hom) t
  let k : Stacks.AlgebraicGeometry.Space.specQuotientOverSite B _ hS U.obj.left J' ⟶ Z.property.2.rep.pullback U.obj.hom :=
    yoneda.preimage (sq.lift (Subfunctor.lift _ hle) (yoneda.map q) (Subfunctor.lift_ι _ _))
  have hk : k ≫ Z.property.2.rep.snd U.obj.hom = q := yoneda.map_injective (by
    rw [Functor.map_comp, Functor.map_preimage, IsPullback.lift_snd])
  refine (Stacks.AlgebraicGeometry.ker_appTop_le_comp ((𝒯).map k) _).trans_eq ?_
  rw [← Functor.map_comp, hk, Stacks.AlgebraicGeometry.Space.ker_appTop_specQuotientSiteHom]


/-- On any étale chart `U` of `P`, the elements of `I^{n+1}` die on `P_n ×_P U`, which maps to
`Spec (A / I^{n+1})`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.le_ker_appTop_adicFibreSubspace_snd (P : Stacks.AlgebraicGeometry.AlgebraicSpaces B (Spec (.of A)) hS)
    (f : P.obj ⟶
        yoneda.obj (Stacks.AlgebraicGeometry.Space.baseObject A B hS)) (n : ℕ) (U : Stacks.AlgebraicGeometry.Space.SmallEtale B (Spec (.of A)) hS P.obj) :
    Ideal.map (Stacks.AlgebraicGeometry.Space.baseFunctionsHom A B hS U.obj.left) (I ^ (n + 1)) ≤
      RingHom.ker
        ((𝒯).map
            ((Stacks.AlgebraicGeometry.Space.adicFibreSubspace A I B hS hSn P f n).property.2.rep.snd U.obj.hom)).appTop.hom := by
  set Z := Stacks.AlgebraicGeometry.Space.adicFibreSubspace A I B hS hSn P f n
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  change ((𝒯).map (Z.property.2.rep.snd U.obj.hom)).appTop.hom (Stacks.AlgebraicGeometry.Space.baseFunctionsHom A B hS
      U.obj.left a) = 0
  have hmem : (Z.property.2.rep.fst U.obj.hom ≫ Z.val.ι ≫
      f).app (op (Z.property.2.rep.pullback U.obj.hom))
      (𝟙 _) ∈ Set.range ((yoneda.map (Stacks.AlgebraicGeometry.Space.adicThickeningMap A I B hS hSn n)).app
        (op (Z.property.2.rep.pullback U.obj.hom))) :=
    ((Z.property.2.rep.fst U.obj.hom).app (op (Z.property.2.rep.pullback U.obj.hom))
      (𝟙 (Z.property.2.rep.pullback U.obj.hom))).property
  obtain ⟨t, -⟩ := hmem
  have hσ : B.inclusion.map (Z.property.2.rep.pullback U.obj.hom).hom =
      (𝒯).map t ≫ (𝒯).map (Stacks.AlgebraicGeometry.Space.adicThickeningMap A I B hS hSn n) := by
    rw [← Functor.map_comp, Stacks.AlgebraicGeometry.Space.toScheme_map_hom_baseObject]
  have hw : (𝒯).map (Z.property.2.rep.snd U.obj.hom) ≫ B.inclusion.map U.obj.left.hom =
      B.inclusion.map (Z.property.2.rep.pullback U.obj.hom).hom :=
    (B.inclusion.map_comp _ _).symm.trans (congrArg B.inclusion.map (Over.w _))
  have e1 : (B.inclusion.map U.obj.left.hom).appTop ≫ ((𝒯).map
      (Z.property.2.rep.snd U.obj.hom)).appTop =
      ((𝒯).map (Stacks.AlgebraicGeometry.Space.adicThickeningMap A I B hS hSn n)).appTop ≫ ((𝒯).map t).appTop := by
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, hw, hσ]
  have e2 := (Stacks.AlgebraicGeometry.Space.appTop_adicThickeningMap_eq_zero_iff A I B hS hSn n a).2 ha
  have e3 := congrArg (fun φ => φ.hom ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a)) e1
  simpa only [CommRingCat.hom_comp, RingHom.comp_apply, e2, map_zero] using e3

/-- **The defining ideal sheaf of the adic fibre `P_n` is `I^{n+1} 𝒪_P`.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.definingIdealSheaf_adicFibreSubspace (P : Stacks.AlgebraicGeometry.AlgebraicSpaces B (Spec (.of A)) hS)
    (f : P.obj ⟶ yoneda.obj (Stacks.AlgebraicGeometry.Space.baseObject A B hS)) (n : ℕ) :
    Stacks.AlgebraicGeometry.Space.definingIdealSheaf B _ hS P (Stacks.AlgebraicGeometry.Space.adicFibreSubspace A I B hS hSn P f n) =
      Stacks.AlgebraicGeometry.Space.C1573.baseIdealSubmodule P.obj P.property (I ^ (n + 1)) := by
  refine Stacks.AlgebraicGeometry.Space.structureSubmodule_ext_of_forall_isAffine B _ hS P _ _ fun U hU => ?_
  have : IsAffine ((𝒯).obj U.obj.left) := hU
  have h₁ := Stacks.AlgebraicGeometry.Space.C1573.chartIdeal_baseIdealSubmodule_of_isAffine (hX := P.property) (I ^ (n + 1)) U hU
  rw [Stacks.AlgebraicGeometry.Space.definingIdealSheaf_obj, Stacks.AlgebraicGeometry.Space.definingIdealAt_eq_ker]
  refine le_antisymm (fun x hx => ?_) (fun x hx => ?_)
  · have := Stacks.AlgebraicGeometry.Space.ker_appTop_adicFibreSubspace_snd_le A I B hS hSn P f n U hx
    change x ∈ Stacks.AlgebraicGeometry.Space.chartIdeal B _ hS P (Stacks.AlgebraicGeometry.Space.C1573.baseIdealSubmodule P.obj P.property (I ^ (n + 1))) U
    rw [h₁]
    exact this
  · change x ∈ Stacks.AlgebraicGeometry.Space.chartIdeal B _ hS P (Stacks.AlgebraicGeometry.Space.C1573.baseIdealSubmodule P.obj P.property (I ^ (n + 1))) U at hx
    rw [h₁] at hx
    exact Stacks.AlgebraicGeometry.Space.le_ker_appTop_adicFibreSubspace_snd A I B hS hSn P f n U hx

section Krull

attribute [local instance] Stacks.AlgebraicGeometry.Space.pointTopology

/-- **A closed subspace of a proper algebraic space containing every adic fibre is everything.**
Let `A` be a Noetherian ring complete with respect to `I` and `X` proper over `Spec A`. If a
closed subspace `C ⊆ X` contains every `X_n`, its ideal sheaf `𝒦` lies in every `I^{n+1} 𝒪_X`, so
the completion of the inclusion `𝒦 ⟶ 𝒪_X` vanishes; completion is faithful on coherent modules
whose supports meet properly over `Spec A` (Stacks 08B9), so `𝒦 = 0` and `C = X`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.eq_top_of_forall_adicFibreSubspace_le [IsNoetherianRing A] [IsAdicComplete I A]
    (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B (Spec (.of A)) hS) (f : X ⟶ Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.Space.baseObject A B hS))
    (hf : Stacks.AlgebraicGeometry.Space.IsProper B _ hS f.hom) (C : Stacks.AlgebraicGeometry.Space.ClosedSubspaces B _ hS X.obj)
    (hC : ∀ n, (Stacks.AlgebraicGeometry.Space.adicFibreSubspace A I B hS hSn X f.hom n).val ≤ C.val) : C.val = ⊤ := by
  have hlft : Stacks.AlgebraicGeometry.Space.IsLocallyOfFiniteType B _ hS f.hom := hf.2.1.1
  let := Stacks.AlgebraicGeometry.Space.C1573.fact_isLocallyNoetherian_of_baseObject X f hlft
  let 𝒦 : (SheafOfModules.unit (Stacks.SheafOfModules.Tensor.ringSheaf
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B _ hS X.obj X.property).O)).Submodule := Stacks.AlgebraicGeometry.Space.definingIdealSheaf B _ hS X C
  have hK : ∀ n, 𝒦 ≤ Stacks.AlgebraicGeometry.Space.C1573.baseIdealSubmodule X.obj X.property (I ^ (n + 1)) := fun n => by
    have h := Stacks.AlgebraicGeometry.Space.definingIdealSheaf_antitone B _ hS X _ _ (hC n)
    rwa [Stacks.AlgebraicGeometry.Space.definingIdealSheaf_adicFibreSubspace A I B hS hSn X f.hom n] at h
  have hKc : Stacks.AlgebraicGeometry.Space.IsCoherent B _ hS X.obj X.property 𝒦.toSheafOfModules :=
    Stacks.AlgebraicGeometry.Space.isCoherent_idealSheaf B _ hS X.obj X.property 𝒦 (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_definingIdealSheaf B
        _ hS X C)
  let F : Stacks.AlgebraicGeometry.Space.CoherentModules B _ hS X.obj X.property := ⟨𝒦.toSheafOfModules, hKc⟩
  let G : Stacks.AlgebraicGeometry.Space.CoherentModules B _ hS X.obj X.property :=
    ⟨SheafOfModules.unit _, Stacks.AlgebraicGeometry.Space.isCoherent_structureSheaf B _ hS X.obj X.property⟩
  let ι : F ⟶ G := ObjectProperty.homMk 𝒦.ι
  let z : F ⟶ G := ObjectProperty.homMk 0
  -- the inclusion dies modulo every `I^{n+1}`
  have hπ : ∀ n, 𝒦.ι ≫ cokernel.π (Stacks.AlgebraicGeometry.Space.idealPowerMultiple B _ hS X.obj X.property
      (Stacks.AlgebraicGeometry.Space.C1573.baseIdealSubmodule X.obj X.property I) (n + 1)
          (SheafOfModules.unit _)).ι = 0 := fun n => by
    have h1 : 𝒦.ι ≫ Stacks.AlgebraicGeometry.Space.idealQuotientπ (Stacks.AlgebraicGeometry.Space.baseRingHom A B hS X.obj X.property) (SheafOfModules.unit _)
        (I ^ (n + 1)) = 0 := by
      have hle : Stacks.AlgebraicGeometry.Space.C1573.baseIdealSubmodule X.obj X.property (I ^
          (n + 1)) ≤ Stacks.SheafOfModules.Submodule.ker
          (Stacks.AlgebraicGeometry.Space.idealQuotientπ (Stacks.AlgebraicGeometry.Space.baseRingHom A B hS X.obj X.property) (SheafOfModules.unit _)
              (I ^ (n + 1))) :=
        Stacks.SheafOfModules.ImageSubsheaf.imageSubmodule_le _ fun U m =>
          (Stacks.SheafOfModules.Submodule.mem_ker _ U _).2 (by
            change ((Stacks.AlgebraicGeometry.Space.idealMultipleι (Stacks.AlgebraicGeometry.Space.baseRingHom A B hS X.obj X.property) (SheafOfModules.unit _)
              (I ^ (n + 1)) ≫ Stacks.AlgebraicGeometry.Space.idealQuotientπ (Stacks.AlgebraicGeometry.Space.baseRingHom A B hS X.obj X.property)
                (SheafOfModules.unit _) (I ^ (n + 1))).val.app U) m = 0
            rw [cokernel.condition]
            rfl)
      ext U x
      exact hle U (hK n U x.property)
    have h2 := Stacks.AlgebraicGeometry.Space.C1573.smallEtaleAdicQuotientProjection_baseIdealQuotientIso_hom
      (SheafOfModules.unit _) I (n + 1) (X := X.obj) (hX := X.property)
    rw [← h2, ← Category.assoc] at h1
    exact (Iso.cancel_iso_hom_right _ _ _).1 (h1.trans (zero_comp).symm)
  have hcomp : (Stacks.AlgebraicGeometry.Space.completionFunctor B _ hS X.obj X.property
      (Stacks.AlgebraicGeometry.Space.C1573.baseIdealSubmodule X.obj X.property I)
      (Stacks.AlgebraicGeometry.Space.C1573.isQuasicoherentOnSite_baseIdealSubmodule (X := X.obj) (hX := X.property) I)).map ι =
      (Stacks.AlgebraicGeometry.Space.completionFunctor B _ hS X.obj X.property (Stacks.AlgebraicGeometry.Space.C1573.baseIdealSubmodule X.obj X.property I)
        (Stacks.AlgebraicGeometry.Space.C1573.isQuasicoherentOnSite_baseIdealSubmodule (X := X.obj) (hX := X.property)
            I)).map z := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun n => ?_))
    refine (cancel_epi (cokernel.π (Stacks.AlgebraicGeometry.Space.idealPowerMultiple B _ hS X.obj X.property
      (Stacks.AlgebraicGeometry.Space.C1573.baseIdealSubmodule X.obj X.property I) (n.unop + 1) 𝒦.toSheafOfModules).ι)).1 ?_
    change _ ≫ Stacks.AlgebraicGeometry.Space.idealPowerQuotientMapOfHom B _ hS X.obj X.property _ (n.unop + 1) 𝒦.ι =
      _ ≫ Stacks.AlgebraicGeometry.Space.idealPowerQuotientMapOfHom B _ hS X.obj X.property _ (n.unop + 1) 0
    rw [Stacks.AlgebraicGeometry.Space.π_comp_idealPowerQuotientMapOfHom, Stacks.AlgebraicGeometry.Space.π_comp_idealPowerQuotientMapOfHom, hπ, zero_comp]
  -- the supports
  have := Stacks.AlgebraicGeometry.Space.isFiniteTypeOnSite_of_isCoherentOnSite B _ hS X F.obj
  have := Stacks.AlgebraicGeometry.Space.isFiniteTypeOnSite_of_isCoherentOnSite B _ hS X G.obj
  have hFcl := Stacks.AlgebraicGeometry.Space.isClosed_supportOfSheaf_of_isFiniteTypeOnSite B _ hS X.obj X.property F.obj
  have hGcl := Stacks.AlgebraicGeometry.Space.isClosed_supportOfSheaf_of_isFiniteTypeOnSite B _ hS X.obj X.property G.obj
  have hcl := hFcl.inter hGcl
  have hιz : ι = z := (Stacks.AlgebraicGeometry.Space.bijective_completionFunctor_map_of_isProperOver X I f hlft F G hcl
    (Stacks.AlgebraicGeometry.Space.isProperOver_of_isProper B _ hS X.property _ f.hom hlft hf _ hcl)).1 hcomp
  have h : 𝒦.ι = 0 := congrArg (fun k => k.hom) hιz
  have hle := Stacks.AlgebraicGeometry.Space.le_of_definingIdealSheaf_le B _ hS X ⟨⊤, Stacks.AlgebraicGeometry.Space.isClosedSubspace_top B _ hS X⟩ C
    (fun U x hx => by
      have hx0 : x = 0 := congrArg (fun k => k.val.app U ⟨x, hx⟩) h
      rw [hx0]
      exact Submodule.zero_mem _)
  exact top_le_iff.1 hle

end Krull

end AlgebraicGeometry.Space

end
