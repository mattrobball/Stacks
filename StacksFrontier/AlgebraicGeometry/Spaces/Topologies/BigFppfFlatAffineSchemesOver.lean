module

public import StacksFrontier.AlgebraicGeometry.Spaces.Topologies.BigFppfAffineSchemesOverCech
public import StacksFrontier.CategoryTheory.Sites.FlatObjectsSubsite
public import StacksFrontier.CategoryTheory.Sites.Cohomology.ModulesOnACategory.TerminalBaseChangeComparison
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PushforwardRightExact
public import Mathlib.Algebra.Category.ModuleCat.Descent

/-!
# The flat affine schemes over an affine object of the big fppf site of an algebraic space

Let `T` be a big fppf site of algebraic spaces over a scheme `S`, `X` one of its objects and `U`
an object of `(Spaces/X)_fppf` identified with the algebraic space of an affine scheme `V₀`. The
affine schemes over `U` whose ring is flat over the ring of `U` form a subsite, with the coverings
by finite families of flat morphisms which are fppf coverings. Base change of modules over the
ring of `U` is exact on it, so the homology of a short complex of sheaves of modules whose
base-change comparisons are invertible on it again has invertible base-change comparison.

## Main definitions

* `AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringFunctor`: the ring of an affine
  scheme over `U`, as a presheaf of commutative rings.
* `AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.FlatOver`: the affine schemes over `U`
  flat over `V₀`.
* `AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatTopology`: their topology.

## Main results

* `AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flat_ringFunctor_of_isPullback`: flat
  ring maps are stable under base change along fibre products of affine schemes over `U`.
* `AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flat_ringFunctor_map_of_flat`: the ring
  map of a flat morphism of affine schemes is flat.
* `AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.isIso_flatComparison_app_homology`: the
  base-change comparison on the flat affine schemes is invertible at the homology of a short
  complex as soon as it is invertible at its three terms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits

namespace CategoryTheory

variable {𝒜 ℬ ℳ : Type*} [Category* 𝒜] [Category* ℬ] [Category* ℳ] [Abelian 𝒜] [Abelian ℬ]
  [Abelian ℳ]

/-- **A natural transformation `E ⋙ L ⟶ 𝟭` which is invertible on the essential image of an exact
functor `L` is invertible on the image under an exact functor `Φ` of the homology of a short
complex, as soon as it is invertible on the images of its three terms.** -/
theorem _root_.Stacks.CategoryTheory.isIso_app_map_homology (Φ : 𝒜 ⥤ ℬ) [Φ.PreservesZeroMorphisms] [Φ.PreservesHomology]
    (L : ℳ ⥤ ℬ) [L.PreservesZeroMorphisms] [L.PreservesHomology] (E : ℬ ⥤ ℳ)
    [E.PreservesZeroMorphisms] (κ : E ⋙ L ⟶ 𝟭 ℬ)
    (hκ : ∀ M, IsIso (κ.app (L.obj M))) (S : ShortComplex 𝒜)
    (h₁ : IsIso (κ.app (Φ.obj S.X₁))) (h₂ : IsIso (κ.app (Φ.obj S.X₂)))
    (h₃ : IsIso (κ.app (Φ.obj S.X₃))) :
    IsIso (κ.app (Φ.obj S.homology)) := by
  let S' := S.map Φ
  let φ : S'.map (E ⋙ L) ⟶ S' :=
    { τ₁ := κ.app _, τ₂ := κ.app _, τ₃ := κ.app _
      comm₁₂ := (κ.naturality S'.f).symm, comm₂₃ := (κ.naturality S'.g).symm }
  have : IsIso φ.τ₁ := h₁
  have : IsIso φ.τ₂ := h₂
  have : IsIso φ.τ₃ := h₃
  have : IsIso φ := ShortComplex.isIso_of_isIso φ
  let e : Φ.obj S.homology ≅ L.obj (S'.map E).homology :=
    (S.mapHomologyIso Φ).symm ≪≫ (asIso (ShortComplex.homologyMap φ)).symm ≪≫
      (S'.map E).mapHomologyIso L
  exact (NatTrans.isIso_app_iff_of_iso κ e).2 (hκ _)

end CategoryTheory

namespace Stacks.PresheafOfModules

variable {C : Type*} [Category* C] {D : Type*} [Category* D] {J : GrothendieckTopology C}
  {K : GrothendieckTopology D} (G : C ⥤ D) [G.IsContinuous J K] (R : Sheaf K RingCat.{u})
  [Stacks.TerminalBaseChange.CommSections R.obj]
  [Stacks.TerminalBaseChange.CommSections
    ((G.sheafPushforwardContinuous RingCat.{u} J K).obj R).obj]

/-- **The base-change comparison of the restriction of a sheaf of modules along a continuous
functor is the base-change comparison of the sheaf itself** along the image morphism. -/
theorem isIso_restrictionBaseChange_pushforward_iff (M : SheafOfModules.{u} R) {X Y : Cᵒᵖ}
    (f : X ⟶ Y) :
    IsIso (restrictionBaseChange.{_, _, u, u} (R := Stacks.TerminalBaseChange.commPresheaf
        ((G.sheafPushforwardContinuous RingCat.{u} J K).obj R).obj)
      ((SheafOfModules.pushforward.{u}
        (𝟙 ((G.sheafPushforwardContinuous RingCat.{u} J K).obj R))).obj M).val f) ↔
    IsIso (restrictionBaseChange.{_, _, u, u} (R := Stacks.TerminalBaseChange.commPresheaf R.obj)
      M.val (G.op.map f)) := Iff.rfl

end Stacks.PresheafOfModules

namespace AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver

variable {S : Scheme.{u}} {T : Stacks.AlgebraicGeometry.BigFppfSpaceSite S} {X : T.Spaces} {U : Stacks.AlgebraicGeometry.BigFppfSpaceOver T X}

variable (T U) in
/-- The ring of an affine scheme over `U`, as a presheaf of commutative rings. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringFunctor : (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver T U)ᵒᵖ ⥤ CommRingCat.{u + 1} :=
  Stacks.TerminalBaseChange.commPresheaf (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringPresheaf (T := T) (V := U))

variable (V₀ : T.Schemes)
  (hV₀ : IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme T.schemeSite S T.scheme_mem).obj V₀))
  (e : (Stacks.AlgebraicGeometry.schemeSpaceFunctor T.schemeSite S T.scheme_mem).obj V₀ ≅ U.left)

include e in
/-- **Flat ring maps are stable under base change along fibre products of affine schemes over
`U`.** -/
theorem _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flat_ringFunctor_of_isPullback {P Y₁ Y₂ Y₀ : Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver T U} {fst : P ⟶ Y₁}
    {snd : P ⟶ Y₂} {f : Y₁ ⟶ Y₀} {g : Y₂ ⟶ Y₀} (h : IsPullback fst snd f g)
    (hg : ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringFunctor T U).map g.op).hom.Flat) : ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringFunctor T U).map fst.op).hom.Flat := by
  have hpo := Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.isPushout_ringPresheaf (f := f) (g := g) (p₁ := fst) (p₂ := snd)
    (h.map (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.toSchemeFunctor V₀ e))
  have h₁ := RingHom.Flat.isStableUnderBaseChange.pushout_inl RingHom.Flat.respectsIso
    ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringFunctor T U).map f.op) ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringFunctor T U).map g.op) hg
  have h₂ : pushout.inl ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringFunctor T U).map f.op) ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringFunctor T U).map g.op) ≫
      hpo.isoPushout.inv = (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringFunctor T U).map fst.op := hpo.inl_isoPushout_inv
  rw [← h₂]
  exact (RingHom.Flat.respectsIso.cancel_right_isIso (g := hpo.isoPushout.inv) _).2 h₁

/-- **The ring map of a flat morphism of affine schemes over `U` is flat.** -/
theorem _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flat_ringFunctor_map_of_flat {A A' : Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver T U} (f : A ⟶ A')
    (hf : Flat ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme T.schemeSite S T.scheme_mem).map f.hom.left)) :
    ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringFunctor T U).map f.op).hom.Flat := by
  have : IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme T.schemeSite S T.scheme_mem).obj A.obj.left) :=
    A.property
  have : IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme T.schemeSite S T.scheme_mem).obj A'.obj.left) :=
    A'.property
  have h : (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringFunctor T U).map f.op ≫ (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringIso A).hom = (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringIso A').hom ≫ CommRingCat.ofHom
      ((Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme T.schemeSite S T.scheme_mem).map
        f.hom.left).op).hom.ulift) := Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringIso_hom_naturality f
  have h₁ : ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringFunctor T U).map f.op ≫ (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringIso A).hom).hom.Flat := by
    rw [h]
    exact (RingHom.Flat.respectsIso.cancel_left_isIso _ _).2
      (RingHom.Flat.ulift_iff.2 (Scheme.Hom.flat_appTop
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme T.schemeSite S T.scheme_mem).map f.hom.left)))
  exact (RingHom.Flat.respectsIso.cancel_right_isIso _ (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringIso A).hom).1 h₁

/-! ### The subsite of flat affine schemes -/

/-- The affine schemes over `U` whose ring is flat over the ring of `V₀`. -/
abbrev _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.FlatOver :=
  Stacks.FlatObjectsSubsite.FlatObjects (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringFunctor T U) (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.isTerminalOfIso V₀ hV₀ e)

/-- The inclusion of the flat affine schemes over `U` into the affine schemes over `U`. -/
abbrev _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatι : Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.FlatOver V₀ hV₀ e ⥤ Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver T U :=
  (Stacks.FlatObjectsSubsite.IsFlatOver (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringFunctor T U) (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.isTerminalOfIso V₀ hV₀ e)).ι

/-- The topology on the flat affine schemes over `U`: finite families of flat morphisms which
are fppf coverings. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatTopology : GrothendieckTopology (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.FlatOver V₀ hV₀ e) :=
  letI := Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.hasFiniteLimits V₀ e hV₀
  Stacks.FlatObjectsSubsite.topology (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringFunctor T U) (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.isTerminalOfIso V₀ hV₀ e) Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.topology
    (fun h hg ↦ Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flat_ringFunctor_of_isPullback V₀ e h hg)

/-- The inclusion of the flat affine schemes over `U` is continuous. -/
instance _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatι_isContinuous : (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatι V₀ hV₀ e).IsContinuous (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatTopology V₀ hV₀ e) Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.topology :=
  letI := Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.hasFiniteLimits V₀ e hV₀
  Stacks.FlatObjectsSubsite.ι_isContinuous (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringFunctor T U) (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.isTerminalOfIso V₀ hV₀ e) Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.topology
    (fun h hg ↦ Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flat_ringFunctor_of_isPullback V₀ e h hg)

/-- **Every covering sieve of a flat affine scheme over `U` contains a finite family of flat
morphisms from flat affine schemes which is an fppf covering.** -/
theorem _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.exists_flat_ofArrows_le (Y : Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.FlatOver V₀ hV₀ e) (R : Sieve Y.obj)
    (hR : R ∈ Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.topology (T := T) (V := U) Y.obj) :
    ∃ (I : Type u) (Z : I → Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.FlatOver V₀ hV₀ e) (φ : ∀ i, Z i ⟶ Y),
      (∀ i, ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringFunctor T U).map (φ i).hom.op).hom.Flat) ∧
      Sieve.ofArrows (fun i ↦ (Z i).obj) (fun i ↦ (φ i).hom) ∈ Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.topology (T := T) (V := U) Y.obj ∧
      ∀ i, R (φ i).hom := by
  obtain ⟨n, Z, hZ, φ, hRφ, hcov, hfppf⟩ := Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.exists_finite_fppf_ofArrows_le Y.obj R hR
  rw [Scheme.fppfPrecoverage, Scheme.ofArrows_mem_precoverage_iff] at hfppf
  have hflat : ∀ i, ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringFunctor T U).map (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.homOfScheme Y.obj (hZ i) (φ i)).op).hom.Flat :=
    fun i ↦ Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flat_ringFunctor_map_of_flat _ (hfppf.2 i).1
  refine ⟨ULift.{u} (Fin n), fun i ↦ ⟨Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.memberObj Y.obj (hZ i.down) (φ i.down),
      Stacks.FlatObjectsSubsite.isFlatOver_of_flat _ (hflat i.down) Y.property⟩,
    fun i ↦ ObjectProperty.homMk (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.homOfScheme Y.obj (hZ i.down) (φ i.down)),
    fun i ↦ hflat i.down, ?_, fun i ↦ hRφ i.down⟩
  refine (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.topology (T := T) (V := U)).superset_covering ((Sieve.generate_le_iff _ _).2 ?_) hcov
  rintro _ _ ⟨i⟩
  exact Sieve.ofArrows_mk (I := ULift.{u} (Fin n)) _ _ ⟨i⟩

/-- The inclusion of the flat affine schemes over `U` is cocontinuous. -/
instance _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatι_isCocontinuous :
    (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatι V₀ hV₀ e).IsCocontinuous (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatTopology V₀ hV₀ e) Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.topology :=
  letI := Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.hasFiniteLimits V₀ e hV₀
  Stacks.FlatObjectsSubsite.ι_isCocontinuous (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringFunctor T U) (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.isTerminalOfIso V₀ hV₀ e) Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.topology
    (fun h hg ↦ Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flat_ringFunctor_of_isPullback V₀ e h hg) (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.exists_flat_ofArrows_le V₀ hV₀ e)

/-! ### Modules on the flat affine schemes -/

/-- The structure sheaf of rings on the flat affine schemes over `U`. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatRingSheaf : Sheaf (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatTopology V₀ hV₀ e) RingCat.{u + 1} :=
  ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatι V₀ hV₀ e).sheafPushforwardContinuous RingCat.{u + 1} (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatTopology V₀ hV₀ e)
    Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.topology).obj (Stacks.DenseSubsiteModules.ringRestriction (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.topology (T := T) (V := U))
      ((Stacks.AlgebraicGeometry.BigFppfSpaceOver.topology T X).over U) (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.toSlice T U) Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.sliceRingSheaf)

/-- The sections of the structure sheaf of rings on the flat affine schemes over `U` are
commutative. -/
instance _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatRingSheaf_commSections :
    Stacks.TerminalBaseChange.CommSections (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatRingSheaf V₀ hV₀ e).obj where
  mul_comm A a b := Stacks.TerminalBaseChange.CommSections.mul_comm
    (O := Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringPresheaf (T := T) (V := U)) (op A.unop.obj) a b

/-- **Restriction of sheaves of modules from `(Spaces/X)_fppf` to the flat affine schemes over
`U`.** -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatRestriction :
    SheafOfModules.{u + 1} (Stacks.AlgebraicGeometry.BigFppfSpaceSite.bigFppfRingSheaf T X) ⥤
      SheafOfModules.{u + 1} (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatRingSheaf V₀ hV₀ e) :=
  SheafOfModules.overFunctor (Stacks.AlgebraicGeometry.BigFppfSpaceSite.bigFppfRingSheaf T X) U ⋙
    Stacks.DenseSubsiteModules.moduleRestriction (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.topology (T := T) (V := U))
      ((Stacks.AlgebraicGeometry.BigFppfSpaceOver.topology T X).over U) (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.toSlice T U) Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.sliceRingSheaf ⋙
    SheafOfModules.pushforward.{u + 1} (𝟙 (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatRingSheaf V₀ hV₀ e))

/-- Restriction to the flat affine schemes over `U` preserves finite limits. -/
instance _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatRestriction_preservesFiniteLimits :
    PreservesFiniteLimits (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatRestriction V₀ hV₀ e) := by
  dsimp only [Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatRestriction]
  infer_instance

/-- Restriction to the flat affine schemes over `U` preserves finite colimits. -/
instance _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatRestriction_preservesFiniteColimits :
    PreservesFiniteColimits (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatRestriction V₀ hV₀ e) := by
  have h₁ : PreservesFiniteColimits (SheafOfModules.overFunctor.{u + 1} (Stacks.AlgebraicGeometry.BigFppfSpaceSite.bigFppfRingSheaf T X) U) :=
    open Stacks.SheafOfModules.PushforwardRightExact in
    preservesFiniteColimits_pushforward_of_isAlmostCocontinuous.{u + 1, u + 1, _, _, _, _}
      (Over.forget U) (𝟙 ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.bigFppfRingSheaf T X).over U))
      (Stacks.isAlmostCocontinuous_of_isCocontinuous _ _ _)
  have h₃ : PreservesFiniteColimits
      (SheafOfModules.pushforward.{u + 1} (𝟙 (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatRingSheaf V₀ hV₀ e))) :=
    open Stacks.SheafOfModules.PushforwardRightExact in
    preservesFiniteColimits_pushforward_of_isAlmostCocontinuous.{u + 1, u + 1, _, _, _, _}
      (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatι V₀ hV₀ e) (𝟙 (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatRingSheaf V₀ hV₀ e)) (Stacks.isAlmostCocontinuous_of_isCocontinuous _ _ _)
  dsimp only [Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatRestriction]
  infer_instance

/-- The terminal flat affine scheme over `U`. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatIsTerminal :
    IsTerminal (Stacks.FlatObjectsSubsite.terminalObj (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringFunctor T U)
      (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.isTerminalOfIso V₀ hV₀ e)) :=
  Stacks.FlatObjectsSubsite.isTerminal (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringFunctor T U) (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.isTerminalOfIso V₀ hV₀ e)

/-- The base change presheaf `A ↦ 𝒪(A) ⊗ M` on the flat affine schemes over `U`. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatBaseChangePresheaf :
    ModuleCat.{u + 1} ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatRingSheaf V₀ hV₀ e).obj.obj
        (op (Stacks.FlatObjectsSubsite.terminalObj (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringFunctor T U) (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.isTerminalOfIso V₀ hV₀ e)))) ⥤
      PresheafOfModules.{u + 1} (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatRingSheaf V₀ hV₀ e).obj :=
  Stacks.TerminalBaseChange.baseChangePresheaf.{u + 1} (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatRingSheaf V₀ hV₀ e).obj
    (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatIsTerminal V₀ hV₀ e)

/-- **The base change presheaf on the flat affine schemes over `U` is a sheaf.** -/
theorem _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.isSheaf_flatBaseChangePresheaf (M : ModuleCat.{u + 1} ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatRingSheaf V₀ hV₀ e).obj.obj
    (op (Stacks.FlatObjectsSubsite.terminalObj (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringFunctor T U) (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.isTerminalOfIso V₀ hV₀ e))))) :
    Presheaf.IsSheaf (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatTopology V₀ hV₀ e) ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatBaseChangePresheaf V₀ hV₀ e).obj M).presheaf :=
  (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatι V₀ hV₀ e).op_comp_isSheaf_of_isSheaf (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatTopology V₀ hV₀ e) Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.topology _
    (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.isSheaf_baseChangePresheaf (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.isTerminalOfIso V₀ hV₀ e) M)

/-- **The base change sheaf `A ↦ 𝒪(A) ⊗ M` on the flat affine schemes over `U`.** -/
noncomputable def _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatBaseChange :
    ModuleCat.{u + 1} ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatRingSheaf V₀ hV₀ e).obj.obj
        (op (Stacks.FlatObjectsSubsite.terminalObj (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringFunctor T U) (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.isTerminalOfIso V₀ hV₀ e)))) ⥤
      SheafOfModules.{u + 1} (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatRingSheaf V₀ hV₀ e) where
  obj M := ⟨(Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatBaseChangePresheaf V₀ hV₀ e).obj M, Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.isSheaf_flatBaseChangePresheaf V₀ hV₀ e M⟩
  map φ := ⟨(Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatBaseChangePresheaf V₀ hV₀ e).map φ⟩
  map_id M := SheafOfModules.hom_ext ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatBaseChangePresheaf V₀ hV₀ e).map_id M)
  map_comp φ ψ := SheafOfModules.hom_ext ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatBaseChangePresheaf V₀ hV₀ e).map_comp φ ψ)

/-- The base change sheaf followed by the forgetful functor is the base change presheaf. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatBaseChangeForgetIso :
    Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatBaseChange V₀ hV₀ e ⋙ SheafOfModules.forget.{u + 1} (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatRingSheaf V₀ hV₀ e) ≅
      Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatBaseChangePresheaf V₀ hV₀ e :=
  Iso.refl _

/-- The base change sheaf functor is additive. -/
instance _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatBaseChange_additive : (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatBaseChange V₀ hV₀ e).Additive where
  map_add {_ _ _ _} := SheafOfModules.hom_ext ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatBaseChangePresheaf V₀ hV₀ e).map_add)

/-- The base change presheaf functor on the flat affine schemes over `U` preserves finite
limits. -/
instance _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatBaseChangePresheaf_preservesFiniteLimits :
    PreservesFiniteLimits (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatBaseChangePresheaf V₀ hV₀ e) := by
  refine ⟨fun J _ _ ↦ ⟨fun {K} ↦ ⟨fun {c} hc ↦
    ⟨PresheafOfModules.evaluationJointlyReflectsLimits _ _ (fun Y ↦ ?_)⟩⟩⟩⟩
  have hflat : (Stacks.TerminalBaseChange.rho (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatRingSheaf V₀ hV₀ e).obj
      (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatIsTerminal V₀ hV₀ e) Y).Flat := Y.unop.property
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hflat
  exact (IsLimit.postcomposeHomEquiv (Functor.isoWhiskerLeft K
      (Stacks.TerminalBaseChange.baseChangeEvaluationIso.{u + 1} (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatRingSheaf V₀ hV₀ e).obj
        (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatIsTerminal V₀ hV₀ e) Y)).symm _).symm
    (IsLimit.ofIsoLimit (isLimitOfPreserves (ModuleCat.extendScalars.{u + 1, u + 1, u + 1}
      (Stacks.TerminalBaseChange.rho (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatRingSheaf V₀ hV₀ e).obj (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatIsTerminal V₀ hV₀ e) Y)) hc)
      (Cone.ext (Iso.refl _) (fun _ ↦ rfl)))

/-- The base change sheaf functor preserves finite limits. -/
instance _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatBaseChange_preservesFiniteLimits :
    PreservesFiniteLimits (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatBaseChange V₀ hV₀ e) := by
  have : PreservesFiniteLimits (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatBaseChange V₀ hV₀ e ⋙
      SheafOfModules.forget.{u + 1} (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatRingSheaf V₀ hV₀ e)) :=
    inferInstanceAs (PreservesFiniteLimits (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatBaseChangePresheaf V₀ hV₀ e))
  exact preservesFiniteLimits_of_reflects_of_preserves _
    (SheafOfModules.forget.{u + 1} (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatRingSheaf V₀ hV₀ e))

/-- The base change sheaf functor preserves finite colimits. -/
instance _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatBaseChange_preservesFiniteColimits :
    PreservesFiniteColimits (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatBaseChange V₀ hV₀ e) := by
  have : PreservesFiniteColimits (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatBaseChange V₀ hV₀ e ⋙
      SheafOfModules.forget.{u + 1} (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatRingSheaf V₀ hV₀ e)) :=
    inferInstanceAs (PreservesFiniteColimits (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatBaseChangePresheaf V₀ hV₀ e))
  exact preservesFiniteColimits_of_reflects_of_preserves _
    (SheafOfModules.forget.{u + 1} (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatRingSheaf V₀ hV₀ e))

/-- **The comparison of a sheaf of modules on the flat affine schemes with the base change of its
sections over `U`.** -/
noncomputable def _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatComparison :
    SheafOfModules.evaluation.{u + 1} (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatRingSheaf V₀ hV₀ e)
        (op (Stacks.FlatObjectsSubsite.terminalObj (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringFunctor T U) (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.isTerminalOfIso V₀ hV₀ e))) ⋙
      Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatBaseChange V₀ hV₀ e ⟶ 𝟭 _ where
  app G := ⟨Stacks.TerminalBaseChange.baseChangeComparison.{u + 1} (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatRingSheaf V₀ hV₀ e).obj
    (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatIsTerminal V₀ hV₀ e) G.val⟩
  naturality _ _ f := SheafOfModules.hom_ext
    (Stacks.TerminalBaseChange.baseChangeComparison_naturality.{u + 1} _ _ f.val)

/-- The comparison on the flat affine schemes is invertible at `G` if and only if the base-change
comparison of its underlying presheaf of modules is. -/
lemma _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.isIso_flatComparison_app_iff (G : SheafOfModules.{u + 1} (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatRingSheaf V₀ hV₀ e)) :
    IsIso ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatComparison V₀ hV₀ e).app G) ↔
      IsIso (Stacks.TerminalBaseChange.baseChangeComparison.{u + 1} (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatRingSheaf V₀ hV₀ e).obj
        (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatIsTerminal V₀ hV₀ e) G.val) :=
  ⟨fun _ ↦ inferInstanceAs
      (IsIso ((SheafOfModules.forget _).map ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatComparison V₀ hV₀ e).app G))),
    fun h ↦ by
      have : IsIso ((SheafOfModules.forget.{u + 1} (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatRingSheaf V₀ hV₀ e)).map
        ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatComparison V₀ hV₀ e).app G)) := h
      exact isIso_of_reflects_iso _ (SheafOfModules.forget.{u + 1} (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatRingSheaf V₀ hV₀ e))⟩

/-- The comparison on the flat affine schemes is invertible at a base change sheaf. -/
instance _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.isIso_flatComparison_app_flatBaseChange (M) :
    IsIso ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatComparison V₀ hV₀ e).app ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatBaseChange V₀ hV₀ e).obj M)) :=
  (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.isIso_flatComparison_app_iff V₀ hV₀ e _).2
    (Stacks.TerminalBaseChange.isIso_baseChangeComparison_baseChangePresheaf.{u + 1} _ _ M)

/-- The sheaf of modules on the affine schemes over `U` attached to a sheaf of modules on
`(Spaces/X)_fppf`. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.affineRestriction (N : SheafOfModules.{u + 1} (Stacks.AlgebraicGeometry.BigFppfSpaceSite.bigFppfRingSheaf T X)) :
    SheafOfModules.{u + 1} (Stacks.DenseSubsiteModules.ringRestriction (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.topology (T := T) (V := U))
      ((Stacks.AlgebraicGeometry.BigFppfSpaceOver.topology T X).over U) (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.toSlice T U) Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.sliceRingSheaf) :=
  (Stacks.DenseSubsiteModules.moduleRestriction (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.topology (T := T) (V := U))
    ((Stacks.AlgebraicGeometry.BigFppfSpaceOver.topology T X).over U) (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.toSlice T U) Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.sliceRingSheaf).obj (N.over U)

/-- The comparison on the flat affine schemes is invertible at the restriction of a sheaf of
modules which is cartesian over every flat affine scheme over `U`. -/
theorem _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.isIso_flatComparison_app_flatRestriction (N : SheafOfModules.{u + 1} (Stacks.AlgebraicGeometry.BigFppfSpaceSite.bigFppfRingSheaf T X))
    (h : ∀ (Y : Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.FlatOver V₀ hV₀ e) (g : Y.obj ⟶ Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ofIso V₀ hV₀ e),
      IsIso (Stacks.PresheafOfModules.restrictionBaseChange.{u + 1, u, u + 1, u + 1}
        (R := Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringFunctor T U) (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.affineRestriction N).val g.op)) :
    IsIso ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatComparison V₀ hV₀ e).app ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatRestriction V₀ hV₀ e).obj N)) := by
  rw [Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.isIso_flatComparison_app_iff]
  apply Stacks.TerminalBaseChange.isIso_baseChangeComparison_of_forall
  intro Y
  exact (Stacks.PresheafOfModules.isIso_restrictionBaseChange_pushforward_iff (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatι V₀ hV₀ e)
    (Stacks.DenseSubsiteModules.ringRestriction (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.topology (T := T) (V := U))
      ((Stacks.AlgebraicGeometry.BigFppfSpaceOver.topology T X).over U) (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.toSlice T U) Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.sliceRingSheaf) (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.affineRestriction N)
    (Stacks.TerminalBaseChange.iota (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatIsTerminal V₀ hV₀ e) Y)).2 (h Y.unop _)

/-- Evaluation at the terminal flat affine scheme over `U` preserves zero morphisms. -/
instance _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.instPreservesZeroMorphismsSheafOfModulesFlatOverFlatRingSheafModuleCatCarrierObjOppositeRingCatObjFunctorIsSheafFlatTopologyOpTerminalObjRingFunctorIsTerminalOfIsoEvaluation : (SheafOfModules.evaluation.{u + 1} (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatRingSheaf V₀ hV₀ e)
    (op (Stacks.FlatObjectsSubsite.terminalObj (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringFunctor T U)
      (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.isTerminalOfIso V₀ hV₀ e)))).PreservesZeroMorphisms where
  map_zero _ _ := rfl

/-- **The homology of a short complex of sheaves of modules on `(Spaces/X)_fppf` which are
cartesian over the flat affine schemes over `U` is again cartesian there.** -/
theorem _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.isIso_flatComparison_app_homology
    (S : ShortComplex (SheafOfModules.{u + 1} (Stacks.AlgebraicGeometry.BigFppfSpaceSite.bigFppfRingSheaf T X)))
    (h₁ : ∀ (Y : Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.FlatOver V₀ hV₀ e) (g : Y.obj ⟶ Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ofIso V₀ hV₀ e),
      IsIso (Stacks.PresheafOfModules.restrictionBaseChange.{u + 1, u, u + 1, u + 1}
        (R := Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringFunctor T U) (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.affineRestriction S.X₁).val g.op))
    (h₂ : ∀ (Y : Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.FlatOver V₀ hV₀ e) (g : Y.obj ⟶ Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ofIso V₀ hV₀ e),
      IsIso (Stacks.PresheafOfModules.restrictionBaseChange.{u + 1, u, u + 1, u + 1}
        (R := Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringFunctor T U) (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.affineRestriction S.X₂).val g.op))
    (h₃ : ∀ (Y : Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.FlatOver V₀ hV₀ e) (g : Y.obj ⟶ Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ofIso V₀ hV₀ e),
      IsIso (Stacks.PresheafOfModules.restrictionBaseChange.{u + 1, u, u + 1, u + 1}
        (R := Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringFunctor T U) (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.affineRestriction S.X₃).val g.op)) :
    IsIso ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatComparison V₀ hV₀ e).app ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatRestriction V₀ hV₀ e).obj S.homology)) :=
  Stacks.CategoryTheory.isIso_app_map_homology (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatRestriction V₀ hV₀ e) (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatBaseChange V₀ hV₀ e) _
    (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flatComparison V₀ hV₀ e) (fun _ ↦ inferInstance) S
    (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.isIso_flatComparison_app_flatRestriction V₀ hV₀ e _ h₁)
    (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.isIso_flatComparison_app_flatRestriction V₀ hV₀ e _ h₂)
    (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.isIso_flatComparison_app_flatRestriction V₀ hV₀ e _ h₃)

end AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver

end
