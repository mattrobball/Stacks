module

public import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.CartesianFaithfullyFlat
public import StacksFrontier.AlgebraicGeometry.Spaces.Topologies.BigFppfAffinePresentedModules
public import StacksFrontier.AlgebraicGeometry.Spaces.Topologies.BigFppfFlatAffineSchemesOver
public import StacksFrontier.CategoryTheory.Sites.Modules.CartesianLocalOnCover

/-!
# Locally presented modules on `(Spaces/X)_fppf` are cartesian along maps of affines

Let `T` be a big fppf site of algebraic spaces over a scheme `S` and `X` one of its objects. A
sheaf of modules `N` on `(Spaces/X)_fppf` which has a global presentation over the objects of a
covering of every object is *cartesian* over the morphisms of affine schemes over an affine object
`U`: the restriction map exhibits the sections over the source as the base change of the sections
over the target.

## Main results

* `AffineSchemesOver.isIso_restrictionBaseChange_of_hasGlobalPresentation`: a module presented
  over an affine scheme `W` over `U` is cartesian over every morphism into `W`.
* `AffineSchemesOver.isIso_restrictionBaseChange_of_flat`: a locally presented module is cartesian
  over every morphism with flat ring map between affine schemes over an affine `U`.
* `AffineSchemesOver.isIso_restrictionBaseChange_of_locallyPresented`: a locally presented module
  is cartesian over every morphism between affine schemes over an affine `U`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace Stacks.PresheafOfModules

variable {C : Type*} [Category* C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}
  (M : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat))

/-- Being cartesian over a morphism transfers along equalities of its source and target. -/
theorem isIso_restrictionBaseChange_of_eq {A A' B B' : C} (hA : A = A') (hB : B = B')
    (g : B ⟶ A) (g' : B' ⟶ A') (hg : g' = eqToHom hB.symm ≫ g ≫ eqToHom hA)
    (h : IsIso (restrictionBaseChange.{_, _, u, u} M g.op)) :
    IsIso (restrictionBaseChange.{_, _, u, u} M g'.op) := by
  subst hA hB
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hg
  subst hg
  exact h

/-- Being cartesian over a morphism of the opposite category transfers along equalities of its
source and target. -/
theorem isIso_restrictionBaseChange_of_eq_op {A A' B B' : Cᵒᵖ} (hA : A = A') (hB : B = B')
    (f : A ⟶ B) (f' : A' ⟶ B') (hf : f' = eqToHom hA.symm ≫ f ≫ eqToHom hB)
    (h : IsIso (restrictionBaseChange.{_, _, u, u} M f)) :
    IsIso (restrictionBaseChange.{_, _, u, u} M f') := by
  subst hA hB
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hf
  subst hf
  exact h

end Stacks.PresheafOfModules

namespace AlgebraicGeometry.BigFppfSpaceSite

variable {S : Scheme.{u}} {T : Stacks.AlgebraicGeometry.BigFppfSpaceSite S} {X : T.Spaces}

/-- The sections of the ring sheaf of `(Spaces/X)_fppf` are commutative. -/
instance _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.bigFppfRingSheaf_commSections :
    Stacks.TerminalBaseChange.CommSections (Stacks.AlgebraicGeometry.BigFppfSpaceSite.bigFppfRingSheaf T X).obj where
  mul_comm A a b := mul_comm (G := (T.structureSheaf X).obj.obj A) a b

/-- The sections of the restriction of the ring sheaf of `(Spaces/X)_fppf` to the slice over `U`
are commutative. -/
instance _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.sliceRingSheaf_commSections (U : Stacks.AlgebraicGeometry.BigFppfSpaceOver T X) :
    Stacks.TerminalBaseChange.CommSections ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.bigFppfRingSheaf T X).over U).obj where
  mul_comm A a b := mul_comm (G := (T.structureSheaf X).obj.obj (op A.unop.left)) a b

namespace AffineSchemesOver

variable {U : Stacks.AlgebraicGeometry.BigFppfSpaceOver T X}

/-- **The base-change comparison of the restriction of a sheaf of modules to the affine schemes
over `U` is that of the sheaf itself**, along the image morphism in `(Spaces/X)_fppf`. -/
theorem _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.isIso_restrictionBaseChange_affineRestriction_iff
    (N : SheafOfModules.{u + 1} (Stacks.AlgebraicGeometry.BigFppfSpaceSite.bigFppfRingSheaf T X)) {Y Y' : Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver T U}
    (k : Y ⟶ Y') :
    IsIso (Stacks.PresheafOfModules.restrictionBaseChange.{_, _, u + 1, u + 1}
        (R := Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringFunctor T U) (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.affineRestriction N).val k.op) ↔
      IsIso (Stacks.PresheafOfModules.restrictionBaseChange.{_, _, u + 1, u + 1}
        (R := Stacks.TerminalBaseChange.commPresheaf (Stacks.AlgebraicGeometry.BigFppfSpaceSite.bigFppfRingSheaf T X).obj) N.val
        ((Over.forget U).map ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.toSlice T U).map k)).op) := by
  have h₁ := Stacks.PresheafOfModules.isIso_restrictionBaseChange_pushforward_iff
    (J := Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.topology (T := T) (V := U)) (K := (Stacks.AlgebraicGeometry.BigFppfSpaceOver.topology T X).over U) (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.toSlice T U)
    ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.bigFppfRingSheaf T X).over U) (N.over U) k.op
  have h₂ := Stacks.PresheafOfModules.isIso_restrictionBaseChange_pushforward_iff
    (J := (Stacks.AlgebraicGeometry.BigFppfSpaceOver.topology T X).over U) (K := Stacks.AlgebraicGeometry.BigFppfSpaceOver.topology T X)
    (Over.forget U) (Stacks.AlgebraicGeometry.BigFppfSpaceSite.bigFppfRingSheaf T X) N ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.toSlice T U).op.map k.op)
  exact h₁.trans h₂

/-- Discrete limits of presheaves on the big fppf site over `S` (instance search times out
without this shortcut). -/
local instance (priority := high) _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.hasLimitsOfShape_discrete_presheaf_bigFppfAffineCartesianModules
    (J : Type) :
    HasLimitsOfShape (Discrete J) ((Stacks.AlgebraicGeometry.BigFppfOver T.schemeSite S T.scheme_mem)ᵒᵖ ⥤ Type u) :=
  inferInstance

/-- **A sheaf of modules presented over an affine scheme `W` over `U` is cartesian over every
morphism of affine schemes into `W`.** -/
theorem _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.isIso_restrictionBaseChange_of_hasGlobalPresentation
    (N : SheafOfModules.{u + 1} (Stacks.AlgebraicGeometry.BigFppfSpaceSite.bigFppfRingSheaf T X)) {W Y : Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver T U}
    (hW : (Stacks.SheafOfModules.HasGlobalPresentation (N.over ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.toOver T U).obj W)))) (k : Y ⟶ W) :
    IsIso (Stacks.PresheafOfModules.restrictionBaseChange.{_, _, u + 1, u + 1}
      (R := Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringFunctor T U) (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.affineRestriction N).val k.op) := by
  rw [Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.isIso_restrictionBaseChange_affineRestriction_iff]
  let V' : Stacks.AlgebraicGeometry.BigFppfSpaceOver T X := (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.toOver T U).obj W
  let e' : (Stacks.AlgebraicGeometry.schemeSpaceFunctor T.schemeSite S T.scheme_mem).obj W.obj.left ≅ V'.left := Iso.refl _
  obtain ⟨p⟩ := Stacks.SheafOfModules.HasGlobalPresentation.nonempty_presentation.{u + 1, u + 1, u + 1} hW
  obtain ⟨M', ⟨eM⟩⟩ := Stacks.DenseSubsiteBaseChange.exists_iso_associatedSheaf_of_presentation
    (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.baseChangeIsSheaf (V := V') W.obj.left W.property e')
    (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.isTerminal_toSlice_ofIso (U := V') W.obj.left W.property e') p
  let R' := Stacks.DenseSubsiteModules.moduleRestriction (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.topology (T := T) (V := V'))
    ((Stacks.AlgebraicGeometry.BigFppfSpaceOver.topology T X).over V') (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.toSlice T V') Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.sliceRingSheaf
  let Ŷ : Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver T V' :=
    ⟨CostructuredArrow.mk ((Stacks.AlgebraicGeometry.schemeSpaceFunctor T.schemeSite S T.scheme_mem).map k.hom.left),
      Y.property⟩
  let k' : Ŷ ⟶ Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ofIso W.obj.left W.property e' :=
    ObjectProperty.homMk (CostructuredArrow.homMk k.hom.left (Category.comp_id _))
  have h₁ := (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.isIso_restrictionBaseChange_affineRestriction_iff N k').mp
    (@Stacks.PresheafOfModules.isIso_restrictionBaseChange_of_iso _ _ (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringFunctor T V') _ _
      ((SheafOfModules.forget _).mapIso (R'.mapIso eM ≪≫
        (Stacks.DenseSubsiteBaseChange.associatedSheafRestrictionIso
          (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.baseChangeIsSheaf (V := V') W.obj.left W.property e')).app M')).symm _ _ k'.op
      (Stacks.TerminalBaseChange.isIso_restrictionBaseChange_baseChangePresheaf.{u + 1}
        (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringPresheaf (T := T) (V := V')) (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.isTerminalOfIso W.obj.left W.property e') M' k'))
  refine Stacks.PresheafOfModules.isIso_restrictionBaseChange_of_eq N.val ?_ ?_
    ((Over.forget V').map ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.toSlice T V').map k')) ((Over.forget U).map ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.toSlice T U).map k))
    ?_ h₁
  · change Over.mk ((Iso.refl _).hom ≫ W.obj.hom ≫ U.hom) = Over.mk (W.obj.hom ≫ U.hom)
    rw [Iso.refl_hom, Category.id_comp]
  · change Over.mk ((Stacks.AlgebraicGeometry.schemeSpaceFunctor T.schemeSite S T.scheme_mem).map k.hom.left ≫
        W.obj.hom ≫ U.hom) = Over.mk (Y.obj.hom ≫ U.hom)
    rw [← Category.assoc, CostructuredArrow.w k.hom]
  · apply Over.OverMorphism.ext
    simp
    rfl

/-- The affine schemes over `U` mapping to an affine scheme `W₀` over `U` over which a sheaf of
modules has a global presentation. -/
def _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.presentedSieve (W₀ : Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver T U)
    (N : SheafOfModules.{u + 1} (Stacks.AlgebraicGeometry.BigFppfSpaceSite.bigFppfRingSheaf T X)) : Sieve W₀ where
  arrows W _ := (Stacks.SheafOfModules.HasGlobalPresentation (N.over ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.toOver T U).obj W)))
  downward_closed {_W _W'} _ hW f :=
    Stacks.SheafOfModules.HasGlobalPresentation.overMap.{u + 1, u + 1, u + 1} N ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.toOver T U).map f) hW

/-- **A locally presented sheaf of modules is presented over a covering of every affine scheme
over `U`.** -/
theorem _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.presentedSieve_mem (W₀ : Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver T U)
    (N : SheafOfModules.{u + 1} (Stacks.AlgebraicGeometry.BigFppfSpaceSite.bigFppfRingSheaf T X))
    (hN : ∀ Z : Stacks.AlgebraicGeometry.BigFppfSpaceOver T X,
      Sieve.generate (fun (Z' : Stacks.AlgebraicGeometry.BigFppfSpaceOver T X) (_ : Z' ⟶ Z) ↦
        (Stacks.SheafOfModules.HasGlobalPresentation (N.over Z'))) ∈ Stacks.AlgebraicGeometry.BigFppfSpaceOver.topology T X Z) :
    Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.presentedSieve W₀ N ∈ Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.topology (T := T) (V := U) W₀ := by
  let K := (Stacks.AlgebraicGeometry.BigFppfSpaceOver.topology T X).over U
  let S₁ : Sieve ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.toSlice T U).obj W₀) :=
    { arrows := fun Z _ ↦ (Stacks.SheafOfModules.HasGlobalPresentation (N.over Z.left))
      downward_closed := fun {Z Z'} _ hZ f ↦
        Stacks.SheafOfModules.HasGlobalPresentation.overMap.{u + 1, u + 1, u + 1} N f.left hZ }
  have hS₁ : S₁ ∈ K _ := by
    rw [GrothendieckTopology.mem_over_iff]
    refine (Stacks.AlgebraicGeometry.BigFppfSpaceOver.topology T X).superset_covering ?_ (hN _)
    rw [Sieve.generate_le_iff]
    intro Z' a ha
    rwa [Sieve.overEquiv_iff]
  rw [Functor.mem_inducedTopology_iff_of_isCoverDense]
  refine K.superset_covering ?_ (K.bind_covering hS₁ (fun Z f _ ↦
    (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.toSlice T U).is_cover_of_isCoverDense K Z))
  rintro _ _ ⟨Z, g₁, f, hf, ⟨c⟩, rfl⟩
  exact ⟨c.obj, (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.toSlice T U).preimage (c.map ≫ f), c.lift,
    Stacks.SheafOfModules.HasGlobalPresentation.overMap.{u + 1, u + 1, u + 1} N c.map.left hf,
    by rw [Functor.map_preimage, ← Category.assoc, c.fac]⟩

variable (V₀ : T.Schemes)
  (hV₀ : IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme T.schemeSite S T.scheme_mem).obj V₀))
  (e : (Stacks.AlgebraicGeometry.schemeSpaceFunctor T.schemeSite S T.scheme_mem).obj V₀ ≅ U.left)

include hV₀ e in
/-- **A locally presented sheaf of modules on `(Spaces/X)_fppf` is cartesian over every morphism
with flat ring map between affine schemes over an affine `U`.** -/
theorem _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.isIso_restrictionBaseChange_of_flat (N : SheafOfModules.{u + 1} (Stacks.AlgebraicGeometry.BigFppfSpaceSite.bigFppfRingSheaf T X))
    (hN : ∀ Z : Stacks.AlgebraicGeometry.BigFppfSpaceOver T X,
      Sieve.generate (fun (Z' : Stacks.AlgebraicGeometry.BigFppfSpaceOver T X) (_ : Z' ⟶ Z) ↦
        (Stacks.SheafOfModules.HasGlobalPresentation (N.over Z'))) ∈ Stacks.AlgebraicGeometry.BigFppfSpaceOver.topology T X Z)
    {Y W₀ : Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver T U} (g : Y ⟶ W₀)
    (hg : ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringFunctor T U).map g.op).hom.Flat) :
    IsIso (Stacks.PresheafOfModules.restrictionBaseChange.{_, _, u + 1, u + 1}
      (R := Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringFunctor T U) (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.affineRestriction N).val g.op) := by
  classical
  have := Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.hasFiniteLimits V₀ e hV₀
  obtain ⟨n, Z, hZ, φ, hRφ, hcov, -⟩ := Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.exists_finite_fppf_ofArrows_le W₀
    (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.presentedSieve W₀ N) (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.presentedSieve_mem W₀ N hN)
  let W : Fin n → Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver T U := fun i ↦ Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.memberObj W₀ (hZ i) (φ i)
  let gw : ∀ i, W i ⟶ W₀ := fun i ↦ Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.homOfScheme W₀ (hZ i) (φ i)
  let M := (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.affineRestriction (U := U) N).val
  have hsT : Presieve.IsSheaf (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.topology (T := T) (V := U)) (M.presheaf ⋙ forget AddCommGrpCat) := by
    rw [← isSheaf_iff_isSheaf_of_type]
    exact (Presheaf.isSheaf_iff_isSheaf_comp (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.topology (T := T) (V := U))
      M.presheaf (forget AddCommGrpCat)).mp (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.affineRestriction (U := U) N).isSheaf
  have hsf {Y' : Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver T U} {R : Presieve Y'}
      (h : Sieve.generate R ∈ Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.topology (T := T) (V := U) Y') :
      Presieve.IsSheafFor (M.presheaf ⋙ forget AddCommGrpCat) R :=
    (Presieve.isSheafFor_iff_generate _).mpr (hsT _ h)
  have hcoverU : Sieve.ofArrows (fun i ↦ pullback g (gw i))
      (fun i ↦ pullback.fst g (gw i)) ∈ Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.topology (T := T) (V := U) Y := by
    refine (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.topology (T := T) (V := U)).superset_covering ?_
      ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.topology (T := T) (V := U)).pullback_stable g hcov)
    rintro Z' h ⟨Y', g₁, g₂, ⟨i⟩, hg'⟩
    have hmem := (Sieve.ofArrows (fun i ↦ pullback g (gw i))
        (fun i ↦ pullback.fst g (gw i))).downward_closed
      (Sieve.ofArrows_mk (fun i ↦ pullback g (gw i)) (fun i ↦ pullback.fst g (gw i)) i)
      (pullback.lift h g₁ hg'.symm)
    rwa [pullback.lift_fst] at hmem
  refine Stacks.PresheafOfModules.isIso_restrictionBaseChange_of_cover (R := Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringFunctor T U) M g
    W gw hg (hsf hcov) (hsf hcoverU)
    (fun i ↦ Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.isPushout_ringPresheaf (f := g) (g := gw i) (p₁ := pullback.fst g (gw i))
      (p₂ := pullback.snd g (gw i))
      ((IsPullback.of_hasPullback g (gw i)).map (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.toSchemeFunctor V₀ e)))
    (fun c ↦ Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.isPushout_ringPresheaf (f := g) (g := pullback.fst (gw c.1) (gw c.2) ≫ gw c.1)
      (p₁ := pullback.fst g _) (p₂ := pullback.snd g _)
      ((IsPullback.of_hasPullback g _).map (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.toSchemeFunctor V₀ e)))
    (fun i ↦ Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.isIso_restrictionBaseChange_of_hasGlobalPresentation N (hRφ i) _)
    (fun c ↦ Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.isIso_restrictionBaseChange_of_hasGlobalPresentation N
      (Stacks.SheafOfModules.HasGlobalPresentation.overMap.{u + 1, u + 1, u + 1} N
        ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.toOver T U).map (pullback.fst (gw c.1) (gw c.2))) (hRφ c.1)) _)

include hV₀ e in
/-- **A locally presented sheaf of modules on `(Spaces/X)_fppf` is cartesian over every morphism
of affine schemes over an affine `U`.** -/
theorem _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.isIso_restrictionBaseChange_of_locallyPresented
    (N : SheafOfModules.{u + 1} (Stacks.AlgebraicGeometry.BigFppfSpaceSite.bigFppfRingSheaf T X))
    (hN : ∀ Z : Stacks.AlgebraicGeometry.BigFppfSpaceOver T X,
      Sieve.generate (fun (Z' : Stacks.AlgebraicGeometry.BigFppfSpaceOver T X) (_ : Z' ⟶ Z) ↦
        (Stacks.SheafOfModules.HasGlobalPresentation (N.over Z'))) ∈ Stacks.AlgebraicGeometry.BigFppfSpaceOver.topology T X Z)
    {Y W₀ : Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver T U} (g : Y ⟶ W₀) :
    IsIso (Stacks.PresheafOfModules.restrictionBaseChange.{_, _, u + 1, u + 1}
      (R := Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringFunctor T U) (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.affineRestriction N).val g.op) := by
  classical
  have := Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.hasFiniteLimits V₀ e hV₀
  obtain ⟨n, Z, hZ, φ, hRφ, -, hfppf⟩ := Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.exists_finite_fppf_ofArrows_le W₀
    (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.presentedSieve W₀ N) (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.presentedSieve_mem W₀ N hN)
  let G := Stacks.AlgebraicGeometry.BigFppfOver.toScheme T.schemeSite S T.scheme_mem
  let W : Fin n → Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver T U := fun i ↦ Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.memberObj W₀ (hZ i) (φ i)
  let gw : ∀ i, W i ⟶ W₀ := fun i ↦ Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.homOfScheme W₀ (hZ i) (φ i)
  have hflat : ∀ i, Flat (G.map (gw i).hom.left) := by
    have h := hfppf
    rw [Scheme.fppfPrecoverage, Scheme.ofArrows_mem_precoverage_iff] at h
    exact fun i ↦ (h.2 i).1
  have hgw : ∀ i, ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringFunctor T U).map (gw i).op).hom.Flat :=
    fun i ↦ Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flat_ringFunctor_map_of_flat (gw i) (hflat i)
  have hq : ∀ i, ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringFunctor T U).map (pullback.fst g (gw i)).op).hom.Flat :=
    fun i ↦ Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flat_ringFunctor_of_isPullback V₀ e (IsPullback.of_hasPullback g (gw i)) (hgw i)
  have hff := Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.faithfullyFlat_pi_of_fppf Y (fun i ↦ pullback g (gw i))
    (fun i ↦ pullback.fst g (gw i))
    (Precoverage.mem_coverings_of_isPullback (fun i ↦ G.map (gw i).hom.left) hfppf
      (G.map g.hom.left) (fun i ↦ G.map (pullback.fst g (gw i)).hom.left)
      (fun i ↦ G.map (pullback.snd g (gw i)).hom.left)
      (fun i ↦ (IsPullback.of_hasPullback g (gw i)).map (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.toSchemeFunctor V₀ e)))
  refine Stacks.PresheafOfModules.isIso_restrictionBaseChange_of_faithfullyFlat
    (R := Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringFunctor T U) (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.affineRestriction N).val g.op (fun i ↦ Opposite.op (pullback g (gw i)))
    (fun i ↦ (pullback.fst g (gw i)).op) hff
    (fun i ↦ Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.isIso_restrictionBaseChange_of_flat V₀ hV₀ e N hN _ (hq i)) (fun i ↦ ?_)
  rw [← op_comp, pullback.condition, op_comp]
  exact Stacks.PresheafOfModules.isIso_restrictionBaseChange_comp _ _ _
    (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.isIso_restrictionBaseChange_of_flat V₀ hV₀ e N hN _ (hgw i))
    (Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.isIso_restrictionBaseChange_of_hasGlobalPresentation N (hRφ i) _)

end AffineSchemesOver

end AlgebraicGeometry.BigFppfSpaceSite

end
