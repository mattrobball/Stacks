module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.RestrictionOfScalars
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.InverseImage
public import StacksFrontier.Algebra.Category.ModuleCat.ExtendScalarsAlongSurjection
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.OfStrictTower

/-!
# Restriction of scalars along a surjection reflects constructibility

Let `f : R →+* S` be a surjective homomorphism of Noetherian rings. For a sheaf `F` of
`S`-modules on the small étale site of a scheme, if `F` read as a sheaf of `R`-modules is
constructible, then `F` is constructible. For `ℤ_ℓ → ℤ/ℓⁿ⁺¹ℤ` this gives the descent of
constructibility from `ℤ_ℓ` to `ℤ/ℓⁿ⁺¹ℤ` for the levels of a strict ℓ-adic tower.

## Main definitions

* `CategoryTheory.extendScalarsSheafRestrictScalarsSheafIso`: for `f` surjective, extending the
  scalars of a sheaf of `S`-modules read over `R` gives it back.
* `Stacks.EtaleCohomology.strictTowerLevelRestrictScalarsIso`: level `n` of the ℓ-adic sheaf of a
  strict tower, read over `ℤ_ℓ`, is `Hₙ`.

## Main results

* `CategoryTheory.ModuleCat.restrictScalars_full_of_surjective`: restriction of scalars along a
  surjective ring homomorphism is full.
* `Stacks.EtaleCohomology.isConstructibleModuleSheaf_of_restrictScalars`: restriction of scalars
  along a surjection of Noetherian rings reflects constructibility.
* `Stacks.EtaleCohomology.isConstructibleModuleSheaf_strictTowerLevel`: a level of a strict ℓ-adic
  tower which is constructible over `ℤ_ℓ` is constructible over `ℤ/ℓⁿ⁺¹ℤ`.

## References

* [Stacks Project, Tag 0GKB](https://stacks.math.columbia.edu/tag/0GKB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite _root_.Stacks.CategoryTheory.LAdicTower
open AlgebraicGeometry _root_.Stacks.AlgebraicGeometry.SmallEtale

universe u w r s v c

namespace CategoryTheory

/-- Restriction of scalars along a surjective ring homomorphism is full: an `R`-linear map
between `S`-modules is `S`-linear. -/
theorem _root_.Stacks.CategoryTheory.ModuleCat.restrictScalars_full_of_surjective {R : Type r} {S : Type s} [Ring R] [Ring S]
    (f : R →+* S) (hf : Function.Surjective f) : (ModuleCat.restrictScalars.{v} f).Full where
  map_surjective {M N} g := ⟨ModuleCat.ofHom
    { toFun := g.hom
      map_add' := g.hom.map_add
      map_smul' := fun a x => by
        obtain ⟨b, rfl⟩ := hf a
        exact g.hom.map_smul b x }, rfl⟩

/-- For `f : R →+* S` surjective, extending the scalars of a sheaf of `S`-modules read over `R`
gives it back. -/
def _root_.Stacks.CategoryTheory.extendScalarsSheafRestrictScalarsSheafIso {C : Type c} [Category.{v} C]
    (J : GrothendieckTopology C) {R : Type r} {S : Type s} [CommRing R] [CommRing S]
    [HasWeakSheafify J (ModuleCat.{max r s w} S)] (f : R →+* S) (hf : Function.Surjective f)
    (F : Sheaf J (ModuleCat.{max r s w} S)) :
    (Stacks.CategoryTheory.extendScalarsSheaf.{w} J R S f).obj ((Stacks.CategoryTheory.restrictScalarsSheaf.{w} J f).obj F) ≅ F :=
  haveI := Stacks.CategoryTheory.ModuleCat.restrictScalars_full_of_surjective.{r, s, max r s w} f hf
  (presheafToSheaf J (ModuleCat.{max r s w} S)).mapIso
      (Functor.isoWhiskerLeft F.obj
          (asIso (ModuleCat.extendRestrictScalarsAdj.{max r s w} f).counit) ≪≫
        Functor.rightUnitor F.obj) ≪≫
    (sheafificationIso F).symm

end CategoryTheory

namespace Stacks.EtaleCohomology

/-- Restriction of scalars along a surjection of Noetherian rings reflects constructibility of
sheaves of modules on the small étale site. -/
theorem isConstructibleModuleSheaf_of_restrictScalars
    (B : AlgebraicGeometry.BigEtaleSite.{u}) (X : B.Scheme)
    (R : Type r) (S : Type s) [CommRing R] [CommRing S]
    [IsNoetherianRing R] [IsNoetherianRing S] (f : R →+* S) (hf : Function.Surjective f)
    [HasWeakSheafify (topology B X.obj X.property) (ModuleCat.{max r s w} S)]
    [∀ (A T : B.Scheme) (g : T ⟶ A),
      ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
        (ModuleCat.{max r s w} R)
        (topology B A.obj A.property)
        (topology B T.obj T.property)).IsRightAdjoint]
    [∀ (T : B.Scheme) (V : AlgebraicGeometry.SmallEtale B T.obj T.property),
      HasWeakSheafify ((topology B T.obj T.property).over V)
        (ModuleCat.{max r s w} R)]
    [∀ (A T : B.Scheme) (g : T ⟶ A),
      ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
        (ModuleCat.{max r s w} S)
        (topology B A.obj A.property)
        (topology B T.obj T.property)).IsRightAdjoint]
    [∀ (T : B.Scheme) (V : AlgebraicGeometry.SmallEtale B T.obj T.property),
      HasWeakSheafify ((topology B T.obj T.property).over V)
        (ModuleCat.{max r s w} S)]
    (F : Sheaf (topology B X.obj X.property) (ModuleCat.{max r s w} S))
    (hF : AlgebraicGeometry.IsConstructibleModuleSheaf B X R
      ((CategoryTheory.restrictScalarsSheaf.{w} (topology B X.obj X.property) f).obj F)) :
    AlgebraicGeometry.IsConstructibleModuleSheaf B X S F :=
  AlgebraicGeometry.isConstructibleModuleSheaf_congr B S X
    (CategoryTheory.extendScalarsSheafRestrictScalarsSheafIso.{w} _ f hf F)
    (isConstructibleModuleSheaf_extendScalars.{u, w} B X R S f _ hF)

section StrictTower

variable {B : AlgebraicGeometry.BigEtaleSite.{u}} {X : B.Scheme} {ℓ : ℕ}
  [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
      (topology B S.obj S.property)
      (topology B T.obj T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : AlgebraicGeometry.SmallEtale B T.obj T.property),
    HasWeakSheafify ((topology B T.obj T.property).over V)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  [∀ n : ℕ, HasWeakSheafify (topology B X.obj X.property)
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  [AlgebraicGeometry.IsNoetherian X.obj] [Fact ℓ.Prime]

/-- The sections of level `n` of the ℓ-adic sheaf of a strict tower, read over `ℤ_ℓ`, are those of
`Hₙ`: the two `ℤ_ℓ`-module structures on a group killed by `ℓⁿ⁺¹` agree. -/
def strictTowerLevelRestrictScalarsHomApp (H : ℕᵒᵖ ⥤ EtaleModules.{u, 0} ℤ_[ℓ] X.obj)
    (hH : IsStrict H ℓ) (n : ℕ) (U : (AlgebraicGeometry.SmallEtale B X.obj X.property)ᵒᵖ) :
    ((CategoryTheory.restrictScalarsSheaf.{u + 1} (topology B X.obj X.property)
        (PadicInt.toZModPow (p := ℓ) (n + 1))).obj (strictTowerLevel H hH n)).obj.obj U ⟶
      ((etaleModulesToSmallEtale.{u, 0} B X ℤ_[ℓ]).obj (CategoryTheory.towerObj H n)).obj.obj U :=
  letI : Module ℤ_[ℓ] (((CategoryTheory.restrictScalarsSheaf.{u + 1} (topology B X.obj X.property)
      (PadicInt.toZModPow (p := ℓ) (n + 1))).obj (strictTowerLevel H hH n)).obj.obj U) :=
    ModuleCat.isModule _
  ModuleCat.ofHom (R := ℤ_[ℓ])
    (X := ((CategoryTheory.restrictScalarsSheaf.{u + 1} (topology B X.obj X.property)
        (PadicInt.toZModPow (p := ℓ) (n + 1))).obj (strictTowerLevel H hH n)).obj.obj U)
    (Y := ((etaleModulesToSmallEtale.{u, 0} B X ℤ_[ℓ]).obj (CategoryTheory.towerObj H n)).obj.obj U)
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun a x => by
        have hx : ℓ ^ (n + 1) • x = 0 :=
          padicForget_nsmul_eq_zero B X ℓ (hH.annihilated n) U x
        rw [RingHom.id_apply, padicInt_smul_eq_val_nsmul (n + 1) a x hx]
        exact (padicInt_smul_eq_val_nsmul (M := ((etaleModulesToSmallEtale.{u, 0} B X ℤ_[ℓ]).obj
          (CategoryTheory.towerObj H n)).obj.obj U) (n + 1) a x hx).symm }

/-- The inverse of `Stacks.EtaleCohomology.strictTowerLevelRestrictScalarsHomApp`. -/
def strictTowerLevelRestrictScalarsInvApp (H : ℕᵒᵖ ⥤ EtaleModules.{u, 0} ℤ_[ℓ] X.obj)
    (hH : IsStrict H ℓ) (n : ℕ) (U : (AlgebraicGeometry.SmallEtale B X.obj X.property)ᵒᵖ) :
    ((etaleModulesToSmallEtale.{u, 0} B X ℤ_[ℓ]).obj (CategoryTheory.towerObj H n)).obj.obj U ⟶
      ((CategoryTheory.restrictScalarsSheaf.{u + 1} (topology B X.obj X.property)
        (PadicInt.toZModPow (p := ℓ) (n + 1))).obj (strictTowerLevel H hH n)).obj.obj U :=
  letI : Module ℤ_[ℓ] (((CategoryTheory.restrictScalarsSheaf.{u + 1} (topology B X.obj X.property)
      (PadicInt.toZModPow (p := ℓ) (n + 1))).obj (strictTowerLevel H hH n)).obj.obj U) :=
    ModuleCat.isModule _
  ModuleCat.ofHom (R := ℤ_[ℓ])
    (X := ((etaleModulesToSmallEtale.{u, 0} B X ℤ_[ℓ]).obj (CategoryTheory.towerObj H n)).obj.obj U)
    (Y := ((CategoryTheory.restrictScalarsSheaf.{u + 1} (topology B X.obj X.property)
        (PadicInt.toZModPow (p := ℓ) (n + 1))).obj (strictTowerLevel H hH n)).obj.obj U)
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun a x => by
        have hx : ℓ ^ (n + 1) • x = 0 :=
          padicForget_nsmul_eq_zero B X ℓ (hH.annihilated n) U x
        rw [RingHom.id_apply, padicInt_smul_eq_val_nsmul (n + 1) a x hx]
        exact (padicInt_smul_eq_val_nsmul (M := ((CategoryTheory.restrictScalarsSheaf.{u + 1}
          (topology B X.obj X.property) (PadicInt.toZModPow (p := ℓ) (n + 1))).obj
            (strictTowerLevel H hH n)).obj.obj U) (n + 1) a x hx).symm }

/-- Level `n` of the ℓ-adic sheaf of a strict tower, read over `ℤ_ℓ`, is `Hₙ` on the small
étale site. -/
def strictTowerLevelRestrictScalarsIso (H : ℕᵒᵖ ⥤ EtaleModules.{u, 0} ℤ_[ℓ] X.obj)
    (hH : IsStrict H ℓ) (n : ℕ) :
    (CategoryTheory.restrictScalarsSheaf.{u + 1} (topology B X.obj X.property)
        (PadicInt.toZModPow (p := ℓ) (n + 1))).obj (strictTowerLevel H hH n) ≅
      (etaleModulesToSmallEtale.{u, 0} B X ℤ_[ℓ]).obj (CategoryTheory.towerObj H n) where
  hom := ⟨{ app U := strictTowerLevelRestrictScalarsHomApp H hH n U
            naturality _ _ _ := rfl }⟩
  inv := ⟨{ app U := strictTowerLevelRestrictScalarsInvApp H hH n U
            naturality _ _ _ := rfl }⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

attribute [local instance] hasWeakSheafify_over_moduleCat_ring
  isRightAdjoint_smallEtalePushforward_moduleCat_ring

omit [AlgebraicGeometry.IsNoetherian X.obj] in
/-- Descent of constructibility from `ℤ_ℓ` to `ℤ/ℓⁿ⁺¹ℤ`: a level `Hₙ` of a strict ℓ-adic
tower which is constructible as a sheaf of `ℤ_ℓ`-modules is constructible as a sheaf of
`ℤ/ℓⁿ⁺¹ℤ`-modules. -/
theorem isConstructibleModuleSheaf_strictTowerLevel (H : ℕᵒᵖ ⥤ EtaleModules.{u, 0} ℤ_[ℓ] X.obj)
    (hH : IsStrict H ℓ) (n : ℕ)
    (hc : IsBigSiteConstructibleEtaleModule.{u, 0} B X ℤ_[ℓ] (CategoryTheory.towerObj H n)) :
    AlgebraicGeometry.IsConstructibleModuleSheaf B X (ZMod (ℓ ^ (n + 1))) (strictTowerLevel H hH n) := by
  let := hasSheafify_moduleCat.{u, 0, 0} B X ℤ_[ℓ]
  exact isConstructibleModuleSheaf_of_restrictScalars.{u, u + 1} B X ℤ_[ℓ] (ZMod (ℓ ^ (n + 1)))
    (PadicInt.toZModPow (n + 1)) (ZMod.ringHom_surjective _) _
    (AlgebraicGeometry.isConstructibleModuleSheaf_congr B ℤ_[ℓ] X
      (strictTowerLevelRestrictScalarsIso H hH n).symm hc)

end StrictTower

end Stacks.EtaleCohomology
