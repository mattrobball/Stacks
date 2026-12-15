module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ModelBridges.Stalks
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleStalkSizeBoundedComparison
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.HenselianRings.SpecializationStalk
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.PullbackStalk.Specialization

/-!
# Specialization maps of étale sheaves in the two models

Let `s` be a geometric point of a scheme `S` and `t` a geometric point of the strict
henselization of `S` at `s`. The specialization map `sp : F_s ⟶ F_t` of Section 0GJ2 exists in
two forms: on stalks (Tag 040R) of presheaves on the small étale site of Tag 021B of a big étale
site containing `S` (`AlgebraicGeometry.specializationMapOnStalks`), and on stalks of abelian
sheaves on Mathlib's small étale site (`AlgebraicGeometry.smallEtaleSpecializationStalkAb`).
This file shows that the two agree under the identifications of stalks of
`AlgebraicGeometry.etaleStalkIsoSmallEtaleStalkAb` and
`Stacks.EtaleCohomology.etaleStalkForgetIsoSmallEtaleStalkAb`.

## Main results

* `AlgebraicGeometry.specializationMapOnStalks_comp_etaleStalkIsoSmallEtaleStalkAb_hom` — the
  two specialization maps of an abelian sheaf agree.
* `Stacks.EtaleCohomology.forget₂_map_specializationMapOnStalks_comp_etaleStalkForgetIso` — the
  same for the underlying abelian groups of the stalks of a sheaf of `Λ`-modules.
* `Stacks.EtaleCohomology.bijective_specializationMapOnStalks_of_isIso` — the specialization map
  of a sheaf of `Λ`-modules in the model of Tag 021B is bijective as soon as that of its
  underlying abelian sheaf on Mathlib's small étale site is invertible.

## Implementation notes

The statements for sheaves of `Λ`-modules are made with coefficients `ModuleCat.{u + 1} Λ`, `Λ` in
any universe: this is `EtaleModules.{u, r} Λ S` for `r = 0` and `r = u + 1`, and the abelian
stalks and specialization maps of Mathlib's small étale site live at `Ab.{u + 1}`.

Both specialization maps send the germ of a section over an étale neighbourhood `(U, u)` of `s`
to the germ of the same section over `U` at the lift of the specialized point obtained from the
unique morphism from the strict henselization to `(U, u)`. The two constructions of that
morphism, `AlgebraicGeometry.strictHenselizationEtaleFactor` and
`AlgebraicGeometry.strictHenselizationNeighborhoodLift`, agree by uniqueness.

## References

* [Stacks Project, Section 0GJ2](https://stacks.math.columbia.edu/tag/0GJ2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u r

namespace AlgebraicGeometry

variable (B : Stacks.AlgebraicGeometry.BigEtaleSite.{u}) {S : Scheme.{u}} (hS : B.Contains S) (s : Stacks.AlgebraicGeometry.GeometricPoint S)
  (t : Stacks.AlgebraicGeometry.GeometricPoint (Stacks.AlgebraicGeometry.strictHenselization B S hS s))

/-- **The two specialization maps of an abelian étale sheaf agree.** For an abelian sheaf `F`
on Mathlib's small étale site of `S`, the specialization map on stalks (Tag 040R) of its
restriction to the small étale site of Tag 021B is the specialization map on stalks of `F`, under
the identifications `AlgebraicGeometry.etaleStalkIsoSmallEtaleStalkAb` at `s` and at the
specialized point. -/
theorem _root_.Stacks.AlgebraicGeometry.specializationMapOnStalks_comp_etaleStalkIsoSmallEtaleStalkAb_hom
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    Stacks.AlgebraicGeometry.specializationMapOnStalks (Stacks.AlgebraicGeometry.GeometricSpecialization.ofPoint B S hS s t)
        (((Stacks.AlgebraicGeometry.SmallEtale.toEtaleSite B S hS).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
          (Stacks.AlgebraicGeometry.SmallEtale.topology B S hS) S.smallEtaleTopology).obj F).obj ≫
        (Stacks.AlgebraicGeometry.etaleStalkIsoSmallEtaleStalkAb B hS
          (Stacks.AlgebraicGeometry.GeometricSpecialization.ofPoint B S hS s t).target F).hom =
      (Stacks.AlgebraicGeometry.etaleStalkIsoSmallEtaleStalkAb B hS s F).hom ≫
        (Stacks.AlgebraicGeometry.smallEtaleSpecializationStalkAb B S hS s t).app F := by
  refine colimit.hom_ext fun e => ?_
  obtain ⟨@⟨U, x⟩⟩ := e
  let σ := Stacks.AlgebraicGeometry.GeometricSpecialization.ofPoint B S hS s t
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun k => k ≫ (Stacks.AlgebraicGeometry.etaleStalkIsoSmallEtaleStalkAb B hS σ.target F).hom)
    (Stacks.AlgebraicGeometry.ι_comp_specializationMapOnStalks σ _ ⟨x⟩)).trans ?_
  refine (Stacks.AlgebraicGeometry.ι_etaleStalkIsoSmallEtaleStalkAb_hom B hS σ.target F U
    ((Stacks.AlgebraicGeometry.specializationFiberHom σ).app U x)).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (fun k => k ≫ (Stacks.AlgebraicGeometry.smallEtaleSpecializationStalkAb B S hS s t).app F)
    (Stacks.AlgebraicGeometry.ι_etaleStalkIsoSmallEtaleStalkAb_hom B hS s F U x).symm)
  refine Eq.trans ?_ (Stacks.AlgebraicGeometry.smallEtaleSpecializationStalkAb_toPresheafFiber B S hS s t F _ _).symm
  have hfac : Stacks.AlgebraicGeometry.strictHenselizationEtaleFactor B S hS s U x =
      Stacks.AlgebraicGeometry.strictHenselizationNeighborhoodLift B S hS s ((Stacks.AlgebraicGeometry.SmallEtale.toEtaleSite B S hS).obj U)
        (Over.homMk x.val x.property) :=
    Stacks.AlgebraicGeometry.strictHenselizationNeighborhoodLift_eq B S hS s ((Stacks.AlgebraicGeometry.SmallEtale.toEtaleSite B S hS).obj U)
      (Over.homMk x.val x.property) _ (Stacks.AlgebraicGeometry.strictHenselizationEtaleFactor_comp B S hS s U x)
      (Stacks.AlgebraicGeometry.geometricPointToStrictHenselization_comp_strictHenselizationEtaleFactor B S hS s U x)
  exact congrArg (fun w => (Scheme.pointSmallEtale (t.hom ≫
    Stacks.AlgebraicGeometry.strictHenselizationToBase B S hS s)).toPresheafFiber ((Stacks.AlgebraicGeometry.SmallEtale.toEtaleSite B S hS).obj U)
      w F.obj) (Over.OverMorphism.ext (congrArg (fun r => t.hom ≫ r) hfac))

end AlgebraicGeometry

open AlgebraicGeometry

namespace Stacks.EtaleCohomology

attribute [local instance] moduleCat_hasLimitsOfSize

variable (Λ : Type r) [Ring Λ] (B : AlgebraicGeometry.BigEtaleSite.{u}) {S : Scheme.{u}} (hS : B.Contains S)
  (s : AlgebraicGeometry.GeometricPoint S) (t : AlgebraicGeometry.GeometricPoint (AlgebraicGeometry.strictHenselization B S hS s))

/-- **The two specialization maps of a sheaf of `Λ`-modules agree on underlying abelian
groups.** For a sheaf `M` of `Λ`-modules on Mathlib's small étale site of `S`, the
specialization map on stalks (Tag 040R) of its transport to the small étale site of Tag 021B,
read on underlying abelian groups, is the specialization map on stalks of the underlying abelian
sheaf of `M`, under the identifications
`Stacks.EtaleCohomology.etaleStalkForgetIsoSmallEtaleStalkAb`
at `s` and at the specialized point. -/
theorem forget₂_map_specializationMapOnStalks_comp_etaleStalkForgetIso
    (M : Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).map
        (AlgebraicGeometry.specializationMapOnStalks (AlgebraicGeometry.GeometricSpecialization.ofPoint B S hS s t)
          ((AlgebraicGeometry.SmallEtale.sheafEquiv B S hS (ModuleCat.{u + 1} Λ)).inverse.obj M).obj) ≫
        (etaleStalkForgetIsoSmallEtaleStalkAb Λ B hS
          (AlgebraicGeometry.GeometricSpecialization.ofPoint B S hS s t).target M).hom =
      (etaleStalkForgetIsoSmallEtaleStalkAb Λ B hS s M).hom ≫
        (AlgebraicGeometry.smallEtaleSpecializationStalkAb B S hS s t).app
          ((sheafCompose S.smallEtaleTopology
            (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).obj M) := by
  let σ := AlgebraicGeometry.GeometricSpecialization.ofPoint B S hS s t
  let P := ((AlgebraicGeometry.SmallEtale.sheafEquiv B S hS (ModuleCat.{u + 1} Λ)).inverse.obj M).obj
  let Φ := forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}
  let M' := (sheafCompose S.smallEtaleTopology Φ).obj M
  refine (isColimitOfPreserves Φ (colimit.isColimit
    ((Functor.Elements.π (AlgebraicGeometry.geometricPointFiber B S hS s)).op ⋙ P))).hom_ext fun e => ?_
  obtain ⟨@⟨U, x⟩⟩ := e
  change Φ.map (colimit.ι _ _) ≫ _ = Φ.map (colimit.ι _ _) ≫ _
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun k => k ≫ (etaleStalkForgetIsoSmallEtaleStalkAb Λ B hS σ.target M).hom)
    ((Φ.map_comp _ _).symm.trans (congrArg Φ.map
      (AlgebraicGeometry.ι_comp_specializationMapOnStalks σ P ⟨x⟩)))).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun k => k ≫ (AlgebraicGeometry.etaleStalkIsoSmallEtaleStalkAb B hS σ.target M').hom)
    (ι_preservesColimitIso_hom Φ
      ((Functor.Elements.π (AlgebraicGeometry.geometricPointFiber B S hS σ.target)).op ⋙ P)
      (op ((NatTrans.mapElements (AlgebraicGeometry.specializationFiberHom σ)).obj ⟨x⟩)))).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (fun k => k ≫ (AlgebraicGeometry.smallEtaleSpecializationStalkAb B S hS s t).app M')
    ((Category.assoc _ _ _).symm.trans (congrArg (fun k => k ≫
      (AlgebraicGeometry.etaleStalkIsoSmallEtaleStalkAb B hS s M').hom)
      (ι_preservesColimitIso_hom Φ
        ((Functor.Elements.π (AlgebraicGeometry.geometricPointFiber B S hS s)).op ⋙ P) (op ⟨x⟩)))).symm)
  have h := congrArg (fun k => colimit.ι ((Functor.Elements.π
    (AlgebraicGeometry.geometricPointFiber B S hS s)).op ⋙
      (((AlgebraicGeometry.SmallEtale.toEtaleSite B S hS).sheafPushforwardContinuous
      AddCommGrpCat.{u + 1} (AlgebraicGeometry.SmallEtale.topology B S hS) S.smallEtaleTopology).obj M').obj)
      (op ⟨x⟩) ≫ k)
    (AlgebraicGeometry.specializationMapOnStalks_comp_etaleStalkIsoSmallEtaleStalkAb_hom B hS s t M')
  refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans (h.trans (Category.assoc _ _ _).symm))
  refine Eq.trans ?_ (congrArg (fun k => k ≫ (AlgebraicGeometry.etaleStalkIsoSmallEtaleStalkAb B hS σ.target M').hom)
    (AlgebraicGeometry.ι_comp_specializationMapOnStalks σ _ ⟨x⟩).symm)
  rfl

/-- The specialization map of the transport of `M` at the geometric specialization attached to
a geometric point `t` of the strict henselization is bijective as soon as the abelian one at `t`
is invertible. -/
private theorem bijective_specializationMapOnStalks_ofPoint_of_isIso
    (M : Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ))
    (h : IsIso ((AlgebraicGeometry.smallEtaleSpecializationStalkAb B S hS s t).app
      ((sheafCompose S.smallEtaleTopology
        (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).obj M))) :
    Function.Bijective (AlgebraicGeometry.specializationMapOnStalks (AlgebraicGeometry.GeometricSpecialization.ofPoint B S hS s t)
      ((AlgebraicGeometry.SmallEtale.sheafEquiv B S hS (ModuleCat.{u + 1} Λ)).inverse.obj M).obj) := by
  let f := AlgebraicGeometry.specializationMapOnStalks (AlgebraicGeometry.GeometricSpecialization.ofPoint B S hS s t)
    ((AlgebraicGeometry.SmallEtale.sheafEquiv B S hS (ModuleCat.{u + 1} Λ)).inverse.obj M).obj
  have h₁ : IsIso ((forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).map f ≫
      (etaleStalkForgetIsoSmallEtaleStalkAb Λ B hS
        (AlgebraicGeometry.GeometricSpecialization.ofPoint B S hS s t).target M).hom) :=
    (congrArg IsIso (forget₂_map_specializationMapOnStalks_comp_etaleStalkForgetIso
      Λ B hS s t M)).mpr (IsIso.comp_isIso' inferInstance h)
  have h₂ : IsIso ((forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).map f) :=
    IsIso.of_isIso_comp_right _
      (etaleStalkForgetIsoSmallEtaleStalkAb Λ B hS
        (AlgebraicGeometry.GeometricSpecialization.ofPoint B S hS s t).target M).hom
  have := isIso_of_reflects_iso f (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})
  exact ConcreteCategory.bijective_of_isIso f

/-- The specialization map at a geometric specialization whose image in `S` is given
separately, reduced to the case of `Stacks.EtaleCohomology.GeometricSpecialization.ofPoint`. -/
private theorem bijective_specializationMapOnStalks_mk_of_isIso
    (M : Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ))
    (k : Type u) [Field k] [IsAlgClosed k]
    (lift : Spec (.of k) ⟶ AlgebraicGeometry.strictHenselization B S hS s) (hom : Spec (.of k) ⟶ S)
    (hlift : lift ≫ AlgebraicGeometry.strictHenselizationToBase B S hS s = hom)
    (h : IsIso ((AlgebraicGeometry.smallEtaleSpecializationStalkAb B S hS s ⟨k, lift⟩).app
      ((sheafCompose S.smallEtaleTopology
        (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).obj M))) :
    Function.Bijective (AlgebraicGeometry.specializationMapOnStalks
      (⟨⟨k, hom⟩, lift, hlift⟩ : AlgebraicGeometry.GeometricSpecialization B S hS s)
      ((AlgebraicGeometry.SmallEtale.sheafEquiv B S hS (ModuleCat.{u + 1} Λ)).inverse.obj M).obj) := by
  subst hlift
  exact bijective_specializationMapOnStalks_ofPoint_of_isIso Λ B hS s ⟨k, lift⟩ M h

/-- **Bijectivity of a specialization map in the model of Tag 021B from the abelian one.** If
the specialization map on stalks of the underlying abelian sheaf of a sheaf `M` of `Λ`-modules
on Mathlib's small étale site is invertible, then the specialization map on stalks (Tag 040R) of
the transport of `M` to the small étale site of Tag 021B is bijective. -/
theorem bijective_specializationMapOnStalks_of_isIso
    (M : Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ))
    (σ : AlgebraicGeometry.GeometricSpecialization B S hS s)
    (h : IsIso ((AlgebraicGeometry.smallEtaleSpecializationStalkAb B S hS s σ.point).app
      ((sheafCompose S.smallEtaleTopology
        (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).obj M))) :
    Function.Bijective
      (AlgebraicGeometry.specializationMapOnStalks σ
        ((AlgebraicGeometry.SmallEtale.sheafEquiv B S hS (ModuleCat.{u + 1} Λ)).inverse.obj M).obj) := by
  cases σ with
  | mk target lift hlift =>
    cases target with
    | mk k hom =>
      exact bijective_specializationMapOnStalks_mk_of_isIso Λ B hS s M k lift hom hlift h

end Stacks.EtaleCohomology

end
