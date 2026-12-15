module

public import StacksFrontier.AlgebraicGeometry.Spaces.ConormalAlgebraDegreeZero
public import StacksFrontier.AlgebraicGeometry.Spaces.GlobalSectionsSquareComparison
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Modules.GlobalSectionsRingHomSections
public import StacksFrontier.AlgebraicGeometry.Spaces.ProperGlobalSections.FormalFunctions

/-!
# The infinitesimal thickenings of an algebraic space over `Spec A`

For an algebraic space `X` over `Spec A` and an ideal `I ⊆ A`, the quotient
`𝒪_X / (I 𝒪_X)ⁿ⁺¹` is the direct image of the structure sheaf of a closed subspace of `X`, and its
global sections are the global functions of that closed subspace.
-/

attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_hasWeakSheafify
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

open Stacks.SheafOfModules.Tensor (ringSheaf)
open Stacks.Cohomology.SiteModules
open Stacks.Sheaves.RingedToposModules (fSharpSet pushforwardModules)
open _root_.Stacks.CategoryTheory.Sheaf (terminalHomEquivSections)

section StructureProjection

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) (Z : Stacks.AlgebraicGeometry.Space.ClosedSubspaces B S hS X.obj)

/-- **Global sections of the structure projection of a closed subspace are restriction of
functions**: the structure projection `𝒪_X ⟶ i_*𝒪_Z` on global sections, followed by the
identification `Γ(X, i_*𝒪_Z) = Γ(Z, 𝒪_Z)` of Stacks 0732, is the ring map
`Γ(X, 𝒪_X) ⟶ Γ(Z, 𝒪_Z)` induced by the inclusion. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.globalSectionsPushforwardIsoSite_hom_structureProjection
    (s : (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).sections) :
    (((Stacks.AlgebraicGeometry.Space.globalSectionsPushforwardIsoSite B S hS (Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS X Z)).hom.app
        (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS ⟨Z.val.toFunctor, Z.property.1⟩))).hom
      (SheafOfModules.sectionsMap (Stacks.AlgebraicGeometry.Space.structureProjection B S hS X Z) s)).val =
      (Stacks.AlgebraicGeometry.Space.globalSectionsRingHomSite B S hS (Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS X Z)
          ⟨s.val, s.property⟩).val := by
  refine (congrArg Subtype.val (Stacks.AlgebraicGeometry.Space.globalSectionsPushforwardIsoSite_hom_app_apply
    (Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS X Z) (SheafOfModules.unit _)
    (SheafOfModules.sectionsMap (Stacks.AlgebraicGeometry.Space.structureProjection B S hS X Z) s))).trans ?_
  have key : (terminalHomEquivSections _).symm
        (Stacks.AlgebraicGeometry.Space.modulePushforwardSectionsEquivToposPushforward (Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS X Z)
          (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS ⟨Z.val.toFunctor, Z.property.1⟩))
          (SheafOfModules.sectionsMap (Stacks.AlgebraicGeometry.Space.structureProjection B S hS X Z) s)) =
      Stacks.CategoryTheory.Sheaf.ringSectionHom
          (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS X).O)
          ⟨s.val, s.property⟩ ≫
        fSharpSet (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B S hS (Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS X Z)) := by
    refine Stacks.CategoryTheory.Sheaf.hom_ext_sections fun V p => ?_
    exact (congrArg (fun φ => (Stacks.CategoryTheory.Sheaf.sectionsFunctor _ V).map
      (Stacks.CategoryTheory.Sheaf.ringSectionHom
        (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS X).O)
        ⟨s.val, s.property⟩ ≫ φ) p)
      (Stacks.AlgebraicGeometry.Space.fSharpSet_smallEtaleRingedToposModulesHom B S hS (Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS X Z))).symm
  have h := ringSectionHom_globalSectionsRingHom
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B S hS (Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS X Z)) ⟨s.val, s.property⟩
  refine (congrArg (fun φ => (terminalHomEquivSections _
    ((Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B S hS
        (Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS X Z)).toToposHom.pushforwardTerminalHomEquiv
      _ φ)).val) key).trans ?_
  change (terminalHomEquivSections (Stacks.CategoryTheory.Sheaf.ringSheaf (Stacks.SheafOfModules.Tensor.ringSheaf
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS ⟨Z.val.toFunctor, Z.property.1⟩).O))
    ((Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B S hS
        (Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS X Z)).toToposHom.pushforwardTerminalHomEquiv
      (Stacks.CategoryTheory.Sheaf.ringSheaf (Stacks.SheafOfModules.Tensor.ringSheaf
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS ⟨Z.val.toFunctor, Z.property.1⟩).O))
      (Stacks.CategoryTheory.Sheaf.ringSectionHom
          (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS X).O)
          ⟨s.val, s.property⟩ ≫
        fSharpSet (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B S hS (Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS X Z))))).val =
      (globalSectionsRingHom (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B S hS (Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS X Z))
        ⟨s.val, s.property⟩).val
  exact (congrArg (fun φ => (terminalHomEquivSections (Stacks.CategoryTheory.Sheaf.ringSheaf
    (Stacks.SheafOfModules.Tensor.ringSheaf
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS ⟨Z.val.toFunctor, Z.property.1⟩).O))
    φ).val) h).symm

/-- **The structure projection `𝒪_X ⟶ i_*𝒪_Z` of a closed subspace is the canonical morphism
`1 ⟶ i_*1` of the morphism of small étale ringed topoi**, read through the comparison of the two
spellings of the direct image. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.pushforwardUnitSection_comp_modulePushforwardIso_hom :
    pushforwardUnitSection (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B S hS (Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS X Z)) ≫
        (Stacks.AlgebraicGeometry.Space.modulePushforwardIso B S hS (Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS X Z)).hom.app
          (SheafOfModules.unit (Stacks.SheafOfModules.Tensor.ringSheaf
            (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS ⟨Z.val.toFunctor, Z.property.1⟩).O)) =
      Stacks.AlgebraicGeometry.Space.structureProjection B S hS X Z := by
  have h := moduleSheafFunctor_map_pushforwardUnitSection
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B S hS (Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS X Z))
  have h2 := Stacks.AlgebraicGeometry.Space.fSharpSet_smallEtaleRingedToposModulesHom B S hS (Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS X Z)
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ?_)
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  refine (Stacks.AlgebraicGeometry.Space.modulePushforwardIso_hom_app_val_app B S hS (Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS X Z)
    (SheafOfModules.unit (Stacks.SheafOfModules.Tensor.ringSheaf
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS ⟨Z.val.toFunctor, Z.property.1⟩).O)) U
    ((pushforwardUnitSection (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B S hS
      (Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS X Z))).val.app U x)).trans ?_
  exact (congrArg (fun φ => φ.hom.app U x) h).trans (congrArg (fun φ => φ.hom.app U x) h2)

end StructureProjection

end AlgebraicGeometry.Space

namespace Stacks.Cohomology.SiteModules

open Stacks.Sheaves.RingedToposModules (pushforwardModules)
open Stacks.SheafOfModules.Tensor (ringSheaf)

universe w w' w'' v v' v'' u₁ u' u''

section TransitionComparison

variable {X : AlgebraicGeometry.RingedSite.{u₁, v, w}}
    {Y : AlgebraicGeometry.RingedSite.{u', v', w'}}
    {Z : AlgebraicGeometry.RingedSite.{u'', v'', w''}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [Z.J.HasSheafCompose (forget₂ CommRingCat.{w''} RingCat.{w''})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [Z.J.HasSheafCompose (forget RingCat.{w''})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [Z.J.HasSheafCompose (forget AddCommGrpCat.{w''})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
  (φ : Stacks.Sheaves.RingedToposModules.RingedToposHom X Y)
  (ψ : Stacks.Sheaves.RingedToposModules.RingedToposHom Y Z)
  (χ : Stacks.Sheaves.RingedToposModules.RingedToposHom X Z)
  (τ₀ : φ.toToposHom.pushforward ⋙ ψ.toToposHom.pushforward ⟶ χ.toToposHom.pushforward)
  (τ : pushforwardModules φ ⋙ pushforwardModules ψ ⟶ pushforwardModules χ)
  (hτ : ∀ N : SheafOfModules.{w} (ringSheaf X.O),
    (CategoryTheory.Sheaf.moduleSheafFunctor (ringSheaf Z.O)).map (τ.app N) =
      τ₀.app (CategoryTheory.Sheaf.moduleSheaf (ringSheaf X.O) N))

include hτ

/-- **A map `ψ_*1 ⟶ χ_*1` under the canonical morphisms from `1` is restriction along `φ` on
global sections**, for `χ` presented as the composite of `φ` and `ψ` and the canonical morphism of
`ψ` an epimorphism. -/
theorem globalSectionsPushforwardEquiv_comp_eq_globalSectionsRingHom
    (t : (pushforwardModules ψ).obj (SheafOfModules.unit (ringSheaf Y.O)) ⟶
      (pushforwardModules χ).obj (SheafOfModules.unit (ringSheaf X.O)))
    [hψ : Epi (pushforwardUnitSection ψ)]
    (ht : pushforwardUnitSection ψ ≫ t = pushforwardUnitSection χ)
    (b : SheafOfModules.unit (ringSheaf Z.O) ⟶
      (pushforwardModules ψ).obj (SheafOfModules.unit (ringSheaf Y.O))) :
    (globalSectionsPushforwardEquiv χ _ (SheafOfModules.unitHomEquiv _ (b ≫ t))).val =
      (globalSectionsRingHom φ
        ⟨(globalSectionsPushforwardEquiv ψ _ (SheafOfModules.unitHomEquiv _ b)).val,
          (globalSectionsPushforwardEquiv ψ _
              (SheafOfModules.unitHomEquiv _ b)).property⟩).val := by
  have htt : t = (pushforwardModules ψ).map (pushforwardUnitSection φ) ≫
      τ.app (SheafOfModules.unit (ringSheaf X.O)) :=
    (cancel_epi (pushforwardUnitSection ψ)).1
      (ht.trans (pushforwardUnitSection_natTrans φ ψ χ τ₀ τ hτ).symm)
  subst htt
  rw [globalSectionsPushforwardEquiv_apply, globalSectionsPushforwardEquiv_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, ← Category.assoc,
    pushforwardUnitHomEquiv_natTrans φ ψ χ τ₀ τ hτ, pushforwardUnitHomEquiv_comp,
    ← unitEnd_unitEndSection (ringSheaf Y.O) (pushforwardUnitHomEquiv ψ _ b),
    ← pushforwardUnitEndMap_eq, ← unitEnd_globalSectionsRingHom]
  funext U
  exact (one_mul (M := (ringSheaf X.O).obj.obj U) _).trans
    (congrArg (fun a => (globalSectionsRingHom φ a).val U)
      (Subtype.ext (funext fun V => (one_mul (M := (ringSheaf Y.O).obj.obj V) _).symm)))

/-- **Transitions between direct images of unit modules are restriction along `φ`.** Let
`q : Q' ⟶ Q` be compatible with morphisms `p' : 1 ⟶ Q'` (an epimorphism) and `p : 1 ⟶ Q` which are
identified with the canonical morphisms `1 ⟶ ψ_*1` and `1 ⟶ χ_*1`. On global sections `q` is
restriction along `φ`. -/
theorem globalSectionsPushforwardEquiv_transition
    {Q Q' : SheafOfModules.{w''} (ringSheaf Z.O)} (p' : SheafOfModules.unit (ringSheaf Z.O) ⟶ Q')
    (p : SheafOfModules.unit (ringSheaf Z.O) ⟶ Q) (q : Q' ⟶ Q) (hq : p' ≫ q = p)
    [hψ : Epi (pushforwardUnitSection ψ)]
    (c' : Q' ≅ (pushforwardModules ψ).obj (SheafOfModules.unit (ringSheaf Y.O)))
    (c : Q ≅ (pushforwardModules χ).obj (SheafOfModules.unit (ringSheaf X.O)))
    (hc' : p' ≫ c'.hom = pushforwardUnitSection ψ) (hc : p ≫ c.hom = pushforwardUnitSection χ)
    (b : SheafOfModules.unit (ringSheaf Z.O) ⟶ Q') :
    (globalSectionsPushforwardEquiv χ _ (SheafOfModules.unitHomEquiv _ (b ≫ q ≫ c.hom))).val =
      (globalSectionsRingHom φ
        ⟨(globalSectionsPushforwardEquiv ψ _ (SheafOfModules.unitHomEquiv _ (b ≫ c'.hom))).val,
          (globalSectionsPushforwardEquiv ψ _
            (SheafOfModules.unitHomEquiv _ (b ≫ c'.hom))).property⟩).val := by
  have ht : pushforwardUnitSection ψ ≫ c'.inv ≫ q ≫ c.hom = pushforwardUnitSection χ := by
    rw [← hc', Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hq, hc]
  have key := globalSectionsPushforwardEquiv_comp_eq_globalSectionsRingHom φ ψ χ τ₀ τ hτ
    (c'.inv ≫ q ≫ c.hom) ht (b ≫ c'.hom)
  rwa [Category.assoc, Iso.hom_inv_id_assoc] at key

end TransitionComparison

end Stacks.Cohomology.SiteModules

namespace AlgebraicGeometry.Space

open Stacks.Cohomology.SiteModules
open Stacks.Sheaves.RingedToposModules (fSharpSet pushforwardModules)

section TransitionsSpaces

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The unit module of the small étale ringed topos of an algebraic space. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.toposUnit (Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) :=
  SheafOfModules.unit (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y).O)

/-- The identification of global sections of a direct image, on a section given by a morphism out
of the free module of rank one, is the comparison of Stacks 0732 for the morphism of ringed topoi.
-/
theorem _root_.Stacks.AlgebraicGeometry.Space.globalSectionsPushforwardIsoSite_hom_unitHomEquiv {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}
    (f : Y ⟶
        X) (N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS Y.obj Y.property) (Q : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property)
    (c : SheafOfModules.unit _ ⟶ Q) (d : Q ⟶ (Stacks.AlgebraicGeometry.Space.modulePushforward B S hS f).obj N) :
    ((Stacks.AlgebraicGeometry.Space.globalSectionsPushforwardIsoSite B S hS f).hom.app N).hom
        (SheafOfModules.sectionsMap d (SheafOfModules.unitHomEquiv Q c)) =
      globalSectionsPushforwardEquiv (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B S hS f) N
        (SheafOfModules.unitHomEquiv _ (c ≫ d ≫ (Stacks.AlgebraicGeometry.Space.modulePushforwardIso B S hS f).inv.app N)) :=
  rfl

/-- A bookkeeping identity in a category: moving an isomorphism across an equation. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.comp_comp_eq_of_comp_eq {C : Type*} [Category C] {a q m n : C} (p : a ⟶ q) (c : q ⟶ m)
    (P : a ⟶ n) (e : n ⟶ m) (einv : m ⟶ n) (he : e ≫ einv = 𝟙 _) (h : p ≫ c = P ≫ e) :
    p ≫ c ≫ einv = P := by
  rw [← Category.assoc, h, Category.assoc, he, Category.comp_id]

/-- A bookkeeping identity in a category: cancelling two isomorphisms inside a composite. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.comp_cancel_two_isos {C : Type*} [Category C] {a q' _q m' m n' n : C} (b : a ⟶ q')
    (c' : q' ⟶ m') (c'inv : m' ⟶ q') (hc' : c' ≫ c'inv = 𝟙 _) (e' : m' ⟶ n') (e'inv : n' ⟶ m')
    (he' : e' ≫ e'inv = 𝟙 _) (x : q' ⟶ m) (y : m ⟶ n) :
    (b ≫ c' ≫ e') ≫ e'inv ≫ c'inv ≫ x ≫ y = b ≫ x ≫ y := by
  simp only [Category.assoc, reassoc_of% he', reassoc_of% hc']

/-- A bookkeeping identity in a category: the transition condition, from its factors. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.comp_transition_eq {C : Type*} [Category C] {a q' q m' m n' n : C} (P' : a ⟶ n')
    (P : a ⟶ n) (p' : a ⟶ q') (p : a ⟶ q) (qq : q' ⟶ q) (hq : p' ≫ qq = p)
    (c' : q' ⟶ m') (c'inv : m' ⟶ q') (hc'i : c' ≫ c'inv = 𝟙 _) (c : q ⟶ m)
    (e' : n' ⟶ m') (e'inv : m' ⟶ n') (_he'i : e'inv ≫ e' = 𝟙 _) (e : n ⟶ m) (einv : m ⟶ n)
    (hei : e ≫ einv = 𝟙 _)
    (hc' : p' ≫ c' = P' ≫ e') (hc : p ≫ c = P ≫ e) :
    P' ≫ e' ≫ c'inv ≫ qq ≫ c ≫ einv = P := by
  rw [← reassoc_of% hc', reassoc_of% hc'i, reassoc_of% hq, reassoc_of% hc, hei, Category.comp_id]

end TransitionsSpaces

section Thickening

variable (A : Type u) [CommRing A] {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {hA : B.Contains (Spec (.of A))}
  (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B (Spec (.of A)) hA) (I : Ideal A)

/-- The ideal `(I · 𝒪_X)ⁿ⁺¹` of `𝒪_X`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.thickeningIdeal (n : ℕ) :
    (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B (Spec (.of A)) hA X)).Submodule :=
  Stacks.AlgebraicGeometry.Space.idealPowerMultiple B (Spec (.of A)) hA X.obj X.property (Stacks.AlgebraicGeometry.Space.baseIdealSheaf A X I) (n + 1)
    (SheafOfModules.unit _)

/-- The ideal `(I · 𝒪_X)ⁿ⁺¹` is quasi-coherent. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_thickeningIdeal (n : ℕ) :
    (Stacks.SheafOfModules.IsQuasicoherentOnSite (Stacks.AlgebraicGeometry.Space.thickeningIdeal A X I n).toSheafOfModules) :=
  Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_idealPowerMultiple B (Spec
      (.of A)) hA X.obj X.property _ (SheafOfModules.unit _)
    inferInstance
    (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_baseIdealSheaf A X I) (n + 1)

/-- **The `n`-th infinitesimal thickening** `X ×_{Spec A} Spec(A/Iⁿ⁺¹)`, as the closed subspace of
`X` cut out by `(I · 𝒪_X)ⁿ⁺¹` (Stacks 03MB). -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.thickening (n : ℕ) : Stacks.AlgebraicGeometry.Space.ClosedSubspaces B (Spec (.of A)) hA X.obj :=
  (Stacks.AlgebraicGeometry.Space.exists_definingIdealSheaf_eq_of_isQuasicoherentOnSite B (Spec (.of A)) hA X _
    (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_thickeningIdeal A X I n)).choose

/-- The defining ideal of the `n`-th thickening is `(I · 𝒪_X)ⁿ⁺¹`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.definingIdealSheaf_thickening (n : ℕ) :
    Stacks.AlgebraicGeometry.Space.definingIdealSheaf B (Spec (.of A)) hA X (Stacks.AlgebraicGeometry.Space.thickening A X I n) = Stacks.AlgebraicGeometry.Space.thickeningIdeal A X I n :=
  (Stacks.AlgebraicGeometry.Space.exists_definingIdealSheaf_eq_of_isQuasicoherentOnSite B (Spec (.of A)) hA X _
    (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_thickeningIdeal A X I n)).choose_spec

/-- For `m ≤ n`, the `m`-th thickening is contained in the `n`-th. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.thickening_le {m n : ℕ} (h : m ≤ n) : (Stacks.AlgebraicGeometry.Space.thickening A X I m).val ≤ (Stacks.AlgebraicGeometry.Space.thickening A X I n).val :=
  Stacks.AlgebraicGeometry.Space.le_of_forall_definingIdealAt_le B (Spec (.of A)) hA X _ _ fun U _ => by
    rw [← Stacks.AlgebraicGeometry.Space.definingIdealSheaf_obj, ← Stacks.AlgebraicGeometry.Space.definingIdealSheaf_obj, Stacks.AlgebraicGeometry.Space.definingIdealSheaf_thickening,
      Stacks.AlgebraicGeometry.Space.definingIdealSheaf_thickening]
    exact Stacks.AlgebraicGeometry.Space.idealPowerMultiple_antitone B (Spec (.of A)) hA X.obj X.property _ (Nat.succ_le_succ
        h) _ (op U)

/-- The cokernel of the inclusion of an ideal equal to the defining ideal of a closed subspace is
the direct image of the structure sheaf of the subspace. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.cokernelIsoOfDefiningIdealSheafEq {Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B (Spec (.of A)) hA}
    (Z : Stacks.AlgebraicGeometry.Space.ClosedSubspaces B (Spec (.of A)) hA Y.obj)
    (N : (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B (Spec (.of A)) hA Y)).Submodule)
    (h : Stacks.AlgebraicGeometry.Space.definingIdealSheaf B (Spec (.of A)) hA Y Z = N) :
    cokernel (C := Stacks.AlgebraicGeometry.Space.Modules.{u, u} B (Spec (.of A)) hA Y.obj Y.property) N.ι ≅
      Stacks.AlgebraicGeometry.Space.pushforwardStructureSheaf B (Spec (.of A)) hA Y Z := by
  subst h
  exact Stacks.AlgebraicGeometry.Space.conormalAlgebraDegreeZeroIso B (Spec (.of A)) hA Y Z

/-- The quotient map onto the cokernel, followed by `cokernelIsoOfDefiningIdealSheafEq`, is the
structure projection of the closed subspace. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.π_comp_cokernelIsoOfDefiningIdealSheafEq_hom {Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B (Spec (.of A)) hA}
    (Z : Stacks.AlgebraicGeometry.Space.ClosedSubspaces B (Spec (.of A)) hA Y.obj)
    (N : (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B (Spec (.of A)) hA Y)).Submodule)
    (h : Stacks.AlgebraicGeometry.Space.definingIdealSheaf B (Spec (.of A)) hA Y Z = N) :
    cokernel.π (C := Stacks.AlgebraicGeometry.Space.Modules.{u, u} B (Spec (.of A)) hA Y.obj Y.property) N.ι ≫
        (Stacks.AlgebraicGeometry.Space.cokernelIsoOfDefiningIdealSheafEq A Z N h).hom =
      Stacks.AlgebraicGeometry.Space.structureProjection B (Spec (.of A)) hA Y Z := by
  subst h
  exact Stacks.AlgebraicGeometry.Space.cokernel_π_comp_conormalAlgebraDegreeZeroIso_hom B (Spec (.of A)) hA Y Z

/-- A map out of `𝒪_Y` that composes with `c` to the structure projection of a closed subspace is,
after `c` and the inverse of the direct image comparison, the canonical morphism `1 ⟶ i_*1`. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.comp_comp_inv_app_eq_pushforwardUnitSection
    {Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B (Spec (.of A)) hA}
    (Z : Stacks.AlgebraicGeometry.Space.ClosedSubspaces B (Spec (.of A)) hA
        Y.obj) {Q : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B (Spec (.of A)) hA Y.obj Y.property}
    (p : SheafOfModules.unit _ ⟶ Q) (c : Q ⟶ Stacks.AlgebraicGeometry.Space.pushforwardStructureSheaf B (Spec (.of A)) hA Y Z)
    (hc : p ≫ c = Stacks.AlgebraicGeometry.Space.structureProjection B (Spec (.of A)) hA Y Z) :
    p ≫ c ≫ (Stacks.AlgebraicGeometry.Space.modulePushforwardIso B (Spec (.of A)) hA
      (Stacks.AlgebraicGeometry.Space.subspaceInclusion B (Spec (.of A)) hA Y Z)).inv.app
      (Stacks.AlgebraicGeometry.Space.toposUnit B (Spec (.of A)) hA ⟨Z.val.toFunctor, Z.property.1⟩) =
      pushforwardUnitSection (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B (Spec (.of A)) hA
        (Stacks.AlgebraicGeometry.Space.subspaceInclusion B (Spec (.of A)) hA Y Z)) :=
  Stacks.AlgebraicGeometry.Space.comp_comp_eq_of_comp_eq _ _ _ _ _
    (Iso.hom_inv_id_app (Stacks.AlgebraicGeometry.Space.modulePushforwardIso B (Spec (.of A)) hA
      (Stacks.AlgebraicGeometry.Space.subspaceInclusion B (Spec (.of A)) hA Y Z))
      (Stacks.AlgebraicGeometry.Space.toposUnit B (Spec (.of A)) hA ⟨Z.val.toFunctor, Z.property.1⟩))
    (hc.trans (Stacks.AlgebraicGeometry.Space.pushforwardUnitSection_comp_modulePushforwardIso_hom B (Spec (.of A)) hA Y Z).symm)

/-- The quotient map onto `𝒪_X / 𝓘_Z`, followed by the identification with the direct image at the
topos spelling, is the canonical morphism `1 ⟶ i_*1`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.π_comp_cokernelIsoOfDefiningIdealSheafEq_hom_comp_inv
    {Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B (Spec (.of A)) hA}
    (Z : Stacks.AlgebraicGeometry.Space.ClosedSubspaces B (Spec (.of A)) hA Y.obj)
    (N : (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B (Spec (.of A)) hA Y)).Submodule)
    (h : Stacks.AlgebraicGeometry.Space.definingIdealSheaf B (Spec (.of A)) hA Y Z = N) :
    cokernel.π (C := Stacks.AlgebraicGeometry.Space.Modules.{u, u} B (Spec (.of A)) hA Y.obj Y.property) N.ι ≫
        (Stacks.AlgebraicGeometry.Space.cokernelIsoOfDefiningIdealSheafEq A Z N h).hom ≫
          (Stacks.AlgebraicGeometry.Space.modulePushforwardIso B (Spec (.of A)) hA
            (Stacks.AlgebraicGeometry.Space.subspaceInclusion B (Spec (.of A)) hA Y Z)).inv.app
            (Stacks.AlgebraicGeometry.Space.toposUnit B (Spec (.of A)) hA ⟨Z.val.toFunctor, Z.property.1⟩) =
      pushforwardUnitSection (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B (Spec (.of A)) hA
        (Stacks.AlgebraicGeometry.Space.subspaceInclusion B (Spec (.of A)) hA Y Z)) := by
  subst h
  exact Stacks.AlgebraicGeometry.Space.comp_comp_inv_app_eq_pushforwardUnitSection A Z _ _
    (Stacks.AlgebraicGeometry.Space.cokernel_π_comp_conormalAlgebraDegreeZeroIso_hom B (Spec (.of A)) hA Y Z)

/-- `𝒪_X / (I 𝒪_X)ⁿ⁺¹` is the direct image of the structure sheaf of the `n`-th thickening. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.thickeningQuotientIso (n : ℕ) :
    Stacks.AlgebraicGeometry.Space.idealPowerQuotient B (Spec (.of A)) hA X.obj X.property (Stacks.AlgebraicGeometry.Space.baseIdealSheaf A X I) (n + 1)
        (SheafOfModules.unit _) ≅
      Stacks.AlgebraicGeometry.Space.pushforwardStructureSheaf B (Spec (.of A)) hA X (Stacks.AlgebraicGeometry.Space.thickening A X I n) :=
  Stacks.AlgebraicGeometry.Space.cokernelIsoOfDefiningIdealSheafEq A (Stacks.AlgebraicGeometry.Space.thickening A X I n) _ (Stacks.AlgebraicGeometry.Space.definingIdealSheaf_thickening A X I n)

/-- The quotient map onto `𝒪_X / (I 𝒪_X)ⁿ⁺¹`, followed by `thickeningQuotientIso`, is the
structure projection of the `n`-th thickening. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.π_comp_thickeningQuotientIso_hom (n : ℕ) :
    cokernel.π (C :=
        Stacks.AlgebraicGeometry.Space.Modules.{u, u} B (Spec (.of A)) hA X.obj X.property) (Stacks.AlgebraicGeometry.Space.thickeningIdeal A X I n).ι ≫
        (Stacks.AlgebraicGeometry.Space.thickeningQuotientIso A X I n).hom =
      Stacks.AlgebraicGeometry.Space.structureProjection B (Spec (.of A)) hA X (Stacks.AlgebraicGeometry.Space.thickening A X I n) :=
  Stacks.AlgebraicGeometry.Space.π_comp_cokernelIsoOfDefiningIdealSheafEq_hom A _ _ _

/-- Global sections of a module identified with the direct image of the structure sheaf of a
closed subspace `Z` are the global sections of the structure sheaf of `Z`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.subspaceSectionsEquiv (Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B (Spec (.of A)) hA)
    (Z : Stacks.AlgebraicGeometry.Space.ClosedSubspaces B (Spec (.of A)) hA
        Y.obj) {Q : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B (Spec (.of A)) hA Y.obj Y.property}
    (c : Q ≅ Stacks.AlgebraicGeometry.Space.pushforwardStructureSheaf B (Spec (.of A)) hA Y Z) :
    (Stacks.AlgebraicGeometry.Space.sectionsOverBase A B hA Y.obj Y.property).obj Q ≅
      (Stacks.AlgebraicGeometry.Space.sectionsOverBase A B hA
          (⟨Z.val.toFunctor, Z.property.1⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B (Spec (.of A)) hA).obj
        (⟨Z.val.toFunctor, Z.property.1⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B (Spec (.of A)) hA).property).obj
        (SheafOfModules.unit
            (Stacks.AlgebraicGeometry.Space.structureRingSheaf B (Spec (.of A)) hA ⟨Z.val.toFunctor, Z.property.1⟩)) :=
  (Stacks.AlgebraicGeometry.Space.sectionsOverBase A B hA Y.obj Y.property).mapIso c ≪≫
    Stacks.AlgebraicGeometry.Space.sectionsOverBasePushforwardIso A (Stacks.AlgebraicGeometry.Space.subspaceInclusion B (Spec (.of A)) hA Y Z)
      (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B (Spec (.of A)) hA ⟨Z.val.toFunctor, Z.property.1⟩))

/-- `subspaceSectionsEquiv` applied to a global section `x` of `Q` is the image of `x` under `c`,
followed by the identification of global sections of the direct image. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.subspaceSectionsEquiv_apply (Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B (Spec (.of A)) hA)
    (Z : Stacks.AlgebraicGeometry.Space.ClosedSubspaces B (Spec (.of A)) hA
        Y.obj) {Q : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B (Spec (.of A)) hA Y.obj Y.property}
    (c : Q ≅ Stacks.AlgebraicGeometry.Space.pushforwardStructureSheaf B (Spec (.of A)) hA Y Z)
    (x : (Stacks.AlgebraicGeometry.Space.sectionsOverBase A B hA Y.obj Y.property).obj Q) :
    (Stacks.AlgebraicGeometry.Space.subspaceSectionsEquiv A Y Z c).hom x =
      (Stacks.AlgebraicGeometry.Space.sectionsOverBasePushforwardIso A (Stacks.AlgebraicGeometry.Space.subspaceInclusion B (Spec (.of A)) hA Y Z)
        (SheafOfModules.unit
            (Stacks.AlgebraicGeometry.Space.structureRingSheaf B (Spec (.of A)) hA ⟨Z.val.toFunctor, Z.property.1⟩))).hom
        (((Stacks.AlgebraicGeometry.Space.sectionsOverBase A B hA Y.obj Y.property).map c.hom).hom x) := by
  rw [Stacks.AlgebraicGeometry.Space.subspaceSectionsEquiv, Iso.trans_hom, ModuleCat.comp_apply, Functor.mapIso_hom]

/-- On global sections, a quotient map `𝒪_Y ⟶ Q` identified with the structure projection of a
closed subspace `Z`, followed by `Γ(Y, i_*𝒪_Z) = Γ(Z, 𝒪_Z)`, is restriction of functions. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.subspaceSectionsEquiv_map_eq_globalSectionsRingHomSite
    (Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B (Spec (.of A)) hA) (Z : Stacks.AlgebraicGeometry.Space.ClosedSubspaces B (Spec (.of A)) hA Y.obj)
    {Q : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B (Spec (.of A)) hA Y.obj Y.property}
    (p : SheafOfModules.unit _ ⟶ Q) (c : Q ≅ Stacks.AlgebraicGeometry.Space.pushforwardStructureSheaf B (Spec (.of A)) hA Y Z)
    (hc : p ≫ c.hom = Stacks.AlgebraicGeometry.Space.structureProjection B (Spec (.of A)) hA Y Z)
    (s : (Stacks.AlgebraicGeometry.Space.sectionsOverBase A B hA Y.obj Y.property).obj (SheafOfModules.unit _)) :
    ((Stacks.AlgebraicGeometry.Space.subspaceSectionsEquiv A Y Z c).hom
        (((Stacks.AlgebraicGeometry.Space.sectionsOverBase A B hA Y.obj Y.property).map p).hom s)).val =
      (Stacks.AlgebraicGeometry.Space.globalSectionsRingHomSite B (Spec (.of A)) hA (Stacks.AlgebraicGeometry.Space.subspaceInclusion B (Spec (.of A)) hA Y Z)
        ⟨s.val, s.property⟩).val := by
  have h : ((Stacks.AlgebraicGeometry.Space.sectionsOverBase A B hA Y.obj Y.property).map c.hom).hom
      (((Stacks.AlgebraicGeometry.Space.sectionsOverBase A B hA Y.obj Y.property).map p).hom s) =
      SheafOfModules.sectionsMap (Stacks.AlgebraicGeometry.Space.structureProjection B (Spec (.of A)) hA Y Z) s := by
    rw [← hc]
    rfl
  rw [Stacks.AlgebraicGeometry.Space.subspaceSectionsEquiv_apply]
  exact (congrArg (fun z => ((Stacks.AlgebraicGeometry.Space.sectionsOverBasePushforwardIso A
    (Stacks.AlgebraicGeometry.Space.subspaceInclusion B (Spec (.of A)) hA Y Z)
    (SheafOfModules.unit
        (Stacks.AlgebraicGeometry.Space.structureRingSheaf B (Spec (.of A)) hA ⟨Z.val.toFunctor, Z.property.1⟩))).hom
      z).val) h).trans
    (Stacks.AlgebraicGeometry.Space.globalSectionsPushforwardIsoSite_hom_structureProjection B (Spec (.of A)) hA Y Z s)

/-- `subspaceSectionsEquiv` is the comparison of Stacks 0732 for the morphism of ringed topoi,
after the identification `c`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.subspaceSectionsEquiv_hom_eq (Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B (Spec (.of A)) hA)
    (Z : Stacks.AlgebraicGeometry.Space.ClosedSubspaces B (Spec (.of A)) hA
        Y.obj) {Q : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B (Spec (.of A)) hA Y.obj Y.property}
    (c : Q ≅ Stacks.AlgebraicGeometry.Space.pushforwardStructureSheaf B (Spec (.of A)) hA Y Z)
    (x : (Stacks.AlgebraicGeometry.Space.sectionsOverBase A B hA Y.obj Y.property).obj Q) :
    (Stacks.AlgebraicGeometry.Space.subspaceSectionsEquiv A Y Z c).hom x =
      globalSectionsPushforwardEquiv (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B (Spec (.of A)) hA
          (Stacks.AlgebraicGeometry.Space.subspaceInclusion B (Spec (.of A)) hA Y Z)) _
        (SheafOfModules.sectionsMap
          ((Stacks.AlgebraicGeometry.Space.modulePushforwardIso B (Spec (.of A)) hA
            (Stacks.AlgebraicGeometry.Space.subspaceInclusion B (Spec (.of A)) hA Y Z)).inv.app
            (SheafOfModules.unit
                (Stacks.AlgebraicGeometry.Space.structureRingSheaf B (Spec (.of A)) hA ⟨Z.val.toFunctor, Z.property.1⟩)))
          (SheafOfModules.sectionsMap c.hom x)) :=
  (Stacks.AlgebraicGeometry.Space.subspaceSectionsEquiv_apply A Y Z c x).trans rfl

/-- The `n`-th thickening, as an algebraic space. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.thickeningSpace (n : ℕ) : Stacks.AlgebraicGeometry.AlgebraicSpaces B (Spec (.of A)) hA :=
  ⟨(Stacks.AlgebraicGeometry.Space.thickening A X I n).val.toFunctor, (Stacks.AlgebraicGeometry.Space.thickening A X I n).property.1⟩

/-- The inclusion of the `n`-th thickening. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.baseThickeningInclusion (n : ℕ) : Stacks.AlgebraicGeometry.Space.thickeningSpace A X I n ⟶ X :=
  Stacks.AlgebraicGeometry.Space.subspaceInclusion B (Spec (.of A)) hA X (Stacks.AlgebraicGeometry.Space.thickening A X I n)

/-- **Global sections of `𝒪_X / (I 𝒪_X)ⁿ⁺¹` are global sections of the structure sheaf of the
`n`-th thickening.** -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.thickeningSectionsEquiv (n : ℕ) :
    Stacks.AlgebraicGeometry.Space.formalTower A X I (SheafOfModules.unit _) n ≃ₗ[A]
      (Stacks.AlgebraicGeometry.Space.sectionsOverBase A B hA (Stacks.AlgebraicGeometry.Space.thickeningSpace A X I n).obj (Stacks.AlgebraicGeometry.Space.thickeningSpace A X I n).property).obj
        (SheafOfModules.unit _) :=
  (Stacks.AlgebraicGeometry.Space.subspaceSectionsEquiv A X (Stacks.AlgebraicGeometry.Space.thickening A X I n) (Stacks.AlgebraicGeometry.Space.thickeningQuotientIso A X I n)).toLinearEquiv

/-- **The identification is compatible with the projections**: the image of a global function of
`X` in `Γ(X, 𝒪_X / (I 𝒪_X)ⁿ⁺¹)` corresponds to its restriction to the `n`-th thickening. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.thickeningSectionsEquiv_formalTowerProj (n : ℕ)
    (s : (Stacks.AlgebraicGeometry.Space.sectionsOverBase A B hA X.obj X.property).obj (SheafOfModules.unit _)) :
    (Stacks.AlgebraicGeometry.Space.thickeningSectionsEquiv A X I n (Stacks.AlgebraicGeometry.Space.formalTowerProj A X I (SheafOfModules.unit _) n s)).val =
      (Stacks.AlgebraicGeometry.Space.globalSectionsRingHomSite B (Spec (.of A)) hA (Stacks.AlgebraicGeometry.Space.baseThickeningInclusion A X I n)
        ⟨s.val, s.property⟩).val :=
  Stacks.AlgebraicGeometry.Space.subspaceSectionsEquiv_map_eq_globalSectionsRingHomSite A X (Stacks.AlgebraicGeometry.Space.thickening A X I n)
    _ _ (Stacks.AlgebraicGeometry.Space.π_comp_thickeningQuotientIso_hom A X I n) s

/-- The quotient map onto `𝒪_X / (I 𝒪_X)ⁿ⁺¹`, followed by the identification with the direct
image of the structure sheaf of the `n`-th thickening at the topos spelling, is the canonical
morphism. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.π_comp_thickeningQuotientIso_trans_hom (n : ℕ) :
    cokernel.π (C :=
        Stacks.AlgebraicGeometry.Space.Modules.{u, u} B (Spec (.of A)) hA X.obj X.property) (Stacks.AlgebraicGeometry.Space.thickeningIdeal A X I n).ι ≫
        (Stacks.AlgebraicGeometry.Space.thickeningQuotientIso A X I n ≪≫
          ((Stacks.AlgebraicGeometry.Space.modulePushforwardIso B (Spec (.of A)) hA (Stacks.AlgebraicGeometry.Space.baseThickeningInclusion A X I n)).app
            (Stacks.AlgebraicGeometry.Space.toposUnit B (Spec (.of A)) hA (Stacks.AlgebraicGeometry.Space.thickeningSpace A X I n))).symm).hom =
      pushforwardUnitSection (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B (Spec (.of A)) hA
        (Stacks.AlgebraicGeometry.Space.baseThickeningInclusion A X I n)) :=
  Stacks.AlgebraicGeometry.Space.π_comp_cokernelIsoOfDefiningIdealSheafEq_hom_comp_inv A (Stacks.AlgebraicGeometry.Space.thickening A X I n) _
    (Stacks.AlgebraicGeometry.Space.definingIdealSheaf_thickening A X I n)

/-- The inclusion of the `n`-th thickening into the `(n + 1)`-st. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.thickeningTransition (n : ℕ) : Stacks.AlgebraicGeometry.Space.thickeningSpace A X I n ⟶ Stacks.AlgebraicGeometry.Space.thickeningSpace A X I (n + 1) :=
  ObjectProperty.homMk (Subfunctor.homOfLe
    (show (Stacks.AlgebraicGeometry.Space.thickening A X I n).val ≤ (Stacks.AlgebraicGeometry.Space.thickening A X I (n + 1)).val from
      Stacks.AlgebraicGeometry.Space.thickening_le A X I (Nat.le_succ n)))

/-- The inclusion of the `n`-th thickening into the `(n + 1)`-st, followed by the inclusion of the
`(n + 1)`-st thickening into `X`, is the inclusion of the `n`-th thickening. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.thickeningTransition_comp_inclusion (n : ℕ) :
    Stacks.AlgebraicGeometry.Space.thickeningTransition A X I n ≫ Stacks.AlgebraicGeometry.Space.baseThickeningInclusion A X I (n + 1) =
      Stacks.AlgebraicGeometry.Space.baseThickeningInclusion A X I n :=
  ObjectProperty.hom_ext _ (Subfunctor.homOfLe_ι (Stacks.AlgebraicGeometry.Space.thickening_le A X I (Nat.le_succ n)))

/-- **Transitions between direct images of structure sheaves are restriction of functions**, for
morphisms of algebraic spaces `j ≫ i' = i`, at the topos spelling of the direct images. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.globalSectionsPushforwardEquiv_transition_of_comp_eq {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}}
    {S : Scheme.{u}} {hS : B.Contains S}
    {W W' Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (j : W ⟶ W') (i' : W' ⟶ Y) (i : W ⟶ Y) (h : j ≫ i' = i)
    {Q Q' : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS Y.obj Y.property}
    (p' : SheafOfModules.unit _ ⟶ Q') (p : SheafOfModules.unit _ ⟶ Q)
    (q : Q' ⟶ Q) (hq : p' ≫ q = p)
    [hp' : Epi p']
    (c' : Q' ≅
      (pushforwardModules (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B S hS i')).obj (Stacks.AlgebraicGeometry.Space.toposUnit B S hS W'))
    (c : Q ≅
      (pushforwardModules (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B S hS i)).obj (Stacks.AlgebraicGeometry.Space.toposUnit B S hS W))
    (hc' : p' ≫ c'.hom = pushforwardUnitSection (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B S hS i'))
    (hc : p ≫ c.hom = pushforwardUnitSection (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B S hS i))
    (b : SheafOfModules.unit _ ⟶ Q') :
    (globalSectionsPushforwardEquiv (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B S hS i) _
        (SheafOfModules.unitHomEquiv _ (b ≫ q ≫ c.hom))).val =
      (globalSectionsRingHom (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B S hS j)
        ⟨(globalSectionsPushforwardEquiv (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B S hS i') _
            (SheafOfModules.unitHomEquiv _ (b ≫ c'.hom))).val,
          (globalSectionsPushforwardEquiv (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B S hS i') _
            (SheafOfModules.unitHomEquiv _ (b ≫ c'.hom))).property⟩).val := by
  subst h
  have hψ : Epi (pushforwardUnitSection (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B S hS i')) :=
    hc' ▸ (@epi_comp _ _ _ _ _ p' ‹Epi p'› c'.hom (@IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_hom c')))
  have key := globalSectionsPushforwardEquiv_transition (hψ := hψ) (Q := Q) (Q' := Q')
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B S hS j)
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B S hS i') (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B S hS (j ≫ i'))
    (Stacks.AlgebraicGeometry.Space.pushforwardSetCompNatIso B S hS j i').hom (Stacks.AlgebraicGeometry.Space.pushforwardModulesCompNatIso B S hS j i').hom
    (fun N =>
      Stacks.Sheaves.RingedToposModules.moduleSheafFunctor_map_pushforwardModulesCompIso_hom_app
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B S hS j) (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B S hS i')
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B S hS (j ≫ i')) (Stacks.AlgebraicGeometry.Space.pushforwardSetCompNatIso B S hS j i')
        (Stacks.AlgebraicGeometry.Space.fSharpSetComp_smallEtaleRingedToposModulesHom B S hS j i') N)
    p' p q hq c' c hc' hc b
  refine Eq.trans ?_ (key.trans ?_)
  · rfl
  · rfl

/-- A quotient map identified with the structure projection of a closed subspace is, at the topos
spelling of the direct image, the canonical morphism `1 ⟶ i_*1`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.comp_trans_symm_hom_eq_pushforwardUnitSection {Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B (Spec (.of A)) hA}
    (Z : Stacks.AlgebraicGeometry.Space.ClosedSubspaces B (Spec (.of A)) hA
        Y.obj) {Q : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B (Spec (.of A)) hA Y.obj Y.property}
    (p : SheafOfModules.unit _ ⟶ Q) (c : Q ≅ Stacks.AlgebraicGeometry.Space.pushforwardStructureSheaf B (Spec (.of A)) hA Y Z)
    (hc : p ≫ c.hom = Stacks.AlgebraicGeometry.Space.structureProjection B (Spec (.of A)) hA Y Z) :
    p ≫ (c ≪≫ ((Stacks.AlgebraicGeometry.Space.modulePushforwardIso B (Spec (.of A)) hA
      (Stacks.AlgebraicGeometry.Space.subspaceInclusion B (Spec (.of A)) hA Y Z)).app
      (Stacks.AlgebraicGeometry.Space.toposUnit B (Spec (.of A)) hA ⟨Z.val.toFunctor, Z.property.1⟩)).symm).hom =
      pushforwardUnitSection (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B (Spec (.of A)) hA
        (Stacks.AlgebraicGeometry.Space.subspaceInclusion B (Spec (.of A)) hA Y Z)) :=
  Stacks.AlgebraicGeometry.Space.comp_comp_inv_app_eq_pushforwardUnitSection A Z _ _ hc

end Thickening

end AlgebraicGeometry.Space
