module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import StacksCore.Tactic.StacksAttribute
public import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.TensorProduct
public import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherentSheaves.Basic
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorSheafificationComparison

/-!
# Tensor products of associated sheaves on an affine scheme

For modules `M` and `N` over a commutative ring `R`, the sheaf associated to their tensor
product is canonically isomorphic to the tensor product of their associated sheaves on `Spec R`.

## Main definitions

* `AlgebraicGeometry.specRingSheaf`: the structure sheaf of `Spec R` as a sheaf of commutative
  rings, the coefficient sheaf of the tensor product of sheaves of modules on `Spec R`.
* `AlgebraicGeometry.specTensorPresheaf`, `AlgebraicGeometry.specTensorSheaf`: the sectionwise
  tensor product of two sheaves of modules on `Spec R` and its sheafification, read as objects
  over the structure (pre)sheaf of `Spec R`.
* `AlgebraicGeometry.tildeTensorIso`: the canonical isomorphism between these two sheaves of
  modules.

## Main results

* `AlgebraicGeometry.isSheaf_specStructureRingPresheaf`: the structure presheaf of `Spec R` is a
  sheaf of rings.
* `AlgebraicGeometry.tildeTensorIso_hom_tmul`: the isomorphism, read through the
  tilde--global-sections adjunction, sends a pure tensor to the image of the tensor of the two
  canonical global sections under the unit of `Stacks.SheafOfModules.Tensor.sheafification`.
* `AlgebraicGeometry.tildeTensorIso_natural`: its naturality in both modules.

## Implementation notes

The tensor product of sheaves is `Stacks.SheafOfModules.Tensor.sheafTensor`, the sealed
sheafification `Stacks.SheafOfModules.Tensor.sheafification` of the sectionwise tensor-product
presheaf. The affine scheme is presented as
`Spec R`, and Mathlib's `AlgebraicGeometry.tilde` is its associated-sheaf construction. The
induced map on tensor products is `AlgebraicGeometry.tildeTensorSheafMap`.

The comparison is built presheaf-wise from
`TensorProduct.AlgebraTensorModule.distribBaseChange`, sheafified with Mathlib's sheafification
(where `Stacks.SheafOfModules.TensorSheafification.tensorSheafifyIso` lives), carried to the tensor
product of sheaves by `Stacks.SheafOfModules.Tensor.sheafTensorObjIso`, and then transported to
`tilde` along the natural isomorphism of tag 01I7. The isomorphism is extracted from an
existence statement so that the pure-tensor equation characterizing it is available at the same
time.

Several steps need an identification of two spellings of one object that the elaborator will not
unfold on its own: the structure sheaf of a ringed space as
`Stacks.SheafOfModules.TensorSheafification.structureSheaf` and as `structureSheafRing`; the
sheaf of rings of a scheme as `Scheme.ringCatSheaf` and as
`Stacks.SheafOfModules.TensorSheafification.structureSheaf` of its structure presheaf; and
sheafification applied to a presheaf versus `Stacks.AssociatedSheaf.associatedSheaf`. Rather
than rewrite across them, each identification is absorbed once — into the result type of
`specTensorPresheaf`, `specTensorSheaf` and `isSheaf_specStructureRingPresheaf`, or into its own
`rfl` lemma — so that the statements that use them are type-correct without any transparency
option.

## References

* [Stacks Project, Tag 01I8](https://stacks.math.columbia.edu/tag/01I8)
-/

namespace Stacks
@[expose] public noncomputable section

open _root_.CategoryTheory MonoidalCategory Opposite TopologicalSpace
open Stacks.AssociatedSheaf

namespace AlgebraicGeometry
open scoped _root_.AlgebraicGeometry

-- `(Spec R).ringCatSheaf` is a `TopCat.Sheaf`, which is a plain `def` for
-- `CategoryTheory.Sheaf`; projecting a sheaf of modules over it is type-correct only once that
-- one abbreviation unfolds, and until it does the rewrites in the proofs below do not fire.
attribute [local implicit_reducible] AlgebraicGeometry.Scheme.Modules

universe u

/-- The structure sheaf of a ringed space, as indexed for
`Stacks.SheafOfModules.TensorSheafification`, is the one used by the sheafification adjunction
on sheaves of modules. -/
private lemma structureSheaf_eq_ringSheaf (X : AlgebraicGeometry.RingedSpace.{u, u})
    (h𝒪 : Presheaf.IsSheaf (Opens.grothendieckTopology X.carrier)
      (Stacks.SheafOfModules.TensorSheafification.structureRingPresheaf X.presheaf)) :
    Stacks.SheafOfModules.TensorSheafification.structureSheaf X.presheaf h𝒪 =
      structureSheafRing X := rfl

/-- The structure presheaf of `Spec R`, as `Stacks.SheafOfModules.TensorSheafification` indexes
it, is a sheaf of rings: it is the underlying presheaf of the scheme's own sheaf of rings. The
sheaf condition is stated at the presheaf `Stacks.SheafOfModules.TensorSheafification` expects,
rather than at `(Spec R).ringCatSheaf`, whose underlying presheaf is only definitionally the
same one. -/
theorem isSheaf_specStructureRingPresheaf (R : CommRingCat.{u}) :
    Presheaf.IsSheaf (Opens.grothendieckTopology ↥(AlgebraicGeometry.Spec R))
      (Stacks.SheafOfModules.TensorSheafification.structureRingPresheaf (AlgebraicGeometry.Spec R).presheaf) :=
  (AlgebraicGeometry.Spec R).ringCatSheaf.property

/-- The structure sheaf of `Spec R` as a sheaf of commutative rings: the coefficient sheaf of the
tensor product of sheaves of modules on `Spec R`. -/
abbrev specRingSheaf (R : CommRingCat.{u}) :
    Sheaf (Opens.grothendieckTopology ↥(AlgebraicGeometry.Spec R)) CommRingCat.{u} :=
  ⟨(AlgebraicGeometry.Spec R).presheaf, Presheaf.isSheaf_of_isSheaf_comp _ (AlgebraicGeometry.Spec R).presheaf
    (forget₂ CommRingCat RingCat) (isSheaf_specStructureRingPresheaf R)⟩

/-- The sectionwise tensor product of two sheaves of modules on `Spec R`, as a presheaf of
modules over the structure presheaf of `Spec R`. -/
abbrev specTensorPresheaf (R : CommRingCat.{u}) (F G : (AlgebraicGeometry.Spec R).Modules) :
    PresheafOfModules.{u} (Stacks.SheafOfModules.TensorSheafification.structureRingPresheaf (AlgebraicGeometry.Spec
      R).presheaf) :=
  (PresheafOfModules.tensorObj (O := (AlgebraicGeometry.Spec R).presheaf) (F.val) (G.val))

/-- The tensor product of two sheaves of modules on `Spec R`: the sheafification of their
sectionwise tensor product. -/
@[sga "4 IV 12.7" "special case"]
abbrev specTensorSheaf (R : CommRingCat.{u}) (F G : (AlgebraicGeometry.Spec R).Modules) : (AlgebraicGeometry.Spec R).Modules :=
  ((Stacks.SheafOfModules.Tensor.sheafTensor (specRingSheaf R)).obj F).obj G

/-- The sheafification unit is natural: sheafifying a morphism and then taking the unit agrees
with taking the unit and then applying the sheafified morphism. -/
private lemma sheafify_map_apply (X : AlgebraicGeometry.RingedSpace.{u, u})
    (P Q : PresheafOfModules.{u} (Stacks.SheafOfModules.TensorSheafification.structureRingPresheaf
      X.presheaf))
    (f : P ⟶ Q) (U : (Opens X)ᵒᵖ) (x : P.obj U) :
    (((Stacks.SheafOfModules.TensorSheafification.sheafify X.presheaf
      (structureSheafRing X).property).map f).val.app U)
        ((Stacks.SheafOfModules.TensorSheafification.toSheafify X.presheaf
          (structureSheafRing X).property P).app U x) =
    (Stacks.SheafOfModules.TensorSheafification.toSheafify X.presheaf
      (structureSheafRing X).property Q).app U (f.app U x) :=
  congrArg (fun g => g.app U x)
    ((Stacks.SheafOfModules.TensorSheafification.sheafifyAdjunction X.presheaf
      (structureSheafRing X).property).unit.naturality f).symm

/-- The unit of the sealed sheafification on `Spec R` is natural, on sections. -/
private lemma sheafification_map_unit_apply (R : CommRingCat.{u})
    {P Q : PresheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf (specRingSheaf R)).obj}
    (f : P ⟶ Q) (U : (Opens ↥(AlgebraicGeometry.Spec R))ᵒᵖ) (x : P.obj U) :
    ((Stacks.SheafOfModules.Tensor.sheafification (specRingSheaf R)).map f).val.app U
        (((Stacks.SheafOfModules.Tensor.sheafificationForgetAdjunction
          (specRingSheaf R)).unit.app P).app U x) =
      ((Stacks.SheafOfModules.Tensor.sheafificationForgetAdjunction
        (specRingSheaf R)).unit.app Q).app U (f.app U x) :=
  congrArg (fun g => g.app U x)
    ((Stacks.SheafOfModules.Tensor.sheafificationForgetAdjunction
      (specRingSheaf R)).unit.naturality f).symm

/-- On sections, `sheafificationIso` carries Mathlib's sheafification unit to the unit of the
sealed sheafification on `Spec R`. -/
private lemma sheafificationIso_hom_app_unit_apply (R : CommRingCat.{u})
    (P : PresheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf (specRingSheaf R)).obj)
    (U : (Opens ↥(AlgebraicGeometry.Spec R))ᵒᵖ) (x : P.obj U) :
    ((Stacks.SheafOfModules.Tensor.sheafificationIso (specRingSheaf R)).hom.app P).val.app U
        (((PresheafOfModules.sheafificationAdjunction
          (𝟙 (Stacks.SheafOfModules.Tensor.ringSheaf (specRingSheaf R)).obj)).unit.app P).app U x) =
      ((Stacks.SheafOfModules.Tensor.sheafificationForgetAdjunction
        (specRingSheaf R)).unit.app P).app U x := by
  rw [Stacks.SheafOfModules.Tensor.sheafificationForgetAdjunction_unit_app_app_apply,
    ← Stacks.SheafOfModules.Tensor.unit_comp_sheafificationIso_hom_app]
  rfl

/-- The monoidal tensor of two presheaf morphisms acts on a pure tensor factorwise. -/
private lemma tensorHom_tmul (X : AlgebraicGeometry.RingedSpace.{u, u})
    {F F' G G' : PresheafOfModules.{u}
      (Stacks.SheafOfModules.TensorSheafification.structureRingPresheaf X.presheaf)}
    (f : F ⟶ F') (g : G ⟶ G') (U : (Opens X)ᵒᵖ) (x : F.obj U) (y : G.obj U) :
    ((PresheafOfModulesOfCommRing.Monoidal.tensorHom (R := X.presheaf) f g).app U)
      (TensorProduct.tmul (X.presheaf.obj U) x y) =
    TensorProduct.tmul (X.presheaf.obj U) (f.app U x) (g.app U y) := rfl

/-- Through the tilde--global-sections adjunction, a morphism out of `M̃` is determined by its
effect on the canonical global sections. -/
private lemma homEquiv_apply (R : CommRingCat.{u}) (M : ModuleCat.{u} R)
    (F : (AlgebraicGeometry.Spec R).Modules) (f : AlgebraicGeometry.tilde M ⟶ F) (m : M) :
    (((AlgebraicGeometry.tilde.adjunction (R := R)).homEquiv M F) f).hom m =
      (f.val.app (op ⊤)) ((AlgebraicGeometry.tilde.toOpen M ⊤).hom m) := rfl

/-- The canonical global sections of `M̃` are natural in `M`. -/
private lemma tilde_map_toOpen_top (R : CommRingCat.{u}) {M M' : ModuleCat.{u} R} (f : M ⟶ M')
    (m : M) :
    ((AlgebraicGeometry.tilde.map f).val.app (op ⊤)).hom ((AlgebraicGeometry.tilde.toOpen M ⊤).hom m) =
      (AlgebraicGeometry.tilde.toOpen M' ⊤).hom (f.hom m) := by
  change ((AlgebraicGeometry.modulesSpecToSheaf.map (AlgebraicGeometry.tilde.map f)).hom.app (op ⊤)).hom _ = _
  exact congrArg (fun k => k.hom m) (AlgebraicGeometry.tilde.toOpen_map_app f ⊤)

/-- Over a fixed open, the base change of a tensor product of `R`-modules is the tensor product
of their base changes. -/
private noncomputable def associatedPresheafTensorIsoAt (R : CommRingCat.{u})
    (X : AlgebraicGeometry.RingedSpace.{u, u}) (α : R →+* X.presheaf.obj (op ⊤)) (U : Opens X)
    (M N : ModuleCat.{u} R) :
    (associatedPresheaf X α (M ⊗ N)).obj (op U) ≅
      ((PresheafOfModules.tensorObj (O := X.presheaf) ((associatedPresheaf X α
        M)) ((associatedPresheaf X α N)))).obj (op U) := by
  let S : Type u := R
  let A : Type u := X.presheaf.obj (op U)
  let M₀ := (constantModulePresheaf X M).obj (op U)
  let N₀ := (constantModulePresheaf X N).obj (op U)
  letI : Algebra S A := ((globalSectionsMap X α).app (op U)).hom.toAlgebra
  exact (TensorProduct.AlgebraTensorModule.distribBaseChange S A M₀ N₀).toModuleIso

/-- The presheaf-level comparison: `𝒪 ⊗_R (M ⊗_R N) ≅ (𝒪 ⊗_R M) ⊗_𝒪 (𝒪 ⊗_R N)`. -/
private noncomputable def associatedPresheafTensorIso (R : CommRingCat.{u})
    (M N : ModuleCat.{u} R) :
    associatedPresheaf (AlgebraicGeometry.Spec R).toRingedSpace (AlgebraicGeometry.Scheme.ΓSpecIso R).inv.hom
        (M ⊗ N) ≅
      PresheafOfModules.tensorObj (O := (AlgebraicGeometry.Spec R).presheaf)
        (associatedPresheaf (AlgebraicGeometry.Spec R).toRingedSpace (AlgebraicGeometry.Scheme.ΓSpecIso R).inv.hom M)
        (associatedPresheaf (AlgebraicGeometry.Spec R).toRingedSpace (AlgebraicGeometry.Scheme.ΓSpecIso R).inv.hom N) := by
  let X := (AlgebraicGeometry.Spec R).toRingedSpace
  let α := (AlgebraicGeometry.Scheme.ΓSpecIso R).inv.hom
  refine PresheafOfModules.isoMk (fun U ↦ associatedPresheafTensorIsoAt R X α U.unop M N)
    (fun {U V} i ↦ ?_)
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    exact (map_add _ x y).trans ((congrArg (fun t ↦ t + _) hx).trans
      ((congrArg (fun t ↦ _ + t) hy).trans (map_add _ x y).symm))
  | tmul a z =>
    let := ((globalSectionsMap X α).app U).hom.toAlgebra
    let : Module ↑((constantRingPresheaf X ↑R).obj U) (TensorProduct ↑R ↑M ↑N) :=
      inferInstanceAs (Module ↑((constantRingPresheaf X ↑R).obj U)
        ↑((constantModulePresheaf X (M ⊗ N)).obj U))
    induction z using TensorProduct.inductionOn with
    | add z w hz hw =>
      exact ((congrArg _ (TensorProduct.tmul_add a z w)).trans ((map_add _ _ _).trans
        ((congrArg (fun t ↦ t + _) hz).trans ((congrArg (fun t ↦ _ + t) hw).trans
          (map_add _ _ _).symm)))).trans (congrArg _ (TensorProduct.tmul_add a z w)).symm
    | tmul m n => with_unfolding_all rfl

/-- The sheaf-level comparison obtained by sheafifying `associatedPresheafTensorIso`, followed by
`Stacks.SheafOfModules.TensorSheafification.tensorSheafifyIso` and the identification
`Stacks.SheafOfModules.Tensor.sheafTensorObjIso` of Mathlib's sheafification with the tensor
product of sheaves. -/
private noncomputable def associatedSheafTensorIso (R : CommRingCat.{u})
    (M N : ModuleCat.{u} R) :
    associatedSheaf (AlgebraicGeometry.Spec R).toRingedSpace (AlgebraicGeometry.Scheme.ΓSpecIso R).inv.hom (M ⊗ N) ≅
      ((Stacks.SheafOfModules.Tensor.sheafTensor (specRingSheaf R)).obj
        (associatedSheaf (AlgebraicGeometry.Spec R).toRingedSpace (AlgebraicGeometry.Scheme.ΓSpecIso R).inv.hom M)).obj
        (associatedSheaf (AlgebraicGeometry.Spec R).toRingedSpace (AlgebraicGeometry.Scheme.ΓSpecIso R).inv.hom N) := by
  let X := (AlgebraicGeometry.Spec R).toRingedSpace
  let α := (AlgebraicGeometry.Scheme.ΓSpecIso R).inv.hom
  let h := associatedPresheafTensorIso R M N
  letI : HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u} :=
    hasSheafifyEssentiallySmallSite _ _
  letI : (Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective
      AddCommGrpCat.{u} :=
    GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall _
  let h𝒪 := (structureSheafRing X).property
  let η := Stacks.SheafOfModules.TensorSheafification.sheafify X.presheaf h𝒪
  exact η.mapIso h ≪≫ Stacks.SheafOfModules.TensorSheafification.tensorSheafifyIso X.presheaf
    h𝒪 (associatedPresheaf X α M) (associatedPresheaf X α N) ≪≫
    (Stacks.SheafOfModules.Tensor.sheafTensorObjIso (specRingSheaf R) _ _).symm

/-- The sheafified comparison sends the canonical global section of a pure tensor to the tensor
of the two canonical global sections. -/
private lemma associatedSheafTensorIso_tmul_tensorUnitSection
    (R : CommRingCat.{u}) (M N : ModuleCat.{u} R) (m : M) (n : N) :
    ((associatedSheafTensorIso R M N).hom.val.app (op ⊤))
        (tensorUnitSection (X := (AlgebraicGeometry.Spec R).toRingedSpace)
          (AlgebraicGeometry.Scheme.ΓSpecIso R).inv.hom (M ⊗ N) (op ⊤)
          (TensorProduct.tmul R m n)) =
      (((Stacks.SheafOfModules.Tensor.sheafificationForgetAdjunction (specRingSheaf R)).unit.app
          (PresheafOfModulesOfCommRing.Monoidal.tensorObj
            (associatedSheaf (AlgebraicGeometry.Spec R).toRingedSpace (AlgebraicGeometry.Scheme.ΓSpecIso R).inv.hom M).val
            (associatedSheaf (AlgebraicGeometry.Spec R).toRingedSpace (AlgebraicGeometry.Scheme.ΓSpecIso R).inv.hom N).val)).app
        (op ⊤))
        (TensorProduct.tmul ((AlgebraicGeometry.Spec R).toRingedSpace.presheaf.obj (op ⊤))
          (tensorUnitSection (X := (AlgebraicGeometry.Spec R).toRingedSpace)
            (AlgebraicGeometry.Scheme.ΓSpecIso R).inv.hom M (op ⊤) m)
          (tensorUnitSection (X := (AlgebraicGeometry.Spec R).toRingedSpace)
            (AlgebraicGeometry.Scheme.ΓSpecIso R).inv.hom N (op ⊤) n)) := by
  let X := (AlgebraicGeometry.Spec R).toRingedSpace
  let h𝒪 := (structureSheafRing X).property
  let : Module ↑((AlgebraicGeometry.Spec R).toRingedSpace.presheaf.obj (op ⊤))
      ↑((associatedSheaf (AlgebraicGeometry.Spec R).toRingedSpace
        (AlgebraicGeometry.Scheme.ΓSpecIso R).inv.hom M).val.obj (op ⊤)) :=
    ((associatedSheaf (AlgebraicGeometry.Spec R).toRingedSpace
      (AlgebraicGeometry.Scheme.ΓSpecIso R).inv.hom M).val.obj (op ⊤)).isModule
  let : Module ↑((AlgebraicGeometry.Spec R).toRingedSpace.presheaf.obj (op ⊤))
      ↑((associatedSheaf (AlgebraicGeometry.Spec R).toRingedSpace
        (AlgebraicGeometry.Scheme.ΓSpecIso R).inv.hom N).val.obj (op ⊤)) :=
    ((associatedSheaf (AlgebraicGeometry.Spec R).toRingedSpace
      (AlgebraicGeometry.Scheme.ΓSpecIso R).inv.hom N).val.obj (op ⊤)).isModule
  let P := associatedPresheaf (AlgebraicGeometry.Spec R).toRingedSpace
    (AlgebraicGeometry.Scheme.ΓSpecIso R).inv.hom (M ⊗ N)
  let u := Stacks.SheafOfModules.TensorSheafification.tensorUnitMap X.presheaf h𝒪
    (associatedPresheaf (AlgebraicGeometry.Spec R).toRingedSpace (AlgebraicGeometry.Scheme.ΓSpecIso R).inv.hom M)
    (associatedPresheaf (AlgebraicGeometry.Spec R).toRingedSpace (AlgebraicGeometry.Scheme.ΓSpecIso R).inv.hom N)
  let Q := PresheafOfModules.tensorObj (O := X.presheaf)
    (associatedSheaf (AlgebraicGeometry.Spec R).toRingedSpace (AlgebraicGeometry.Scheme.ΓSpecIso R).inv.hom M).val
    (associatedSheaf (AlgebraicGeometry.Spec R).toRingedSpace (AlgebraicGeometry.Scheme.ΓSpecIso R).inv.hom N).val
  let x : P.obj (op ⊤) :=
    let : Algebra R ((AlgebraicGeometry.Spec R).toRingedSpace.presheaf.obj (op ⊤)) :=
      ((globalSectionsMap (AlgebraicGeometry.Spec R).toRingedSpace
        (AlgebraicGeometry.Scheme.ΓSpecIso R).inv.hom).app (op ⊤)).hom.toAlgebra
    (1 : (AlgebraicGeometry.Spec R).toRingedSpace.presheaf.obj (op ⊤)) ⊗ₜ[R] TensorProduct.tmul R m n
  have hq : u.app (op ⊤) ((associatedPresheafTensorIso R M N).hom.app (op ⊤) x) =
      TensorProduct.tmul ((AlgebraicGeometry.Spec R).toRingedSpace.presheaf.obj (op ⊤))
        (tensorUnitSection (X := (AlgebraicGeometry.Spec R).toRingedSpace)
          (AlgebraicGeometry.Scheme.ΓSpecIso R).inv.hom M (op ⊤) m)
        (tensorUnitSection (X := (AlgebraicGeometry.Spec R).toRingedSpace)
          (AlgebraicGeometry.Scheme.ΓSpecIso R).inv.hom N (op ⊤) n) := by
    with_unfolding_all rfl
  have h1 := sheafify_map_apply X _ _ (associatedPresheafTensorIso R M N).hom (op ⊤) x
  have h2 := sheafify_map_apply X _ _ u (op ⊤)
    ((associatedPresheafTensorIso R M N).hom.app (op ⊤) x)
  rw [hq] at h2
  exact (congrArg (fun y ↦
      ((Stacks.SheafOfModules.Tensor.sheafificationIso (specRingSheaf R)).hom.app Q).val.app
        (op ⊤) y)
    ((congrArg (fun y ↦
      ((Stacks.SheafOfModules.TensorSheafification.sheafify X.presheaf h𝒪).map u).val.app
        (op ⊤) y) h1).trans h2)).trans
    (sheafificationIso_hom_app_unit_apply R Q (op ⊤) _)

/-- The comparison transported from `associatedSheaf` to `tilde` along the natural isomorphism
of tag 01I7. -/
private noncomputable def tildeTensorComparison (R : CommRingCat.{u})
    (M N : ModuleCat.{u} R) :
    AlgebraicGeometry.tilde (M ⊗ N) ≅
      specTensorSheaf R (AlgebraicGeometry.tilde M) (AlgebraicGeometry.tilde N) := by
  let κ := (tildeAssociatedSheafNatIso R).val
  let X := (AlgebraicGeometry.Spec R).toRingedSpace
  let h𝒪 := (structureSheafRing X).property
  let η := Stacks.SheafOfModules.Tensor.sheafification (specRingSheaf R)
  letI : MonoidalCategory
      (PresheafOfModules (structureSheafRing X).obj) := by
    change MonoidalCategory (PresheafOfModules
      (X.presheaf ⋙ forget₂ CommRingCat RingCat))
    infer_instance
  let hM := (SheafOfModules.forget (structureSheafRing X)).mapIso
    (κ.app M).symm
  let hN := (SheafOfModules.forget (structureSheafRing X)).mapIso
    (κ.app N).symm
  exact (κ.app (M ⊗ N)) ≪≫ associatedSheafTensorIso R M N ≪≫
    η.mapIso (MonoidalCategory.tensorIso hM hN)

/-- On global sections, the transported comparison is the tag 01I7 comparison, followed by
`associatedSheafTensorIso` and the sheafified tensor product of the inverse 01I7 comparisons. -/
private lemma tildeTensorComparison_hom_val_app_top_apply (R : CommRingCat.{u})
    (M N : ModuleCat.{u} R) (x : (AlgebraicGeometry.tilde (M ⊗ N)).val.obj (op ⊤)) :
    ((tildeTensorComparison R M N).hom.val.app (op ⊤)) x =
      (((Stacks.SheafOfModules.Tensor.sheafification (specRingSheaf R)).map
        (PresheafOfModulesOfCommRing.Monoidal.tensorHom
          ((tildeAssociatedSheafNatIso R).val.inv.app M).val
          ((tildeAssociatedSheafNatIso R).val.inv.app N).val)).val.app (op ⊤))
        (((associatedSheafTensorIso R M N).hom.val.app (op ⊤))
          (((tildeAssociatedSheafNatIso R).val.hom.app (M ⊗ N)).val.app (op ⊤) x)) := rfl

/-- The inverse of the tag 01I7 comparison sends the canonical global section back to the
canonical global section of `M̃`. -/
private lemma tildeAssociatedSheafNatIso_inv_tensorUnitSection
    (R : CommRingCat.{u}) (M : ModuleCat.{u} R) (m : M) :
    (((tildeAssociatedSheafNatIso R).val.inv.app M).val.app (op ⊤))
        (tensorUnitSection (X := (AlgebraicGeometry.Spec R).toRingedSpace)
          (AlgebraicGeometry.Scheme.ΓSpecIso R).inv.hom M (op ⊤) m) =
      (AlgebraicGeometry.tilde.toOpen M ⊤).hom m := by
  have h := (tildeAssociatedSheafNatIso R).property M m
  have hcomp := congrArg (fun f => (f.val.app (op ⊤)))
    (Iso.hom_inv_id ((tildeAssociatedSheafNatIso R).val.app M))
  change ((tildeAssociatedSheafNatIso R).val.hom.app M).val.app (op ⊤) ≫
      ((tildeAssociatedSheafNatIso R).val.inv.app M).val.app (op ⊤) = 𝟙 _ at hcomp
  have hcompapp :
      (((tildeAssociatedSheafNatIso R).val.hom.app M).val.app (op ⊤) ≫
            ((tildeAssociatedSheafNatIso R).val.inv.app M).val.app (op ⊤))
          ((AlgebraicGeometry.tilde.toOpen M ⊤).hom m) =
        (((tildeAssociatedSheafNatIso R).val.inv.app M).val.app (op ⊤))
          ((((tildeAssociatedSheafNatIso R).val.hom.app M).val.app (op ⊤))
            ((AlgebraicGeometry.tilde.toOpen M ⊤).hom m)) :=
    CategoryTheory.comp_apply _ _ _
  have heval :
      (((tildeAssociatedSheafNatIso R).val.inv.app M).val.app (op ⊤))
          (((tildeAssociatedSheafNatIso R).val.hom.app M).val.app (op ⊤)
            ((AlgebraicGeometry.tilde.toOpen M ⊤).hom m)) = (AlgebraicGeometry.tilde.toOpen M ⊤).hom m := by
    rw [← hcompapp, hcomp]
    exact CategoryTheory.id_apply _
  exact (congrArg
    (fun x => ((tildeAssociatedSheafNatIso R).val.inv.app M).val.app (op ⊤) x)
    h).symm.trans heval

/-- The pure-tensor equation for the transported comparison. -/
private lemma tildeTensorComparison_hom_tmul (R : CommRingCat.{u})
    (M N : ModuleCat.{u} R) (m : M) (n : N) :
    (((AlgebraicGeometry.tilde.adjunction (R := R)).homEquiv (M ⊗ N)
      (specTensorSheaf R (AlgebraicGeometry.tilde M) (AlgebraicGeometry.tilde N))) (tildeTensorComparison R M N).hom).hom
        (TensorProduct.tmul R m n) =
      (((Stacks.SheafOfModules.Tensor.sheafificationForgetAdjunction (specRingSheaf R)).unit.app
        (specTensorPresheaf R (AlgebraicGeometry.tilde M) (AlgebraicGeometry.tilde N))).app (.op ⊤)).hom
        (TensorProduct.tmul ((AlgebraicGeometry.Spec R).presheaf.obj (.op ⊤))
          ((AlgebraicGeometry.tilde.toOpen M ⊤).hom m) ((AlgebraicGeometry.tilde.toOpen N ⊤).hom n)) := by
  refine (homEquiv_apply R (M ⊗ N) _ _ _).trans
    ((tildeTensorComparison_hom_val_app_top_apply R M N _).trans ?_)
  rw [(tildeAssociatedSheafNatIso R).property, associatedSheafTensorIso_tmul_tensorUnitSection]
  refine (sheafification_map_unit_apply R
    (PresheafOfModulesOfCommRing.Monoidal.tensorHom
      ((tildeAssociatedSheafNatIso R).val.inv.app M).val
      ((tildeAssociatedSheafNatIso R).val.inv.app N).val)
    (op ⊤)
    (TensorProduct.tmul ((AlgebraicGeometry.Spec R).toRingedSpace.presheaf.obj (op ⊤))
      (tensorUnitSection (X := (AlgebraicGeometry.Spec R).toRingedSpace)
        (AlgebraicGeometry.Scheme.ΓSpecIso R).inv.hom M (op ⊤) m)
      (tensorUnitSection (X := (AlgebraicGeometry.Spec R).toRingedSpace)
        (AlgebraicGeometry.Scheme.ΓSpecIso R).inv.hom N (op ⊤) n))).trans ?_
  refine congrArg _ ?_
  refine (tensorHom_tmul (AlgebraicGeometry.Spec R).toRingedSpace
    ((tildeAssociatedSheafNatIso R).val.inv.app M).val
    ((tildeAssociatedSheafNatIso R).val.inv.app N).val (op ⊤) _ _).trans ?_
  exact congr($(tildeAssociatedSheafNatIso_inv_tensorUnitSection R M m) ⊗ₜ[
    ↑((AlgebraicGeometry.Spec R).toRingedSpace.presheaf.obj (op ⊤))]
    $(tildeAssociatedSheafNatIso_inv_tensorUnitSection R N n))

private lemma exists_tildeTensorIso (R : CommRingCat.{u})
    (M N : ModuleCat.{u} R) :
    ∃ e : AlgebraicGeometry.tilde (M ⊗ N) ≅
        specTensorSheaf R (AlgebraicGeometry.tilde M) (AlgebraicGeometry.tilde N),
      ∀ (m : M) (n : N),
        (((AlgebraicGeometry.tilde.adjunction (R := R)).homEquiv (M ⊗ N)
          (specTensorSheaf R (AlgebraicGeometry.tilde M) (AlgebraicGeometry.tilde N))) e.hom).hom
            (TensorProduct.tmul R m n) =
          (((Stacks.SheafOfModules.Tensor.sheafificationForgetAdjunction (specRingSheaf R)).unit.app
            (specTensorPresheaf R (AlgebraicGeometry.tilde M) (AlgebraicGeometry.tilde N))).app (.op ⊤)).hom
            (TensorProduct.tmul ((AlgebraicGeometry.Spec R).presheaf.obj (.op ⊤))
              ((AlgebraicGeometry.tilde.toOpen M ⊤).hom m) ((AlgebraicGeometry.tilde.toOpen N ⊤).hom n)) :=
  ⟨tildeTensorComparison R M N, tildeTensorComparison_hom_tmul R M N⟩

/-- For modules `M` and `N` over `R`, there is a canonical isomorphism
`(M ⊗[R] N)~ ≅ M~ ⊗_{𝒪_(Spec R)} N~`. -/
@[stacks 01I8 "tensor_product", ega "I 1.3.12" "(i)"]
noncomputable def tildeTensorIso (R : CommRingCat.{u})
    (M N : ModuleCat.{u} R) :
    AlgebraicGeometry.tilde (M ⊗ N) ≅
      specTensorSheaf R (AlgebraicGeometry.tilde M) (AlgebraicGeometry.tilde N) :=
  Classical.choose (private_decl% (exists_tildeTensorIso R M N))

/-- The canonical isomorphism sends a pure tensor, under the
tilde--global-sections adjunction, to the section obtained by tensoring the two
canonical global sections and applying the unit of the sheafification inside the tensor
product of sheaves. -/
@[stacks 01I8 "tensor_product"]
theorem tildeTensorIso_hom_tmul (R : CommRingCat.{u})
    (M N : ModuleCat.{u} R) (m : M) (n : N) :
    (((AlgebraicGeometry.tilde.adjunction (R := R)).homEquiv (M ⊗ N)
      (specTensorSheaf R (AlgebraicGeometry.tilde M) (AlgebraicGeometry.tilde N))) (tildeTensorIso R M N).hom).hom
        (TensorProduct.tmul R m n) =
      (((Stacks.SheafOfModules.Tensor.sheafificationForgetAdjunction (specRingSheaf R)).unit.app
        (specTensorPresheaf R (AlgebraicGeometry.tilde M) (AlgebraicGeometry.tilde N))).app (.op ⊤)).hom
        (TensorProduct.tmul ((AlgebraicGeometry.Spec R).presheaf.obj (.op ⊤))
          ((AlgebraicGeometry.tilde.toOpen M ⊤).hom m) ((AlgebraicGeometry.tilde.toOpen N ⊤).hom n)) :=
  Classical.choose_spec (exists_tildeTensorIso R M N) m n

/-- The comparison is canonical: it is the *only* isomorphism `(M ⊗ N)~ ≅ M~ ⊗ N~` satisfying
the pure-tensor equation `tildeTensorIso_hom_tmul`, so `tildeTensorIso` does not depend on the
choice `Classical.choose` makes to produce it. -/
@[stacks 01I8 "tensor_product"]
theorem tildeTensorIso_eq_of_hom_tmul (R : CommRingCat.{u})
    (M N : ModuleCat.{u} R)
    (e : AlgebraicGeometry.tilde (M ⊗ N) ≅ specTensorSheaf R (AlgebraicGeometry.tilde M) (AlgebraicGeometry.tilde N))
    (he : ∀ (m : M) (n : N),
      (((AlgebraicGeometry.tilde.adjunction (R := R)).homEquiv (M ⊗ N)
        (specTensorSheaf R (AlgebraicGeometry.tilde M) (AlgebraicGeometry.tilde N))) e.hom).hom
          (TensorProduct.tmul R m n) =
        (((Stacks.SheafOfModules.Tensor.sheafificationForgetAdjunction (specRingSheaf R)).unit.app
          (specTensorPresheaf R (AlgebraicGeometry.tilde M) (AlgebraicGeometry.tilde N))).app (.op ⊤)).hom
          (TensorProduct.tmul ((AlgebraicGeometry.Spec R).presheaf.obj (.op ⊤))
            ((AlgebraicGeometry.tilde.toOpen M ⊤).hom m) ((AlgebraicGeometry.tilde.toOpen N ⊤).hom n))) :
    e = tildeTensorIso R M N := by
  apply Iso.ext
  apply ((AlgebraicGeometry.tilde.adjunction (R := R)).homEquiv (M ⊗ N)
    (specTensorSheaf R (AlgebraicGeometry.tilde M) (AlgebraicGeometry.tilde N))).injective
  apply ModuleCat.hom_ext
  refine TensorProduct.ext' fun m n ↦ ?_
  exact (he m n).trans (tildeTensorIso_hom_tmul R M N m n).symm

/-- The canonical tensor comparison is natural in both modules. -/
@[stacks 01I8 "tensor_product"]
theorem tildeTensorIso_natural (R : CommRingCat.{u})
    {M M' N N' : ModuleCat.{u} R} (f : M ⟶ M') (g : N ⟶ N') :
    AlgebraicGeometry.tilde.map (f ⊗ₘ g) ≫ (tildeTensorIso R M' N').hom =
      (tildeTensorIso R M N).hom ≫ tildeTensorSheafMap R f g := by
  let adj := AlgebraicGeometry.tilde.adjunction (R := R)
  apply (adj.homEquiv (M ⊗ N)
    (specTensorSheaf R (AlgebraicGeometry.tilde M') (AlgebraicGeometry.tilde N'))).injective
  refine (adj.homEquiv_naturality_left (f ⊗ₘ g) (tildeTensorIso R M' N').hom).trans
    (Eq.trans ?_ (adj.homEquiv_naturality_right (tildeTensorIso R M N).hom
      (tildeTensorSheafMap R f g)).symm)
  apply ModuleCat.hom_ext
  refine TensorProduct.ext' fun m n ↦ ?_
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [show (f ⊗ₘ g).hom (m ⊗ₜ[R] n) = f.hom m ⊗ₜ g.hom n from rfl, tildeTensorIso_hom_tmul,
    tildeTensorIso_hom_tmul]
  have h := sheafification_map_unit_apply R
    (PresheafOfModulesOfCommRing.Monoidal.tensorHom (AlgebraicGeometry.tilde.map f).val (AlgebraicGeometry.tilde.map g).val)
    (op ⊤) (TensorProduct.tmul ((AlgebraicGeometry.Spec R).toRingedSpace.presheaf.obj (op ⊤))
      ((AlgebraicGeometry.tilde.toOpen M ⊤).hom m) ((AlgebraicGeometry.tilde.toOpen N ⊤).hom n))
  refine (congrArg (fun z ↦ ((Stacks.SheafOfModules.Tensor.sheafificationForgetAdjunction
      (specRingSheaf R)).unit.app (specTensorPresheaf R (AlgebraicGeometry.tilde M') (AlgebraicGeometry.tilde N'))).app (op ⊤) z)
    ?_).trans h.symm
  rw [← tilde_map_toOpen_top, ← tilde_map_toOpen_top]
  rfl

end AlgebraicGeometry

end
end Stacks
