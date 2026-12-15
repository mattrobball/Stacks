module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DifferentialsPresheafFunctorial
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedSpaceDifferentials
public import StacksFrontier.Topology.Sheaves.Functors.Module.RingedSpace
public import StacksFrontier.Topology.Sheaves.Modules.Differentials
public import StacksFrontier.Topology.Sheaves.Modules.Differentials.InverseImage
import StacksCore.Tactic.StacksAttribute

/-!
# Functoriality of differentials on ringed spaces

A commutative square of ringed spaces
```
  X' --f--> X
  |h'       |h
  v         v
  S' --g--> S
```
induces a canonical morphism from the pullback of the relative differentials of `h` to the
relative differentials of `h'`. It is uniquely determined by carrying the differential of a
local section to the differential of its pullback.

## Main definitions

* `AlgebraicGeometry.SheafOfModules.compositeDerivation`: the relative derivation obtained
  from the upper-left corner of the square.
* `AlgebraicGeometry.SheafOfModules.pushforwardDifferentialMap`: the canonical morphism
  `Ω_{X/S} ⟶ f_* Ω_{X'/S'}`.
* `AlgebraicGeometry.SheafOfModules.IsDifferentialMap`: compatibility of a morphism of
  relative differentials with the universal derivations.
* `AlgebraicGeometry.SheafOfModules.differentialMap`: the canonical morphism
  `f^* Ω_{X/S} ⟶ Ω_{X'/S'}`.
* `AlgebraicGeometry.SheafOfModules.inverseImageToPullback`: the canonical morphism from the
  inverse image of a module to the restriction of its extension of scalars.
* `AlgebraicGeometry.SheafOfModules.inverseImageDifferentialMap`: the composite
  `f⁻¹Ω_{X/S} ⟶ f^*Ω_{X/S} ⟶ Ω_{X'/S'}` of the tensor-unit map with the canonical morphism.

## Main results

* `AlgebraicGeometry.SheafOfModules.existsUnique_compositeDerivation`: the composite of the
  structural ring map with the pushforward of the universal derivation is the unique relative
  derivation with the expected value on local sections.
* `AlgebraicGeometry.SheafOfModules.existsUnique_differentialMap`: existence and uniqueness
  of the canonical morphism of differentials.
* `AlgebraicGeometry.SheafOfModules.differentialMap_adjoint`: the pullback description and
  the pushforward description of that morphism correspond under the adjunction.

## Implementation notes

The characterizing condition is stated on the adjoint morphism into the pushforward of the
differentials, which simultaneously pins down the pullback and the pushforward descriptions.
The inverse-image description is a morphism of modules over `f⁻¹𝒪_X`, with the target carrying
its scalars restricted along `f⁻¹𝒪_X ⟶ 𝒪_{X'}`. `inverseImageDifferentialMap` is defined
through the canonical morphism; the map that Stacks builds independently from Tags 08RR and
08RS, and its agreement with the canonical morphism, are in
`StacksFrontier.Topology.Sheaves.Modules.Differentials.InverseImageFunctoriality`.

The structural morphism `h⁻¹ 𝒪_S ⟶ 𝒪_X` and the comorphism `𝒪_S ⟶ h_* 𝒪_X` it is adjoint to
are `Stacks.Sheaves.RingedSpaceDifferentials.inverseImageStructureMap` and
`Stacks.Sheaves.RingedSpaceDifferentials.structureSheafMap`; only those two names are opened
from that namespace, so the differentials vocabulary of this file stays unambiguously in
`AlgebraicGeometry.SheafOfModules`.

Where the two spellings `(f ≫ g).base` and `f.base ≫ g.base` of a composite continuous map
meet, they are definitionally equal, so the comparison morphisms are stated without a
transport; a transport is used only across the genuinely non-trivial commutativity hypothesis
of the square.

## References

* [Stacks Project, Tag 08RU](https://stacks.math.columbia.edu/tag/08RU)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

open Stacks.Sheaves.RingedSpaceDifferentials (inverseImageStructureMap structureSheafMap)

universe u

namespace AlgebraicGeometry.SheafOfModules

/-- The inverse image functor on sheaves of commutative rings is compatible with
composition. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.SheafOfModules.pullbackCompIso {A B C : TopCat.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    TopCat.Sheaf.pullback CommRingCat (f ≫ g) ≅
      TopCat.Sheaf.pullback CommRingCat g ⋙ TopCat.Sheaf.pullback CommRingCat f :=
  Adjunction.leftAdjointUniq
    (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat (f ≫ g))
    ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat g).comp
      (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat f))

/-- Transposing a composite of structural morphisms across the inverse-image/pushforward
adjunctions is the composite of the transposes, up to the comparison of inverse images. -/
private theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.pullbackTranspose_comp {A B C : TopCat.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (F : TopCat.Sheaf CommRingCat.{u} C) (G : TopCat.Sheaf CommRingCat.{u} B)
    (H : TopCat.Sheaf CommRingCat.{u} A)
    (α : G ⟶ (TopCat.Sheaf.pushforward CommRingCat f).obj H)
    (β : F ⟶ (TopCat.Sheaf.pushforward CommRingCat g).obj G) :
    (Stacks.AlgebraicGeometry.SheafOfModules.pullbackCompIso f g).hom.app F ≫
      (TopCat.Sheaf.pullback CommRingCat f).map
        (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat g).homEquiv F G).symm β) ≫
      ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat f).homEquiv G H).symm α =
    ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat (f ≫ g)).homEquiv F H).symm
      (β ≫ (TopCat.Sheaf.pushforward CommRingCat g).map α) := by
  let a := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat (f ≫ g)
  let b := (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat g).comp
    (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat f)
  have hi := Adjunction.homEquiv_leftAdjointUniq_hom_app a b F
  apply (a.homEquiv F H).injective
  rw [a.homEquiv_naturality_right]
  change a.homEquiv F _ ((Adjunction.leftAdjointUniq a b).hom.app F) ≫ _ = _
  rw [hi]
  change b.homEquiv F H _ = _
  rw [Adjunction.comp_homEquiv]
  simp only [Equiv.trans_apply]
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  simp [a]
  rfl

/-- The structural morphism is compatible with composition, through the comparison of
inverse images. -/
private theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.inverseImageStructureMap_comp {A B C : RingedSpace.{u, u}} (f : A ⟶ B)
    (g : B ⟶ C) :
    (Stacks.AlgebraicGeometry.SheafOfModules.pullbackCompIso f.hom.base g.hom.base).hom.app C.sheaf ≫
        (TopCat.Sheaf.pullback CommRingCat f.hom.base).map (inverseImageStructureMap g) ≫
        inverseImageStructureMap f =
      inverseImageStructureMap (f ≫ g) := by
  have hcomp : structureSheafMap g ≫
      (TopCat.Sheaf.pushforward CommRingCat g.hom.base).map (structureSheafMap f) =
      structureSheafMap (f ≫ g) := rfl
  have h := Stacks.AlgebraicGeometry.SheafOfModules.pullbackTranspose_comp f.hom.base g.hom.base C.sheaf B.sheaf A.sheaf
    (structureSheafMap f) (structureSheafMap g)
  exact h.trans (congrArg (fun q => ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat
    (f.hom.base ≫ g.hom.base)).homEquiv C.sheaf A.sheaf).symm q) hcomp)

/-- The underlying continuous maps of a commutative square of ringed spaces commute. -/
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.comp_base_eq_of_comp_eq {X' X S' S : RingedSpace.{u, u}} (f : X' ⟶ X) (h : X ⟶ S)
    (h' : X' ⟶ S') (g : S' ⟶ S) (hcomm : f ≫ h = h' ≫ g) :
    f.hom.base ≫ h.hom.base = h'.hom.base ≫ g.hom.base := by
  simpa only [AlgebraicGeometry.SheafedSpace.comp_hom_base] using
    congrArg (fun q => q.hom.base) hcomm

/-- The base-change morphism `f⁻¹h⁻¹𝒪_S ⟶ h'⁻¹𝒪_{S'}` of a commutative square. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.SheafOfModules.inverseImageBaseChangeMap {X' X S' S : RingedSpace.{u, u}}
    (f : X' ⟶ X) (h : X ⟶ S) (h' : X' ⟶ S') (g : S' ⟶ S) (hcomm : f ≫ h = h' ≫ g) :
    (TopCat.Sheaf.pullback CommRingCat f.hom.base).obj
        ((TopCat.Sheaf.pullback CommRingCat h.hom.base).obj S.sheaf) ⟶
      (TopCat.Sheaf.pullback CommRingCat h'.hom.base).obj S'.sheaf :=
  (Stacks.AlgebraicGeometry.SheafOfModules.pullbackCompIso f.hom.base h.hom.base).inv.app S.sheaf ≫
    eqToHom (congrArg (fun q : X'.carrier ⟶ S.carrier =>
      (TopCat.Sheaf.pullback CommRingCat q).obj S.sheaf)
      (Stacks.AlgebraicGeometry.SheafOfModules.comp_base_eq_of_comp_eq f h h' g hcomm)) ≫
    (Stacks.AlgebraicGeometry.SheafOfModules.pullbackCompIso h'.hom.base g.hom.base).hom.app S.sheaf ≫
    (TopCat.Sheaf.pullback CommRingCat h'.hom.base).map (inverseImageStructureMap g)

/-- The transpose of `inverseImageBaseChangeMap` across the adjunction for `f`. -/
private noncomputable def _root_.Stacks.AlgebraicGeometry.SheafOfModules.inverseImageBaseChangeStructureMap
    {X' X S' S : RingedSpace.{u, u}}
    (f : X' ⟶ X) (h : X ⟶ S) (h' : X' ⟶ S') (g : S' ⟶ S) (hcomm : f ≫ h = h' ≫ g) :
    (TopCat.Sheaf.pullback CommRingCat h.hom.base).obj S.sheaf ⟶
      (TopCat.Sheaf.pushforward CommRingCat f.hom.base).obj
        ((TopCat.Sheaf.pullback CommRingCat h'.hom.base).obj S'.sheaf) :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat f.hom.base).homEquiv _ _)
    (Stacks.AlgebraicGeometry.SheafOfModules.inverseImageBaseChangeMap f h h' g hcomm)

/-- The structural morphism transports along an equality of morphisms of ringed spaces. -/
private theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.inverseImageStructureMap_cast {X S : RingedSpace.{u, u}} (p q : X ⟶ S)
    (hpq : p = q) :
    eqToHom (congrArg (fun b : X.carrier ⟶ S.carrier =>
      (TopCat.Sheaf.pullback CommRingCat b).obj S.sheaf)
      (congrArg (fun k : X ⟶ S => k.hom.base) hpq)) ≫
        inverseImageStructureMap q = inverseImageStructureMap p := by
  cases hpq
  rfl

/-- The square of sheaves of commutative rings on `X'` attached to a commutative square of
ringed spaces commutes:
```
  f⁻¹h⁻¹𝒪_S ---> f⁻¹𝒪_X
      |             |
      v             v
  h'⁻¹𝒪_{S'} --->  𝒪_{X'}
```
-/
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.inverseImageBaseChangeMap_comm {X' X S' S : RingedSpace.{u, u}}
    (f : X' ⟶ X) (h : X ⟶ S) (h' : X' ⟶ S') (g : S' ⟶ S) (hcomm : f ≫ h = h' ≫ g) :
    (TopCat.Sheaf.pullback CommRingCat f.hom.base).map (inverseImageStructureMap h) ≫
        inverseImageStructureMap f =
      Stacks.AlgebraicGeometry.SheafOfModules.inverseImageBaseChangeMap f h h' g hcomm ≫ inverseImageStructureMap h' := by
  refine (cancel_epi ((Stacks.AlgebraicGeometry.SheafOfModules.pullbackCompIso f.hom.base h.hom.base).hom.app S.sheaf)).mp ?_
  rw [Stacks.AlgebraicGeometry.SheafOfModules.inverseImageStructureMap_comp f h]
  dsimp only [Stacks.AlgebraicGeometry.SheafOfModules.inverseImageBaseChangeMap]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [Stacks.AlgebraicGeometry.SheafOfModules.inverseImageStructureMap_comp h' g]
  exact (Stacks.AlgebraicGeometry.SheafOfModules.inverseImageStructureMap_cast (f ≫ h) (h' ≫ g) hcomm).symm

/-- The base-change morphism of a commutative square makes the square of structural
morphisms commute. -/
private theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.inverseImageBaseChangeStructureMap_compat {X' X S' S : RingedSpace.{u, u}}
    (f : X' ⟶ X) (h : X ⟶ S) (h' : X' ⟶ S') (g : S' ⟶ S) (hcomm : f ≫ h = h' ≫ g) :
    inverseImageStructureMap h ≫ structureSheafMap f =
    Stacks.AlgebraicGeometry.SheafOfModules.inverseImageBaseChangeStructureMap f h h' g hcomm ≫
        (TopCat.Sheaf.pushforward CommRingCat f.hom.base).map
          (inverseImageStructureMap h') := by
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat f.hom.base
  let E := adj.homEquiv ((TopCat.Sheaf.pullback CommRingCat h.hom.base).obj S.sheaf)
    X'.sheaf
  apply E.symm.injective
  have hleft : E.symm (inverseImageStructureMap h ≫ structureSheafMap f) =
      (TopCat.Sheaf.pullback CommRingCat f.hom.base).map
        (inverseImageStructureMap h) ≫ inverseImageStructureMap f :=
    adj.homEquiv_naturality_left_symm (inverseImageStructureMap h)
      (structureSheafMap f)
  have hright : E.symm (Stacks.AlgebraicGeometry.SheafOfModules.inverseImageBaseChangeStructureMap f h h' g hcomm ≫
      (TopCat.Sheaf.pushforward CommRingCat f.hom.base).map
        (inverseImageStructureMap h')) =
      Stacks.AlgebraicGeometry.SheafOfModules.inverseImageBaseChangeMap f h h' g hcomm ≫ inverseImageStructureMap h' := by
    calc
      _ = (adj.homEquiv ((TopCat.Sheaf.pullback CommRingCat h.hom.base).obj S.sheaf)
            ((TopCat.Sheaf.pullback CommRingCat h'.hom.base).obj S'.sheaf)).symm
            (Stacks.AlgebraicGeometry.SheafOfModules.inverseImageBaseChangeStructureMap f h h' g hcomm) ≫
          inverseImageStructureMap h' :=
        adj.homEquiv_naturality_right_symm
          (Stacks.AlgebraicGeometry.SheafOfModules.inverseImageBaseChangeStructureMap f h h' g hcomm)
          (inverseImageStructureMap h')
      _ = _ := by
        congr 1
        simp [Stacks.AlgebraicGeometry.SheafOfModules.inverseImageBaseChangeStructureMap, adj]
  rw [hleft, hright]
  exact Stacks.AlgebraicGeometry.SheafOfModules.inverseImageBaseChangeMap_comm f h h' g hcomm

/-- The composite of `f^♯` with the pushforward of the universal derivation is an
`S`-derivation, and it is the unique one whose value on every local section `a` is the
universal derivation of `f^♯ a`. -/
@[stacks 08RU "composite derivation"]
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.existsUnique_compositeDerivation {X' X S' S : RingedSpace.{u, u}}
    (f : X' ⟶ X) (h : X ⟶ S) (h' : X' ⟶ S') (g : S' ⟶ S)
    (hcomm : f ≫ h = h' ≫ g) :
    ∃! D : Stacks.AlgebraicGeometry.SheafOfModules.SheafDerivation (inverseImageStructureMap h)
      ((Stacks.RingedSpaceModuleAdjunction.modulePushforward f).obj
        (Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentials (inverseImageStructureMap h'))),
      ∀ (U : Opens X.carrier) (a : X.presheaf.obj (.op U)),
        D.d a = (Stacks.AlgebraicGeometry.SheafOfModules.universalDerivation
          (inverseImageStructureMap h')).d ((f.hom.c.app (.op U)).hom a) := by
  let M' := Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentials (inverseImageStructureMap h')
  have hsq' := congrArg (fun q => q.hom)
    (Stacks.AlgebraicGeometry.SheafOfModules.inverseImageBaseChangeStructureMap_compat f h h' g hcomm)
  let φ := (structureSheafMap f).hom
  let ψ := (Stacks.AlgebraicGeometry.SheafOfModules.inverseImageBaseChangeStructureMap f h h' g hcomm).hom
  let ι' := ((TopCat.Sheaf.pushforward CommRingCat f.hom.base).map
    (inverseImageStructureMap h')).hom
  let Ωpush := PresheafOfModules.pushforward₀OfCommRingCat
    (Opens.map f.hom.base) X'.presheaf |>.obj M'.val
  let dpush : PresheafOfModulesOfCommRing.Derivation (F := 𝟭 (Opens X.carrier)) Ωpush ι' := {
    d := fun {U} => (Stacks.AlgebraicGeometry.SheafOfModules.universalDerivation
      (inverseImageStructureMap h')).d (X := (Opens.map f.hom.base).op.obj U)
    d_mul {U} a b := (Stacks.AlgebraicGeometry.SheafOfModules.universalDerivation (inverseImageStructureMap h')).d_mul
      (X := (Opens.map f.hom.base).op.obj U) a b
    d_map i a := (Stacks.AlgebraicGeometry.SheafOfModules.universalDerivation (inverseImageStructureMap h')).d_map
      ((Opens.map f.hom.base).op.map i) a
    d_app {U} a := (Stacks.AlgebraicGeometry.SheafOfModules.universalDerivation (inverseImageStructureMap h')).d_app
      (X := (Opens.map f.hom.base).op.obj U) a
  }
  let D : Stacks.AlgebraicGeometry.SheafOfModules.SheafDerivation (inverseImageStructureMap h)
      ((Stacks.RingedSpaceModuleAdjunction.modulePushforward f).obj M') := by
    change PresheafOfModulesOfCommRing.Derivation' ((PresheafOfModules.restrictScalars
      (Functor.whiskerRight φ (forget₂ CommRingCat RingCat))).obj Ωpush)
        (inverseImageStructureMap h).hom
    exact Stacks.SheafDifferentials.compDeriv dpush φ ψ hsq'
  refine ⟨D, ?_, ?_⟩
  · intro U a
    change (Stacks.SheafDifferentials.compDeriv dpush φ ψ
      hsq').d a = _
    exact Stacks.SheafDifferentials.compDeriv_d dpush φ ψ
      hsq' (U := .op U) a
  · intro D' hD'
    apply PresheafOfModulesOfCommRing.Derivation.ext
    ext U a
    change D'.d a = (Stacks.SheafDifferentials.compDeriv dpush φ ψ
      hsq').d a
    rw [hD' U.unop a]
    exact (Stacks.SheafDifferentials.compDeriv_d dpush φ ψ
      hsq' (U := U) a).symm

/-- The relative derivation obtained from the upper-left corner of the square. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.SheafOfModules.compositeDerivation {X' X S' S : RingedSpace.{u, u}}
    (f : X' ⟶ X) (h : X ⟶ S) (h' : X' ⟶ S') (g : S' ⟶ S) (hcomm : f ≫ h = h' ≫ g) :
    Stacks.AlgebraicGeometry.SheafOfModules.SheafDerivation (inverseImageStructureMap h)
      ((Stacks.RingedSpaceModuleAdjunction.modulePushforward f).obj
        (Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentials (inverseImageStructureMap h'))) :=
  Classical.choose (Stacks.AlgebraicGeometry.SheafOfModules.existsUnique_compositeDerivation f h h' g hcomm)

/-- The composite derivation takes the expected value on local sections. -/
private theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.compositeDerivation_d {X' X S' S : RingedSpace.{u, u}}
    (f : X' ⟶ X) (h : X ⟶ S) (h' : X' ⟶ S') (g : S' ⟶ S) (hcomm : f ≫ h = h' ≫ g)
    (U : Opens X.carrier) (a : X.presheaf.obj (.op U)) :
    (Stacks.AlgebraicGeometry.SheafOfModules.compositeDerivation f h h' g hcomm).d a = (Stacks.AlgebraicGeometry.SheafOfModules.universalDerivation
      (inverseImageStructureMap h')).d ((f.hom.c.app (.op U)).hom a) :=
  (Classical.choose_spec (Stacks.AlgebraicGeometry.SheafOfModules.existsUnique_compositeDerivation f h h' g hcomm)).1 U a

/-- The universal map `Ω_{X/S} ⟶ f_* Ω_{X'/S'}`. -/
@[stacks 08RU "map to pushforward differentials"]
noncomputable def _root_.Stacks.AlgebraicGeometry.SheafOfModules.pushforwardDifferentialMap {X' X S' S : RingedSpace.{u, u}}
    (f : X' ⟶ X) (h : X ⟶ S) (h' : X' ⟶ S') (g : S' ⟶ S) (hcomm : f ≫ h = h' ≫ g) :
    Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentials (inverseImageStructureMap h) ⟶
      (Stacks.RingedSpaceModuleAdjunction.modulePushforward f).obj
        (Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentials (inverseImageStructureMap h')) :=
  Classical.choose ((Stacks.AlgebraicGeometry.SheafOfModules.universalDerivation_isUniversal
    (inverseImageStructureMap h)) _ (Stacks.AlgebraicGeometry.SheafOfModules.compositeDerivation f h h' g hcomm))

/-- A map of relative differentials is compatible with universal derivations on
each open subset of the target space. -/
def _root_.Stacks.AlgebraicGeometry.SheafOfModules.IsDifferentialMap {X' X S' S : RingedSpace.{u, u}} (f : X' ⟶ X) (h : X ⟶ S)
    (h' : X' ⟶ S')
    (c : (Stacks.RingedSpaceModuleAdjunction.modulePullback f).obj
      (Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentials (inverseImageStructureMap h)) ⟶
        Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentials (inverseImageStructureMap h')) : Prop :=
  ∀ (U : Opens X.carrier) (a : X.presheaf.obj (.op U)),
    (((Stacks.RingedSpaceModuleAdjunction.homEquiv f
      (Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentials (inverseImageStructureMap h'))
      (Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentials (inverseImageStructureMap h))) c).val.app (.op U)).hom
        ((Stacks.AlgebraicGeometry.SheafOfModules.universalDerivation (inverseImageStructureMap h)).d a) =
      (Stacks.AlgebraicGeometry.SheafOfModules.universalDerivation (inverseImageStructureMap h')).d
        ((f.hom.c.app (.op U)).hom a)

/-- The canonical morphism of differentials for a commutative square of ringed spaces exists
and is uniquely determined by its action on differentials of local sections. -/
@[stacks 08RU "canonical map and uniqueness", ega "IV 16.4.3" "(16.4.3.6),(16.4.3.7)"]
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.existsUnique_differentialMap {X' X S' S : RingedSpace.{u, u}}
    (f : X' ⟶ X) (h : X ⟶ S) (h' : X' ⟶ S') (g : S' ⟶ S)
    (hcomm : f ≫ h = h' ≫ g) :
    ∃! c : (Stacks.RingedSpaceModuleAdjunction.modulePullback f).obj
        (Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentials (inverseImageStructureMap h)) ⟶
      Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentials (inverseImageStructureMap h'),
      Stacks.AlgebraicGeometry.SheafOfModules.IsDifferentialMap f h h' c := by
  let Ω := Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentials (inverseImageStructureMap h)
  let Ω' := Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentials (inverseImageStructureMap h')
  let d := Stacks.AlgebraicGeometry.SheafOfModules.universalDerivation (inverseImageStructureMap h)
  let D := Stacks.AlgebraicGeometry.SheafOfModules.compositeDerivation f h h' g hcomm
  let e := Stacks.RingedSpaceModuleAdjunction.homEquiv f Ω' Ω
  obtain ⟨m, hm, hmunique⟩ := Stacks.AlgebraicGeometry.SheafOfModules.universalDerivation_isUniversal
    (inverseImageStructureMap h) ((Stacks.RingedSpaceModuleAdjunction.modulePushforward f).obj Ω') D
  let c := e.symm m
  have hc : e c = m := Equiv.apply_symm_apply e m
  refine ⟨c, ?_, ?_⟩
  · intro U a
    have hfac' : (m.val.app (.op U)).hom (d.d a) = D.d a := congrArg (fun δ : Stacks.AlgebraicGeometry.SheafOfModules.SheafDerivation
        (inverseImageStructureMap h) ((Stacks.RingedSpaceModuleAdjunction.modulePushforward f).obj Ω') =>
          δ.d a) hm
    have hcomp := Stacks.AlgebraicGeometry.SheafOfModules.compositeDerivation_d f h h' g hcomm U a
    change (((e c).val.app (.op U)).hom) (d.d a) =
      (Stacks.AlgebraicGeometry.SheafOfModules.universalDerivation (inverseImageStructureMap h')).d
        ((f.hom.c.app (.op U)).hom a)
    rw [hc]
    exact hfac'.trans hcomp
  · intro c' hc'
    have hfac' : d.postcomp (e c').val = D := by
      ext U a
      have hc := hc' U.unop a
      change ((e c').val.app U).hom (d.d a) = D.d a
      exact hc.trans (Stacks.AlgebraicGeometry.SheafOfModules.compositeDerivation_d f h h' g hcomm U.unop a).symm
    exact e.injective ((hmunique (e c') hfac').trans hc.symm)

/-- The canonical map `f^* Ω_{X/S} ⟶ Ω_{X'/S'}`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.SheafOfModules.differentialMap {X' X S' S : RingedSpace.{u, u}}
    (f : X' ⟶ X) (h : X ⟶ S) (h' : X' ⟶ S') (g : S' ⟶ S) (hcomm : f ≫ h = h' ≫ g) :
    (Stacks.RingedSpaceModuleAdjunction.modulePullback f).obj
      (Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentials (inverseImageStructureMap h)) ⟶
        Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentials (inverseImageStructureMap h') :=
  Classical.choose (Stacks.AlgebraicGeometry.SheafOfModules.existsUnique_differentialMap f h h' g hcomm)

/-- The pullback map on differentials is adjoint to the canonical map into
pushforward differentials. -/
@[stacks 08RU "agreement under adjunction"]
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.differentialMap_adjoint {X' X S' S : RingedSpace.{u, u}}
    (f : X' ⟶ X) (h : X ⟶ S) (h' : X' ⟶ S') (g : S' ⟶ S)
    (hcomm : f ≫ h = h' ≫ g) :
    (Stacks.RingedSpaceModuleAdjunction.homEquiv f
      (Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentials (inverseImageStructureMap h'))
      (Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentials (inverseImageStructureMap h)))
        (Stacks.AlgebraicGeometry.SheafOfModules.differentialMap f h h' g hcomm) =
      Stacks.AlgebraicGeometry.SheafOfModules.pushforwardDifferentialMap f h h' g hcomm := by
  let Ω := Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentials (inverseImageStructureMap h)
  let Ω' := Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentials (inverseImageStructureMap h')
  let d := Stacks.AlgebraicGeometry.SheafOfModules.universalDerivation (inverseImageStructureMap h)
  let D := Stacks.AlgebraicGeometry.SheafOfModules.compositeDerivation f h h' g hcomm
  have hfactor : d.postcomp (Stacks.AlgebraicGeometry.SheafOfModules.pushforwardDifferentialMap f h h' g hcomm).val = D := by
    dsimp [D, Stacks.AlgebraicGeometry.SheafOfModules.pushforwardDifferentialMap]
    exact (Classical.choose_spec ((Stacks.AlgebraicGeometry.SheafOfModules.universalDerivation_isUniversal
      (inverseImageStructureMap h)) _ (Stacks.AlgebraicGeometry.SheafOfModules.compositeDerivation f h h' g hcomm))).1
  have hAdjFactor : d.postcomp ((Stacks.RingedSpaceModuleAdjunction.homEquiv f Ω' Ω)
        (Stacks.AlgebraicGeometry.SheafOfModules.differentialMap f h h' g hcomm)).val = D := by
    ext U a
    have hmap := (Classical.choose_spec
      (Stacks.AlgebraicGeometry.SheafOfModules.existsUnique_differentialMap f h h' g hcomm)).1 U.unop a
    change (((Stacks.RingedSpaceModuleAdjunction.homEquiv f Ω' Ω)
      (Stacks.AlgebraicGeometry.SheafOfModules.differentialMap f h h' g hcomm)).val.app U).hom
      (d.d a) = D.d a
    simpa only [Stacks.AlgebraicGeometry.SheafOfModules.differentialMap, Stacks.AlgebraicGeometry.SheafOfModules.IsDifferentialMap, Ω, Ω', d] using
      (hmap.trans (Stacks.AlgebraicGeometry.SheafOfModules.compositeDerivation_d f h h' g hcomm U.unop a).symm)
  have hu := (Classical.choose_spec ((Stacks.AlgebraicGeometry.SheafOfModules.universalDerivation_isUniversal
    (inverseImageStructureMap h)) _ D)).2
  exact (hu _ hAdjFactor).trans (hu _ hfactor).symm

/-- The canonical map `Ω_{X/S} ⟶ Ω_{X/Y}` of a composable pair `X ⟶ Y ⟶ S`, obtained from
the canonical map of the square whose horizontal edges are the identity of `X` and `g`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.SheafOfModules.toRelativeDifferentials {X Y S : RingedSpace.{u, u}} (f : X ⟶ Y)
    (g : Y ⟶ S) :
    Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentials (inverseImageStructureMap (f ≫ g)) ⟶
      Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentials (inverseImageStructureMap f) :=
  ((_root_.SheafOfModules.pullbackId (Stacks.structureSheafRing X)).inv.app
      (Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentials (inverseImageStructureMap (f ≫ g)))) ≫
    Stacks.AlgebraicGeometry.SheafOfModules.differentialMap (𝟙 X) (f ≫ g) f g (by simp)

/-- The structural homomorphism `f⁻¹𝒪_X ⟶ 𝒪_{X'}` after forgetting commutativity. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.SheafOfModules.inverseImageStructureRingMap {X' X : RingedSpace.{u, u}} (f : X' ⟶ X) :
    Stacks.AlgebraicGeometry.SheafOfModules.underlyingRingSheaf ((TopCat.Sheaf.pullback CommRingCat f.hom.base).obj X.sheaf) ⟶
      Stacks.structureSheafRing X' :=
  (CategoryTheory.sheafCompose (Opens.grothendieckTopology X'.carrier)
    (forget₂ CommRingCat.{u} RingCat.{u})).map
    (inverseImageStructureMap f)

/-- `Ω_{X'/S'}` viewed as a module over `f⁻¹𝒪_X`. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.SheafOfModules.inverseImageDifferentialTarget {X' X S' : RingedSpace.{u, u}}
    (f : X' ⟶ X) (h' : X' ⟶ S') :
    _root_.SheafOfModules.{u} (Stacks.AlgebraicGeometry.SheafOfModules.underlyingRingSheaf
      ((TopCat.Sheaf.pullback CommRingCat f.hom.base).obj X.sheaf)) :=
  (_root_.SheafOfModules.restrictScalars (Stacks.AlgebraicGeometry.SheafOfModules.inverseImageStructureRingMap f)).obj
    (Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentials (inverseImageStructureMap h'))

/-- The inverse-image structural morphism of sheaves of rings is the pushforward transpose of
the structure morphism of `f`. -/
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.inverseImageRingHom_comp_structureSheafHom {X' X : RingedSpace.{u, u}}
    (f : X' ⟶ X) :
    Stacks.AlgebraicGeometry.SheafOfModules.inverseImageRingHom f.hom.base X.sheaf ≫
      ((Stacks.RingedSpaceModuleAdjunction.opensMap f).sheafPushforwardContinuous RingCat
        (Opens.grothendieckTopology X.carrier)
        (Opens.grothendieckTopology X'.carrier)).map (Stacks.AlgebraicGeometry.SheafOfModules.inverseImageStructureRingMap f) =
      Stacks.RingedSpaceModuleAdjunction.structureSheafHom f := by
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat f.hom.base
  have hcomm :
      adj.unit.app X.sheaf ≫
        (TopCat.Sheaf.pushforward CommRingCat f.hom.base).map
          (inverseImageStructureMap f) =
        ObjectProperty.homMk f.hom.c := by
    let E := adj.homEquiv X.sheaf X'.sheaf
    have hn := adj.homEquiv_naturality_right (𝟙 _) (inverseImageStructureMap f)
    rw [adj.homEquiv_id] at hn
    have hmap : E (inverseImageStructureMap f) = ObjectProperty.homMk f.hom.c := by
      dsimp [E]
      rw [inverseImageStructureMap]
      exact Equiv.apply_symm_apply _ _
    have h1 : adj.unit.app X.sheaf ≫
          (TopCat.Sheaf.pushforward CommRingCat f.hom.base).map
            (inverseImageStructureMap f) = E (𝟙 _ ≫ inverseImageStructureMap f) := hn.symm
    have h2 : E (𝟙 _ ≫ inverseImageStructureMap f) = E (inverseImageStructureMap f) :=
      congrArg E (Category.id_comp (inverseImageStructureMap f))
    exact h1.trans (h2.trans hmap)
  apply Sheaf.hom_ext
  ext U a
  have hU := congrArg (fun m => m.hom.app U) hcomm
  change (adj.unit.app X.sheaf).hom.app U ≫
      ((TopCat.Sheaf.pushforward CommRingCat f.hom.base).map
        (inverseImageStructureMap f)).hom.app U =
    (structureSheafMap f).hom.app U at hU
  have hUa := congrArg (fun q : CommRingCat.Hom _ _ => q.hom a) hU
  simp only [TopCat.Sheaf.pushforward_map, TopCat.Sheaf.pushforward_obj_val,
    TopCat.Presheaf.pushforward_map_app', TopCat.Presheaf.pushforward_obj_obj,
    structureSheafMap] at hUa
  change ((((inverseImageStructureMap f).hom.app
      ((Opens.map f.hom.base).op.obj U)).hom)
        (((adj.unit.app X.sheaf).hom.app U).hom a)) =
    ((f.hom.c.app U).hom a)
  exact hUa

/-- The canonical morphism from the inverse image of a module to the restriction of its
extension of scalars is characterized on local sections coming from the module. These
sections locally generate the inverse-image sheaf. -/
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.existsUnique_inverseImageToPullback {X' X : RingedSpace.{u, u}} (f : X' ⟶ X)
    (M : _root_.SheafOfModules.{u} (Stacks.structureSheafRing X)) :
    ∃! t : Stacks.AlgebraicGeometry.SheafOfModules.inverseImageModule f.hom.base X.sheaf M ⟶
      (_root_.SheafOfModules.restrictScalars (Stacks.AlgebraicGeometry.SheafOfModules.inverseImageStructureRingMap f)).obj
        ((Stacks.RingedSpaceModuleAdjunction.modulePullback f).obj M),
      ∀ (U : Opens X.carrier) (a : M.val.obj (.op U)),
        (t.val.app (.op ((Opens.map f.hom.base).obj U))).hom
          (((Stacks.AlgebraicGeometry.SheafOfModules.inverseImageModuleUnit f.hom.base X.sheaf M).val.app (.op U)).hom a) =
          (((Stacks.RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction f).unit.app
            M).val.app (.op U)).hom a := by
  let α := Stacks.AlgebraicGeometry.SheafOfModules.inverseImageRingHom f.hom.base X.sheaf
  let γ := Stacks.AlgebraicGeometry.SheafOfModules.inverseImageStructureRingMap f
  let β := Stacks.RingedSpaceModuleAdjunction.structureSheafHom f
  have hcompat : α ≫
      ((Stacks.RingedSpaceModuleAdjunction.opensMap f).sheafPushforwardContinuous RingCat
        (Opens.grothendieckTopology X.carrier)
        (Opens.grothendieckTopology X'.carrier)).map γ = β :=
    Stacks.AlgebraicGeometry.SheafOfModules.inverseImageRingHom_comp_structureSheafHom f
  let _ : (PresheafOfModules.pushforward α.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  let _ : (_root_.SheafOfModules.pushforward α).IsRightAdjoint :=
    _root_.SheafOfModules.instIsRightAdjointPushforward α
  let P := (Stacks.RingedSpaceModuleAdjunction.modulePullback f).obj M
  let N := (_root_.SheafOfModules.restrictScalars γ).obj P
  let Q := (Stacks.RingedSpaceModuleAdjunction.modulePushforward f).obj P
  let R := (_root_.SheafOfModules.pushforward α).obj N
  let κval : Q.val ⟶ R.val := {
    app := fun U => by
      let V := (Opens.map f.hom.base).op.obj U
      have hgf' : (β.hom.app U).hom =
          (γ.hom.app V).hom.comp (α.hom.app U).hom := by
        ext r
        exact congrArg (fun φ => (φ.hom.app U) r) hcompat.symm
      exact (ModuleCat.restrictScalarsComp'App (α.hom.app U).hom
        (γ.hom.app V).hom (β.hom.app U).hom hgf' (P.val.obj V)).hom
    naturality := by
      intro U V i
      ext x
      rfl
  }
  let κ : Q ⟶ R := (_root_.SheafOfModules.fullyFaithfulForget _).preimage κval
  let ηβ := (Stacks.RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction f).unit.app M
  let ηα := Stacks.AlgebraicGeometry.SheafOfModules.inverseImageModuleUnit f.hom.base X.sheaf M
  let adjα := _root_.SheafOfModules.pullbackPushforwardAdjunction α
  let transposed := ηβ ≫ κ
  let t := (adjα.homEquiv M N).symm transposed
  have hκ (U : (Opens X.carrier)ᵒᵖ) (x : Q.val.obj U) :
      (κ.val.app U).hom x = x := by
    change (κval.app U).hom x = x
    simp [κval]
    rfl
  have ht : (adjα.homEquiv M N) t = transposed := Equiv.apply_symm_apply _ _
  have hη : ηα = adjα.unit.app M := by
    dsimp [ηα, Stacks.AlgebraicGeometry.SheafOfModules.inverseImageModuleUnit, adjα, Stacks.AlgebraicGeometry.SheafOfModules.inverseImageModule]
  have hunit (s : _) : (adjα.homEquiv M N) s =
      ηα ≫ (_root_.SheafOfModules.pushforward α).map s := by
    rw [hη]
    exact Adjunction.homEquiv_unit adjα (X := M) (Y := N) s
  have htrans : ηα ≫ (_root_.SheafOfModules.pushforward α).map t = transposed :=
    (hunit t).symm.trans ht
  refine ⟨t, ?_, ?_⟩
  · intro U a
    have hcomp := congrArg (fun φ => (φ.val.app (.op U)).hom a) htrans
    change (((ηα.val.app (.op U) ≫
          ((_root_.SheafOfModules.pushforward α).map t).val.app (.op U)).hom) a) =
      ((ηβ.val.app (.op U) ≫ κ.val.app (.op U)).hom) a at hcomp
    rw [ModuleCat.hom_comp, LinearMap.comp_apply] at hcomp
    change (t.val.app (.op ((Opens.map f.hom.base).obj U))).hom
          ((ηα.val.app (.op U)).hom a) =
        (κ.val.app (.op U)).hom ((ηβ.val.app (.op U)).hom a) at hcomp
    change (t.val.app (.op ((Opens.map f.hom.base).obj U))).hom
        ((ηα.val.app (.op U)).hom a) =
      (ηβ.val.app (.op U)).hom a
    simpa only [hκ] using hcomp
  · intro t' ht'
    have htrans' : ηα ≫ (_root_.SheafOfModules.pushforward α).map t' = transposed := by
      apply _root_.SheafOfModules.hom_ext
      apply PresheafOfModules.hom_ext
      intro U
      ext a
      change (t'.val.app (.op ((Opens.map f.hom.base).obj U.unop))).hom
          ((ηα.val.app U).hom a) = (ηβ.val.app U).hom a
      exact ht' U.unop a
    apply (adjα.homEquiv M N).injective
    exact (hunit t').trans (htrans'.trans ht.symm)

/-- The tensor-unit map from the inverse image of a module to the restriction
of its extension of scalars `f* M`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.SheafOfModules.inverseImageToPullback {X' X : RingedSpace.{u, u}} (f : X' ⟶ X)
    (M : _root_.SheafOfModules.{u} (Stacks.structureSheafRing X)) :
    Stacks.AlgebraicGeometry.SheafOfModules.inverseImageModule f.hom.base X.sheaf M ⟶
      (_root_.SheafOfModules.restrictScalars (Stacks.AlgebraicGeometry.SheafOfModules.inverseImageStructureRingMap f)).obj
        ((Stacks.RingedSpaceModuleAdjunction.modulePullback f).obj M) :=
  Classical.choose (Stacks.AlgebraicGeometry.SheafOfModules.existsUnique_inverseImageToPullback f M)

/-- The composite `f⁻¹Ω_{X/S} ⟶ f^*Ω_{X/S} ⟶ Ω_{X'/S'}` of `f⁻¹𝒪_X`-modules: the tensor-unit
map `inverseImageToPullback` followed by the canonical map `c_f = differentialMap`, the target
carrying its scalars restricted along `f⁻¹𝒪_X ⟶ 𝒪_{X'}`. It is defined through `c_f`; the map
that Stacks builds independently from Tags 08RR and 08RS is
`inverseImageDifferentialMapOfFunctoriality`, and the two agree by
`inverseImageToPullback_comp_differentialMap`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.SheafOfModules.inverseImageDifferentialMap {X' X S' S : RingedSpace.{u, u}}
    (f : X' ⟶ X) (h : X ⟶ S) (h' : X' ⟶ S') (g : S' ⟶ S) (hcomm : f ≫ h = h' ≫ g) :
    Stacks.AlgebraicGeometry.SheafOfModules.inverseImageModule f.hom.base X.sheaf
      (Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentials (inverseImageStructureMap h)) ⟶
        Stacks.AlgebraicGeometry.SheafOfModules.inverseImageDifferentialTarget f h' :=
  Stacks.AlgebraicGeometry.SheafOfModules.inverseImageToPullback f (Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentials (inverseImageStructureMap h)) ≫
    (_root_.SheafOfModules.restrictScalars (Stacks.AlgebraicGeometry.SheafOfModules.inverseImageStructureRingMap f)).map
      (Stacks.AlgebraicGeometry.SheafOfModules.differentialMap f h h' g hcomm)

/-- Unfolding `inverseImageDifferentialMap`: it is, by definition, the tensor-unit map
`f⁻¹Ω ⟶ f^*Ω` followed by `c_f`. This is a definitional restatement, not the agreement of
Tag 08RU, which is `inverseImageToPullback_comp_differentialMap`. -/
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.inverseImageDifferentialMap_eq {X' X S' S : RingedSpace.{u, u}}
    (f : X' ⟶ X) (h : X ⟶ S) (h' : X' ⟶ S') (g : S' ⟶ S) (hcomm : f ≫ h = h' ≫ g) :
    Stacks.AlgebraicGeometry.SheafOfModules.inverseImageDifferentialMap f h h' g hcomm =
      Stacks.AlgebraicGeometry.SheafOfModules.inverseImageToPullback f (Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentials (inverseImageStructureMap h)) ≫
      (_root_.SheafOfModules.restrictScalars (Stacks.AlgebraicGeometry.SheafOfModules.inverseImageStructureRingMap f)).map
        (Stacks.AlgebraicGeometry.SheafOfModules.differentialMap f h h' g hcomm) := rfl

end AlgebraicGeometry.SheafOfModules
