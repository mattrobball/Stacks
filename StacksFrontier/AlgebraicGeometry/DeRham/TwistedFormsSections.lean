module

public import StacksFrontier.AlgebraicGeometry.DeRham.FormsTensorWedge

/-!
# Local sections of the twisted de Rham terms `ℱ ⊗ Ω^q_{Y/S}`

Elementary identities for the local sections of the sheaves `ℱ ⊗_{𝒪_Y} Ω_{Y/S}` and
`ℱ ⊗_{𝒪_Y} Ω^q_{Y/S}` attached to a morphism of schemes `f : Y ⟶ S` and a sheaf of
`𝒪_Y`-modules `ℱ`, which the construction of twisted de Rham differentials consumes: local pure
tensors are additive in each factor, vanish on a zero factor and commute with restriction; the
relative exterior product `α ∧ ω` is additive and linear in the form and is the degree-one
generator on the unit form; the twisted wedge pairing is linear in its first argument; the
relative de Rham differential on local sections is additive and commutes with restriction.

## Main results

Everything lives in the namespace `AlgebraicGeometry.Scheme.Hom`.

* `twistedTmul_add_left`, `twistedTmul_add_right`, `twistedTmul_zero`, `twistedTmul_restrict`,
  `connectionTmul_add_left`, `connectionTmul_zero` — local pure tensors.
* `relativeExteriorProduct_add_right`, `relativeExteriorProduct_smul_right`,
  `relativeExteriorProduct_one` — the relative exterior product in its second argument.
* `twistedFormsWedgeSection_smul_left` — the twisted wedge pairing is `𝒪_Y`-linear in the value
  of the connection.
* `relativeDeRhamDifferentialSection_add`, `relativeDeRhamDifferentialSection_restrict` — the
  relative de Rham differential on local sections.
-/

@[expose] public section

open CategoryTheory MonoidalCategory TopologicalSpace Opposite AlgebraicGeometry
open Stacks.SheafOfModules.TensorStalkRingedSpace

universe u

noncomputable section

namespace Stacks.PullbackTensorCoherence

/-- A local pure tensor in a tensor product sheaf is linear in its first factor. -/
theorem tmul_smul_left {Z : RingedSpace.{u, u}}
    {A B : _root_.SheafOfModules.{u} (Stacks.RingedSpace.structureRingSheaf Z)}
    (U : (TopologicalSpace.Opens Z.carrier)ᵒᵖ)
    (r : (Stacks.RingedSpace.structureRingSheaf Z).obj.obj U) (a : A.val.obj U) (b : B.val.obj U) :
    letI := Stacks.PullbackGradedAlgebra.monoidalCategory Z
    Stacks.PullbackTensorCoherence.tmul Z A B U (r • a) b =
      r • Stacks.PullbackTensorCoherence.tmul Z A B U a b := by
  unfold Stacks.PullbackTensorCoherence.tmul
  rw [← TensorProduct.smul_tmul']
  exact map_smul _ _ _

end Stacks.PullbackTensorCoherence

namespace AlgebraicGeometry.Scheme.Hom



/-- A pure tensor of local sections in a sheafified tensor product is additive in the first
factor. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.toTensorSheafSection_add_tmul (X : RingedSpace.{u, u})
    (A B : _root_.SheafOfModules.{u} (Stacks.structureSheafRing X))
    (U : (TopologicalSpace.Opens X.carrier)ᵒᵖ) (a a' : A.val.obj U) (β : B.val.obj U) :
    toTensorSheafSection X A B U ((a + a') ⊗ₜ[X.presheaf.obj U] β) =
      toTensorSheafSection X A B U (a ⊗ₜ[X.presheaf.obj U] β) +
        toTensorSheafSection X A B U (a' ⊗ₜ[X.presheaf.obj U] β) := by
  simp only [Stacks.AlgebraicGeometry.Scheme.Hom.toTensorSheafSection_eq_sheafifyUnit, TensorProduct.add_tmul]
  exact map_add _ _ _

/-- Pure tensors of local sections in `ℱ ⊗ Ω_{Y/S}` are additive in the coefficient factor. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.connectionTmul_add_left {Y S : Scheme.{u}} (f : Y ⟶ S) (M : Y.Modules)
    (U : (Y.Opens)ᵒᵖ) (s s' : M.val.obj U) (α : (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials f).val.obj U) :
    Stacks.AlgebraicGeometry.Scheme.Hom.connectionTmul f M U (s + s') α = Stacks.AlgebraicGeometry.Scheme.Hom.connectionTmul f M U s α + Stacks.AlgebraicGeometry.Scheme.Hom.connectionTmul f M U s' α :=
  Stacks.AlgebraicGeometry.Scheme.Hom.toTensorSheafSection_add_tmul Y.toRingedSpace M (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials f) U s s' α

/-- Pure tensors in `ℱ ⊗ Ω^q_{Y/S}` are additive in the coefficient factor. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.twistedTmul_add_left {Y S : Scheme.{u}} (f : Y ⟶ S) (M : Y.Modules) (q : ℕ)
    (U : (Y.Opens)ᵒᵖ) (s s' : M.val.obj U) (ω : (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f (q : ℤ)).val.obj U) :
    Stacks.AlgebraicGeometry.Scheme.Hom.twistedTmul f M q U (s + s') ω = Stacks.AlgebraicGeometry.Scheme.Hom.twistedTmul f M q U s ω + Stacks.AlgebraicGeometry.Scheme.Hom.twistedTmul f M q U s' ω :=
  Stacks.AlgebraicGeometry.Scheme.Hom.toTensorSheafSection_add_tmul Y.toRingedSpace M (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f (q : ℤ)) U s s' ω

/-- Pure tensors in `ℱ ⊗ Ω^q_{Y/S}` are additive in the form factor. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.twistedTmul_add_right {Y S : Scheme.{u}} (f : Y ⟶ S) (M : Y.Modules) (q : ℕ)
    (U : (Y.Opens)ᵒᵖ) (s : M.val.obj U) (ω ω' : (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f (q : ℤ)).val.obj U) :
    Stacks.AlgebraicGeometry.Scheme.Hom.twistedTmul f M q U s (ω + ω') = Stacks.AlgebraicGeometry.Scheme.Hom.twistedTmul f M q U s ω + Stacks.AlgebraicGeometry.Scheme.Hom.twistedTmul f M q U s ω' :=
  Stacks.AlgebraicGeometry.Scheme.Hom.toTensorSheafSection_tmul_add Y.toRingedSpace M (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f (q : ℤ)) U s ω ω'

/-- Pure tensors in `ℱ ⊗ Ω^q_{Y/S}` commute with restriction. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.twistedTmul_restrict {Y S : Scheme.{u}} (f : Y ⟶ S) (M : Y.Modules) (q : ℕ)
    {U V : (Y.Opens)ᵒᵖ} (k : U ⟶ V) (s : M.val.obj U)
    (ω : (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f (q : ℤ)).val.obj U) :
    (Stacks.AlgebraicGeometry.Scheme.Hom.twistedForms f M q).val.map k (Stacks.AlgebraicGeometry.Scheme.Hom.twistedTmul f M q U s ω) =
      Stacks.AlgebraicGeometry.Scheme.Hom.twistedTmul f M q V (M.val.map k s) ((Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f (q : ℤ)).val.map k ω) :=
  (PresheafOfModules.naturality_apply
    ((Stacks.SheafOfModules.Tensor.sheafificationAdjunction
      ⟨Y.toRingedSpace.presheaf, Y.toRingedSpace.IsSheaf⟩).unit.app
        (Stacks.PresheafOfModules.tensorObj (O := Y.toRingedSpace.presheaf) M.val
          (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f (q : ℤ)).val)) k
    (s ⊗ₜ[Y.presheaf.obj U] ω)).symm

/-- The relative de Rham differential on sections commutes with restriction. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.relativeDeRhamDifferentialSection_restrict {Y S : Scheme.{u}} (f : Y ⟶ S) (q : ℕ)
    {U V : (Y.Opens)ᵒᵖ} (k : U ⟶ V) (ω : (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f (q : ℤ)).val.obj U) :
    (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f ((q + 1 : ℕ) : ℤ)).val.map k
        (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDeRhamDifferentialSection f q U ω) =
      Stacks.AlgebraicGeometry.Scheme.Hom.relativeDeRhamDifferentialSection f q V ((Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f (q : ℤ)).val.map k ω) :=
  (PresheafOfModules.naturality_apply ((Stacks.AlgebraicGeometry.Scheme.Hom.deRhamComplex f).d q (q + 1)).val k ω).symm

attribute [local instance] Stacks.PullbackGradedAlgebra.monoidalCategory in
/-- The twisted wedge pairing is linear in the value of the connection. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.twistedFormsWedgeSection_smul_left {Y S : Scheme.{u}} (f : Y ⟶ S) (M : Y.Modules) (q : ℕ)
    (U : (Y.Opens)ᵒᵖ) (c : Y.ringCatSheaf.obj.obj U)
    (η : (Stacks.AlgebraicGeometry.Scheme.Hom.moduleConnectionTarget f M).val.obj U)
    (ω : (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f (q : ℤ)).val.obj U) :
    Stacks.AlgebraicGeometry.Scheme.Hom.twistedFormsWedgeSection f M q U (c • η) ω = c • Stacks.AlgebraicGeometry.Scheme.Hom.twistedFormsWedgeSection f M q U η ω :=
  (congrArg ((Stacks.AlgebraicGeometry.Scheme.Hom.twistedFormsWedge f M q).val.app U)
    (Stacks.PullbackTensorCoherence.tmul_smul_left (A := Stacks.AlgebraicGeometry.Scheme.Hom.modulesOnRing M ⊗ Stacks.AlgebraicGeometry.Scheme.Hom.differentialsOnRing f)
        (B := Stacks.AlgebraicGeometry.Scheme.Hom.formsOnRing f q) U c η ω)).trans
    (map_smul _ _ _)

/-- A pure tensor in `ℱ ⊗ Ω_{Y/S}` with the zero differential vanishes. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.connectionTmul_zero {Y S : Scheme.{u}} (f : Y ⟶ S) (M : Y.Modules)
    (U : (Y.Opens)ᵒᵖ) (s : M.val.obj U) : Stacks.AlgebraicGeometry.Scheme.Hom.connectionTmul f M U s 0 = 0 := by
  have h := Stacks.AlgebraicGeometry.Scheme.Hom.connectionTmul_add_right f M U s 0 0
  rw [add_zero] at h
  exact add_eq_left.mp h.symm


variable {Y S : Scheme.{u}} (f : Y ⟶ S)



/-- The relative exterior product is additive in the form. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.relativeExteriorProduct_add_right (q : ℕ) (U : (Y.Opens)ᵒᵖ)
    (α : (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials f).val.obj U)
    (ω ω' : (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f (q : ℤ)).val.obj U) :
    Stacks.AlgebraicGeometry.Scheme.Hom.relativeExteriorProduct f q U α (ω + ω') =
      Stacks.AlgebraicGeometry.Scheme.Hom.relativeExteriorProduct f q U α ω + Stacks.AlgebraicGeometry.Scheme.Hom.relativeExteriorProduct f q U α ω' :=
  (congrArg (Stacks.AlgebraicGeometry.Scheme.Hom.transportDifferentialForm f _ U)
      (map_add (((Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialFormsAlgebra f).mul 1 (q : ℤ)).app U
        ((Stacks.AlgebraicGeometry.Scheme.Modules.exteriorGenerator (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials f)).val.app U α)) ω ω')).trans
    (Stacks.AlgebraicGeometry.Scheme.Hom.transportDifferentialForm_add f _ U _ _)

/-- The relative exterior product vanishes on the zero form. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.relativeExteriorProduct_zero_right (q : ℕ) (U : (Y.Opens)ᵒᵖ)
    (α : (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials f).val.obj U) :
    Stacks.AlgebraicGeometry.Scheme.Hom.relativeExteriorProduct f q U α 0 = 0 := by
  have h := Stacks.AlgebraicGeometry.Scheme.Hom.relativeExteriorProduct_add_right f q U α 0 0
  rw [add_zero] at h
  exact (add_eq_left.mp h.symm)

/-- The relative exterior product is linear in the form. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.relativeExteriorProduct_smul_right (q : ℕ) (U : (Y.Opens)ᵒᵖ)
    (r : Y.ringCatSheaf.obj.obj U) (α : (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials f).val.obj U)
    (ω : (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f (q : ℤ)).val.obj U) :
    Stacks.AlgebraicGeometry.Scheme.Hom.relativeExteriorProduct f q U α (r • ω) = r • Stacks.AlgebraicGeometry.Scheme.Hom.relativeExteriorProduct f q U α ω :=
  (congrArg (Stacks.AlgebraicGeometry.Scheme.Hom.transportDifferentialForm f _ U)
      (((Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialFormsAlgebra f).mul 1 (q : ℤ)).map_smul_right U r _ ω)).trans
    (Stacks.AlgebraicGeometry.Scheme.Hom.transportDifferentialForm_smul f _ U r _)

/-- The relative de Rham differential on sections is additive. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.relativeDeRhamDifferentialSection_add (q : ℕ) (U : (Y.Opens)ᵒᵖ)
    (ω ω' : (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f (q : ℤ)).val.obj U) :
    Stacks.AlgebraicGeometry.Scheme.Hom.relativeDeRhamDifferentialSection f q U (ω + ω') =
      Stacks.AlgebraicGeometry.Scheme.Hom.relativeDeRhamDifferentialSection f q U ω + Stacks.AlgebraicGeometry.Scheme.Hom.relativeDeRhamDifferentialSection f q U ω' :=
  map_add (((Stacks.AlgebraicGeometry.Scheme.Hom.deRhamComplex f).d q (q + 1)).val.app U).hom ω ω'

/-- The relative de Rham differential on sections vanishes at zero. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.relativeDeRhamDifferentialSection_zero (q : ℕ) (U : (Y.Opens)ᵒᵖ) :
    Stacks.AlgebraicGeometry.Scheme.Hom.relativeDeRhamDifferentialSection f q U 0 = 0 :=
  map_zero (((Stacks.AlgebraicGeometry.Scheme.Hom.deRhamComplex f).d q (q + 1)).val.app U).hom

/-- The relative de Rham differential on sections commutes with integer multiples. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.relativeDeRhamDifferentialSection_zsmul (q : ℕ) (U : (Y.Opens)ᵒᵖ) (n : ℤ)
    (ω : (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f (q : ℤ)).val.obj U) :
    Stacks.AlgebraicGeometry.Scheme.Hom.relativeDeRhamDifferentialSection f q U (n • ω) = n • Stacks.AlgebraicGeometry.Scheme.Hom.relativeDeRhamDifferentialSection f q U ω
        :=
  map_zsmul (((Stacks.AlgebraicGeometry.Scheme.Hom.deRhamComplex f).d q (q + 1)).val.app U).hom n ω

/-- A pure tensor in `ℱ ⊗ Ω^q_{Y/S}` with the zero form vanishes. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.twistedTmul_zero (q : ℕ) (U : (Y.Opens)ᵒᵖ) (M : Y.Modules) (m : M.val.obj U) :
    Stacks.AlgebraicGeometry.Scheme.Hom.twistedTmul f M q U m 0 = 0 := by
  have h := Stacks.AlgebraicGeometry.Scheme.Hom.toTensorSheafSection_tmul_add Y.toRingedSpace M
    (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f (q : ℤ)) U m 0 0
  rw [add_zero] at h
  exact add_eq_left.mp h.symm

/-- The relative exterior product with the unit form is the degree-one generator. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.relativeExteriorProduct_one (U : (Y.Opens)ᵒᵖ) (a : (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials f).val.obj U) :
    Stacks.AlgebraicGeometry.Scheme.Hom.relativeExteriorProduct f 0 U a ((Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialFormsAlgebra f).one.eval U) =
      (Stacks.AlgebraicGeometry.Scheme.Modules.exteriorGenerator (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials f)).val.app U a :=
  eq_of_heq ((Stacks.AlgebraicGeometry.Scheme.Hom.transportDifferentialForm_heq f _ U _).trans
    ((Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialFormsAlgebra f).toPresheafGradedAlgebra.mul_one 1 U _))

end AlgebraicGeometry.Scheme.Hom

end

end
