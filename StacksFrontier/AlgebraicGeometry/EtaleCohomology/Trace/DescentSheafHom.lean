module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.DualRepresentationHomFunctor
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.RegularDescentSheaf

/-!
# A locally constant sheaf as `Hom_{A[H]}(N^∨, D(A[H]))`

Let `G : V ⟶ U` be a Galois covering with finite group `H`, `A = ℤ/n`, `Λ` an `A`-algebra and `N`
a finite `Λ`-module with an action `ρ` of `H`. The descent sheaf `F = D(N)` of `N` along `G`
(sections over `W`: the `H`-equivariant locally constant maps `W ×_U V → N`) is
`Hom_{A[H]}(N^∨, D(A[H]))`, where `D(A[H])` is the descent sheaf of the regular representation:
a section `t` of `F` goes to `φ ↦ (z ↦ ψ_{t(z)}(φ))`, with `ψ_y(φ) = ∑_g φ(g y) g`. This is
Steps 4 to 6 of the proof of [Stacks, Tag 03UG], in the form `F = Hom_{A[H]}(N^∨, f_* A)`.

## Main results

* `AlgebraicGeometry.EtaleGaloisCovering.descentSheafHomIso`.
-/

namespace Stacks
@[expose] public noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite _root_.Finset _root_.MonoidAlgebra

universe u

namespace AlgebraicGeometry.EtaleGaloisCovering
open scoped _root_.AlgebraicGeometry

variable {H : Type} [Group H] [Fintype H] {n : ℕ} [NeZero n] {Λ : Type} [Ring Λ]
  [Algebra (ZMod n) Λ] {N : Type (u + 1)} [AddCommGroup N] [Module Λ N] [Module (ZMod n) N]
  [IsScalarTower (ZMod n) Λ N] (ρ : H →* Module.End Λ N)

omit [NeZero n] in
/-- `ψ_{h y} = ψ_y · h⁻¹`. -/
lemma dualRepHom_act (h : H) (y : N) (φ : MonoidAlgebra.DualRep (MonoidAlgebra.restrictRep (A := ZMod n) ρ)) :
    MonoidAlgebra.dualRepHom (MonoidAlgebra.restrictRep (A := ZMod n) ρ) (ρ h y) φ =
      MonoidAlgebra.dualRepHom (MonoidAlgebra.restrictRep (A := ZMod n) ρ) y φ * single h⁻¹ 1 := by
  change ∑ g : H, single g (MonoidAlgebra.DualRep.equiv _ φ (ρ g (ρ h y))) =
    (∑ g : H, single g (MonoidAlgebra.DualRep.equiv _ φ (ρ g y))) * single h⁻¹ 1
  rw [sum_mul]
  simp only [single_mul_single, mul_one]
  refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => ?_
  simp [← mul_apply_eq_comp, ← map_mul]

variable {U : AlgebraicGeometry.Scheme.{u}} (G : EtaleGaloisCovering U H)

local notation "R" => MonoidAlgebra (ZMod n) H

/-- The section `z ↦ ψ_{t(z)}(φ)` of `D(A[H])` attached to a section `t` of `D(N)` and
`φ ∈ N^∨`. -/
def homSection {W : U.Etale} (t : G.equivariantMaps Λ N ρ W)
    (φ : MonoidAlgebra.DualRep (MonoidAlgebra.restrictRep (A := ZMod n) ρ)) :
    G.equivariantMaps R (ULift.{u + 1} R) (rightRegularRepULift.{u} (ZMod n) H) W :=
  ⟨t.val.map fun y => ULift.up (MonoidAlgebra.dualRepHom (MonoidAlgebra.restrictRep (A := ZMod n) ρ) y φ), fun h z => by
    change ULift.up (MonoidAlgebra.dualRepHom _ (t.val ((G.pullbackAct W h).base z)) φ) =
      ULift.up (MonoidAlgebra.dualRepHom _ (t.val z) φ * single h⁻¹ 1)
    rw [t.property h z, dualRepHom_act]⟩

omit [NeZero n] in
/-- The value of `G.homSection ρ t φ` at `z` is `ψ_{t(z)}(φ)`. -/
@[simp]
lemma homSection_apply {W : U.Etale} (t : G.equivariantMaps Λ N ρ W)
    (φ : MonoidAlgebra.DualRep (MonoidAlgebra.restrictRep (A := ZMod n) ρ)) (z : G.fiberProd W) :
    (G.homSection ρ t φ).val z = ULift.up (MonoidAlgebra.dualRepHom (MonoidAlgebra.restrictRep (A := ZMod n) ρ) (t.val z) φ) :=
  rfl

/-- `φ ↦ (z ↦ ψ_{t(z)}(φ))`, an `A[H]`-linear map `N^∨ → D(A[H])(W)`. -/
def homSectionHom {W : U.Etale} (t : G.equivariantMaps Λ N ρ W) :
    MonoidAlgebra.dualRepModule (A := ZMod n) ρ ⟶
      ModuleCat.of R
        (G.equivariantMaps R (ULift.{u + 1} R) (rightRegularRepULift.{u} (ZMod n) H) W) :=
  ModuleCat.ofHom
    { toFun := G.homSection ρ t
      map_add' := fun φ φ' => Subtype.ext (LocallyConstant.ext fun z => ULift.ext (by
        change MonoidAlgebra.dualRepHom _ (t.val z) (φ +
            φ') = MonoidAlgebra.dualRepHom _ (t.val z) φ + MonoidAlgebra.dualRepHom _ (t.val z) φ'
        exact map_add _ _ _))
      map_smul' := fun r φ => Subtype.ext (LocallyConstant.ext fun z => ULift.ext (by
        change MonoidAlgebra.dualRepHom _ (t.val z) (r • φ) = r * MonoidAlgebra.dualRepHom _ (t.val z) φ
        exact (MonoidAlgebra.dualRepHom _ (t.val z)).map_smul r φ)) }

/-- `t ↦ (φ ↦ (z ↦ ψ_{t(z)}(φ)))`, the comparison `D(N)(W) → Hom_{A[H]}(N^∨, D(A[H])(W))`. -/
def homSectionLinear (W : U.Etale) :
    G.equivariantMaps Λ N ρ W →ₗ[Λ]
      (Stacks.EtaleCohomology.homFunctor (MonoidAlgebra.dualRepModule (A := ZMod n) ρ)
        (MonoidAlgebra.dualRepRightAction (A := ZMod n) ρ)).obj
          (ModuleCat.of R (G.equivariantMaps R (ULift.{u + 1} R)
            (rightRegularRepULift.{u} (ZMod n) H) W)) where
  toFun t := G.homSectionHom ρ t
  map_add' t t' := ModuleCat.hom_ext (LinearMap.ext fun φ =>
    Subtype.ext (LocallyConstant.ext fun z => ULift.ext (by
      change ∑ g : H, single g (MonoidAlgebra.DualRep.equiv _ φ ((ρ g) (t.val z + t'.val z))) =
        ∑ g : H, single g (MonoidAlgebra.DualRep.equiv _ φ ((ρ g) (t.val z))) +
          ∑ g : H, single g (MonoidAlgebra.DualRep.equiv _ φ ((ρ g) (t'.val z)))
      simp only [map_add, single_add, sum_add_distrib])))
  map_smul' l t := ModuleCat.hom_ext (LinearMap.ext fun φ =>
    Subtype.ext (LocallyConstant.ext fun z => ULift.ext (by
      change ∑ g : H, single g (MonoidAlgebra.DualRep.equiv _ φ ((ρ g) (l • t.val z))) =
        ∑ g : H, single g (MonoidAlgebra.DualRep.equiv _ (MonoidAlgebra.dualRepRightMul (A := ZMod n) ρ l φ) ((ρ g) (t.val z)))
      simp only [map_smul]
      rfl)))

/-- **The comparison is bijective on sections**, for `N` finite. -/
theorem bijective_homSectionLinear [Finite N] (W : U.Etale) :
    Function.Bijective (G.homSectionLinear (n := n) ρ W) := by
  classical
  have hb := MonoidAlgebra.bijective_dualRepHom (MonoidAlgebra.restrictRep (A := ZMod n) ρ)
    (Stacks.LAdic.bijective_dual_eval_zmod N)
  let ψ := MonoidAlgebra.dualRepHom (MonoidAlgebra.restrictRep (A := ZMod n) ρ)
  have : Finite (MonoidAlgebra.DualRep (MonoidAlgebra.restrictRep (A := ZMod n) ρ)) :=
    Finite.of_injective
      (fun φ : MonoidAlgebra.DualRep (MonoidAlgebra.restrictRep (A := ZMod n) ρ) =>
        ((MonoidAlgebra.DualRep.equiv _ φ : Module.Dual (ZMod n) N) : N → ZMod n))
      (fun φ φ' h => (MonoidAlgebra.DualRep.equiv _).injective (DFunLike.coe_injective h))
  refine ⟨fun t t' htt =>
    Subtype.ext (LocallyConstant.ext fun z => hb.1 (LinearMap.ext fun φ => ?_)), fun Φ => ?_⟩
  · exact congrArg (fun F : MonoidAlgebra.dualRepModule (A := ZMod n) ρ ⟶ ModuleCat.of R
      (G.equivariantMaps R (ULift.{u + 1} R) (rightRegularRepULift.{u} (ZMod n) H) W) =>
        ((ModuleCat.Hom.hom F φ).val z).down) htt
  have : Finite (MonoidAlgebra.dualRepModule (A := ZMod n) ρ) :=
    inferInstanceAs (Finite (MonoidAlgebra.DualRep (MonoidAlgebra.restrictRep (A := ZMod n) ρ)))
  let Φ' : MonoidAlgebra.dualRepModule (A := ZMod n) ρ ⟶ ModuleCat.of R
      (G.equivariantMaps R (ULift.{u + 1} R) (rightRegularRepULift.{u} (ZMod n) H) W) := Φ
  let L : G.fiberProd W → (MonoidAlgebra.DualRep (MonoidAlgebra.restrictRep (A := ZMod n) ρ) →ₗ[R] R) := fun z =>
    { toFun := fun φ => ((Φ'.hom φ).val z).down
      map_add' := fun φ φ' => congrArg (fun s => (s.val z).down) (Φ'.hom.map_add φ φ')
      map_smul' := fun r φ => congrArg (fun s => (s.val z).down) (Φ'.hom.map_smul r φ) }
  let ψinv := Function.surjInv hb.2
  have hψ : ∀ f, ψ (ψinv f) = f := Function.surjInv_eq hb.2
  have hL : IsLocallyConstant L := by
    rw [IsLocallyConstant.iff_isOpen_fiber]
    intro f₀
    have : L ⁻¹' {f₀} = ⋂ φ, {z | (Φ'.hom φ).val z = ULift.up (f₀ φ)} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      refine ⟨fun h φ => ULift.ext (by rw [← h]; rfl), fun h => LinearMap.ext fun φ => ?_⟩
      exact congrArg ULift.down (h φ)
    rw [this]
    exact isOpen_iInter_of_finite fun φ => (Φ'.hom φ).val.isLocallyConstant.isOpen_fiber _
  let t₀ : LocallyConstant (G.fiberProd W) N := ⟨fun z => ψinv (L z), (hL.comp ψinv)⟩
  have ht₀ : t₀ ∈ G.equivariantMaps Λ N ρ W := by
    intro h z
    apply hb.1
    change ψ (ψinv (L ((G.pullbackAct W h).base z))) = ψ (ρ h (ψinv (L z)))
    refine LinearMap.ext fun φ => ?_
    rw [hψ]
    change ((Φ'.hom φ).val ((G.pullbackAct W h).base z)).down = ψ (ρ h (ψinv (L z))) φ
    have h2 : MonoidAlgebra.dualRepHom (MonoidAlgebra.restrictRep (A := ZMod n) ρ) (ψinv (L z)) = L z := hψ (L z)
    rw [(Φ'.hom φ).property h z, dualRepHom_act, h2]
    rfl
  refine ⟨⟨t₀, ht₀⟩, ModuleCat.hom_ext (LinearMap.ext fun φ =>
    Subtype.ext (LocallyConstant.ext fun z => ULift.ext ?_))⟩
  change ψ (ψinv (L z)) φ = ((Φ'.hom φ).val z).down
  rw [hψ]
  rfl

/-- **Steps 4 to 6 of [Stacks, Tag 03UG]: `D(N) ≅ Hom_{A[H]}(N^∨, D(A[H]))`**, for `A = ℤ/n` and
`N` a finite `Λ`-module with an action of `H`. -/
def descentSheafHomIso [Finite N] :
    G.descentSheaf.{u, 0, 0, u + 1} Λ N ρ ≅
      (Stacks.EtaleCohomology.etaleModuleHom (MonoidAlgebra.dualRepModule (A := ZMod n) ρ)
        (MonoidAlgebra.dualRepRightAction (A := ZMod n) ρ) U).obj (G.regularDescentSheaf (A := ZMod n)) :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (NatIso.ofComponents
      (fun W => (LinearEquiv.ofBijective (G.homSectionLinear (n := n) ρ W.unop)
        (G.bijective_homSectionLinear (n := n) ρ W.unop)).toModuleIso)
      (fun {W W'} g => by
        ext t
        exact ModuleCat.hom_ext (LinearMap.ext fun φ =>
          Subtype.ext (LocallyConstant.ext fun z => rfl))))

end AlgebraicGeometry.EtaleGaloisCovering

end
end Stacks
