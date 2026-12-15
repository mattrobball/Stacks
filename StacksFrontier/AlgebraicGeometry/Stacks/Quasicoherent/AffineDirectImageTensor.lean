module

public import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.AffineDirectImageAction
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackMonoidal

/-!
# The tensor structures of the affine direct image and inverse image

Let `g : 𝒰 ⟶ 𝒳` be an affine 1-morphism of algebraic stacks, with direct image
`g_* = AlgebraicGeometry.Stack.affinePushforward g` (`(g_*N)(x) = N(r x)` for the right adjoint
`r` of `g`) and inverse image `g^* = AlgebraicGeometry.Stack.stackModulePullback g`
(`(g^*M)(u) = M(g u)`), both on sheaves of modules with the tensor product sheaf of Tag 01CA.
Both are restrictions of presheaves, so both carry a tensor comparison: the sheafification of
the objectwise tensorator of restriction of scalars. This file constructs them and proves the
compatibilities used to show that the comparison of Stacks 0GRQ is an isomorphism of tensor
functors:

* `λ_{N,𝒪} ≫ g_*(ρ_N)` is the action of `g_*𝒪_𝒰` on `g_*N`;
* `λ` is natural in the right factor;
* the unit `η` of `g^* ⊣ g_*` is compatible with the tensor products:
  `η_{M ⊗ N} = (η_M ⊗ η_N) ≫ λ ≫ g_*(μ^{g^*})`.

## Main definitions

* `AlgebraicGeometry.Stack.AlgebraicStacks.directImageTensor`: `g_*N ⊗ g_*N' ⟶ g_*(N ⊗ N')`.
* `AlgebraicGeometry.Stack.AlgebraicStacks.pullbackTensor`: `g^*M ⊗ g^*N ⟶ g^*(M ⊗ N)`.

## Main results

* `AlgebraicGeometry.Stack.AlgebraicStacks.directImageTensor_comp_rightUnitor`
* `AlgebraicGeometry.Stack.AlgebraicStacks.directImageTensor_naturality_right`
* `AlgebraicGeometry.Stack.AlgebraicStacks.unit_app_tensor`

## References

* [Stacks Project, Tag 0GRQ](https://stacks.math.columbia.edu/tag/0GRQ)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory

universe u w v₁ u₁ w₁

namespace Stacks.SheafOfModules

attribute [local implicit_reducible]
  TensorSheafification.structureSheaf TensorSheafification.sheafify Tensor.ringSheaf

attribute [local instance] monoidalCategoryPresheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w₁})
  (hO : Presheaf.IsSheaf J (Stacks.SheafOfModules.TensorSheafification.structureRingPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w₁}]
  [HasWeakSheafify J AddCommGrpCat.{w₁}]

/-- A map out of a sheafification, followed by a morphism of sheaves, is the map induced by the
composite of presheaves. -/
theorem structureSheafification_map_comp_counit_comp
    {P : PresheafOfModules.{w₁} (TensorSheafification.structureRingPresheaf O)}
    {T T' : _root_.SheafOfModules.{w₁} (TensorSheafification.structureSheaf O hO)}
    (α : P ⟶ T.val) (t : T ⟶ T') (α' : P ⟶ T'.val) (h : α ≫ t.val = α') :
    ((Invertible.structureSheafification O hO).map α ≫
        (Invertible.structureSheafificationAdjunction O hO).counit.app T) ≫ t =
      (Invertible.structureSheafification O hO).map α' ≫
        (Invertible.structureSheafificationAdjunction O hO).counit.app T' :=
  (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·)
      ((Invertible.structureSheafificationAdjunction O hO).counit_naturality t).symm).trans <|
    (Functor.map_comp_assoc _ _ _ _).symm.trans
      (congrArg (fun k => (Invertible.structureSheafification O hO).map k ≫
        (Invertible.structureSheafificationAdjunction O hO).counit.app T') h)

attribute [local instance] Strict.monoidalCategory in
/-- **Naturality of a map out of a tensor product sheaf in the right factor, from naturality of
its objectwise version.** -/
theorem tensorHom_comp_structureSheafification_map_comp
    {G M M' T T' : _root_.SheafOfModules.{w₁} (TensorSheafification.structureSheaf O hO)}
    (f : M ⟶ M') (t : T ⟶ T')
    (α : PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := O) G.val M.val ⟶ T.val)
    (α' : PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := O) G.val M'.val ⟶ T'.val)
    (h : PresheafOfModulesOfCommRing.Monoidal.tensorHom (R := O) (𝟙 G.val) f.val ≫ α' = α ≫ t.val) :
    (𝟙 G ⊗ₘ f) ≫ (Invertible.structureSheafification O hO).map α' ≫
        (Invertible.structureSheafificationAdjunction O hO).counit.app T' =
      ((Invertible.structureSheafification O hO).map α ≫
        (Invertible.structureSheafificationAdjunction O hO).counit.app T) ≫ t := by
  refine (congrArg (· ≫ (Invertible.structureSheafification O hO).map α' ≫
      (Invertible.structureSheafificationAdjunction O hO).counit.app T')
    (tensorHom_eq_sheafify_map O hO (𝟙 G) f)).trans ?_
  refine (Functor.map_comp_assoc _ _ _ _).symm.trans ?_
  exact (structureSheafification_map_comp_counit_comp O hO α t _ h.symm).symm

/-- The sealed sheafification of a morphism of presheaves of modules, on the image of a section
under the unit of `Stacks.SheafOfModules.Invertible.structureSheafificationAdjunction`. -/
theorem structureSheafification_map_val_app_unit_app
    {A D : PresheafOfModules.{w₁} (TensorSheafification.structureSheaf O hO).obj} (f : A ⟶ D)
    (V : Cᵒᵖ) (a : A.obj V) :
    ((Invertible.structureSheafification O hO).map f).val.app V
        (((Invertible.structureSheafificationAdjunction O hO).unit.app A).app V a) =
      ((Invertible.structureSheafificationAdjunction O hO).unit.app D).app V (f.app V a) :=
  PresheafOfModules.hom_congr_apply'
    ((Invertible.structureSheafificationAdjunction O hO).unit_naturality f) V a

attribute [local instance] Strict.monoidalCategory in
/-- The tensor product of two morphisms on the sheafification unit of a local pure tensor. -/
theorem tensorHom_val_app_unit_app_tmul
    {A A' D D' : _root_.SheafOfModules.{w₁} (TensorSheafification.structureSheaf O hO)}
    (a : A ⟶ A') (b : D ⟶ D') (V : Cᵒᵖ) (x : A.val.obj V) (y : D.val.obj V) :
    (a ⊗ₘ b).val.app V (((Invertible.structureSheafificationAdjunction O hO).unit.app
        (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := O) A.val D.val)).app V (x ⊗ₜ y)) =
      ((Invertible.structureSheafificationAdjunction O hO).unit.app
        (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := O) A'.val D'.val)).app V
          (a.val.app V x ⊗ₜ b.val.app V y) :=
  (congrArg (fun h => h.val.app V (((Invertible.structureSheafificationAdjunction O hO).unit.app
      (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := O) A.val D.val)).app V (x ⊗ₜ y)))
    (tensorHom_eq_sheafify_map O hO a b)).trans
    (structureSheafification_map_val_app_unit_app O hO (a.val ⊗ₘ b.val) V (x ⊗ₜ y))

/-- For an adjunction `F ⊣ G`, the map `F X ⟶ Y` induced by `g : X ⟶ G Y`, precomposed with the
unit, is `g`. -/
private theorem unit_app_comp_map_map_comp_counit_app {𝒞 𝒟 : Type*} [Category 𝒞]
    [Category 𝒟] {F : 𝒞 ⥤ 𝒟} {G : 𝒟 ⥤ 𝒞} (adj : F ⊣ G) {X : 𝒞} {Y : 𝒟} (g : X ⟶ G.obj Y) :
    adj.unit.app X ≫ G.map (F.map g ≫ adj.counit.app Y) = g := by
  simp

/-- The map out of a sheafification induced by `α`, on the image of a section under the
sheafification unit, is `α` of that section. -/
theorem structureSheafification_map_comp_counit_val_app_unit_app
    {P : PresheafOfModules.{w₁} (TensorSheafification.structureRingPresheaf O)}
    {T : _root_.SheafOfModules.{w₁} (TensorSheafification.structureSheaf O hO)}
    (α : P ⟶ T.val) (V : Cᵒᵖ) (x : P.obj V) :
    ((Invertible.structureSheafification O hO).map α ≫
        (Invertible.structureSheafificationAdjunction O hO).counit.app T).val.app V
        (((Invertible.structureSheafificationAdjunction O hO).unit.app P).app V x) = α.app V x :=
  PresheafOfModules.hom_congr_apply' (unit_app_comp_map_map_comp_counit_app
    (Invertible.structureSheafificationAdjunction O hO) α) V x

attribute [local instance] Strict.monoidalCategory in
/-- **Two maps out of a tensor product sheaf agree once they agree on the images of local pure
tensors.** -/
theorem structureSheafification_tensor_hom_ext
    {A D T : _root_.SheafOfModules.{w₁} (TensorSheafification.structureSheaf O hO)}
    {f₁ f₂ : A ⊗ D ⟶ T}
    (h : ∀ (V : Cᵒᵖ) (a : A.val.obj V) (d : D.val.obj V),
      f₁.val.app V (((Invertible.structureSheafificationAdjunction O hO).unit.app
          (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := O) A.val D.val)).app V (a ⊗ₜ d)) =
        f₂.val.app V (((Invertible.structureSheafificationAdjunction O hO).unit.app
          (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := O) A.val D.val)).app V (a ⊗ₜ d))) :
    f₁ = f₂ := by
  refine ((Invertible.structureSheafificationAdjunction O hO).homEquiv _ _).injective ?_
  refine PresheafOfModules.hom_ext fun V => ModuleCat.MonoidalCategory.tensor_ext fun a d => ?_
  exact h V a d

attribute [local instance] Strict.monoidalCategory in
/-- Left whiskering on the sheafification unit of a local pure tensor. -/
theorem whiskerLeft_val_app_unit_app_tmul
    {A D D' : _root_.SheafOfModules.{w₁} (TensorSheafification.structureSheaf O hO)}
    (b : D ⟶ D') (V : Cᵒᵖ) (x : A.val.obj V) (y : D.val.obj V) :
    (A ◁ b).val.app V (((Invertible.structureSheafificationAdjunction O hO).unit.app
        (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := O) A.val D.val)).app V (x ⊗ₜ y)) =
      ((Invertible.structureSheafificationAdjunction O hO).unit.app
        (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := O) A.val D'.val)).app V
          (x ⊗ₜ b.val.app V y) := by
  rw [← MonoidalCategory.id_tensorHom]
  exact tensorHom_val_app_unit_app_tmul O hO (𝟙 A) b V x y

end Stacks.SheafOfModules

namespace AlgebraicGeometry.Stack.AlgebraicStacks

attribute [local instance] Stacks.AlgebraicGeometry.hasSheafCompose_forget_ringCat
  Stacks.AlgebraicGeometry.hasSheafCompose_forget_commRingCat Stacks.hasSheafCompose_forget₂_commRingCat
  Stacks.AlgebraicGeometry.Stack.FlatFppf.hasSheafify_addCommGrpCat Stacks.AlgebraicGeometry.Stack.FlatFppf.wEqualsLocallyBijective_addCommGrpCat
  Stacks.AlgebraicGeometry.Stack.FlatFppf.hasSheafify_fppf_addCommGrpCat Stacks.AlgebraicGeometry.Stack.FlatFppf.wEqualsLocallyBijective_fppf_addCommGrpCat
  Stacks.AlgebraicGeometry.Stack.FlatFppf.hasSheafify_associatedTopology_ab
  Stacks.AlgebraicGeometry.Stack.FlatFppf.wEqualsLocallyBijective_fppfTopology_addCommGrpCat
attribute [local instance] Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.fppfModulesMonoidal Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.fppfModulesBraided Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.fppfModulesSymmetric
attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {𝒰 𝒳 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS} (g : 𝒰 ⟶ 𝒳) (hg : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsAffineHom B S hS g)

/-- The sealed sheafification adjunction
`Stacks.SheafOfModules.Invertible.structureSheafificationAdjunction` of presheaves of modules on
the fppf site of `𝒴`. -/
local notation "𝔰[" 𝒴 "]" => Stacks.SheafOfModules.Invertible.structureSheafificationAdjunction
  (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.fppfStructurePresheaf B S hS 𝒴) (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.fppfStructurePresheaf_isSheaf B S hS 𝒴)

/-- The objectwise tensorator of `g_*`, followed by `g_*` of the sheafification unit. -/
def _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.directImageTensorPresheaf (N N' : Stacks.AlgebraicGeometry.Stack.fppfModules B S hS 𝒰) :
    PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.fppfStructurePresheaf B S hS 𝒳)
        ((Stacks.AlgebraicGeometry.Stack.affinePushforward.{u, w, u} g hg).obj N).val
        ((Stacks.AlgebraicGeometry.Stack.affinePushforward.{u, w, u} g hg).obj N').val ⟶
      ((Stacks.AlgebraicGeometry.Stack.affinePushforward.{u, w, u} g hg).obj (N ⊗ N')).val :=
  Stacks.PresheafOfModules.pushforwardMu (F := Stacks.AlgebraicGeometry.Stack.affineRightAdjoint g hg)
      (S := Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.fppfStructurePresheaf B S hS 𝒳) (R := Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.fppfStructurePresheaf B S hS 𝒰)
      (Functor.whiskerRight (Stacks.AlgebraicGeometry.Stack.pushforwardCommRingHom g hg) (forget₂ _ _)) N.val N'.val ≫
    (Stacks.PresheafOfModules.pushforwardComm (Stacks.AlgebraicGeometry.Stack.pushforwardCommRingHom g hg)).map
      ((𝔰[𝒰]).unit.app (PresheafOfModulesOfCommRing.Monoidal.tensorObj N.val N'.val))

/-- On a pure tensor `n ⊗ₜ n'` at `X`, the tensorator of `g_*` is the sheafification unit of
`N ⊗ N'` at `r X`. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.directImageTensorPresheaf_app_tmul (N N' : Stacks.AlgebraicGeometry.Stack.fppfModules B S hS 𝒰)
    (X : 𝒳.val.val.objᵒᵖ) (n : N.val.obj (op ((Stacks.AlgebraicGeometry.Stack.affineRightAdjoint g hg).obj X.unop)))
    (n' : N'.val.obj (op ((Stacks.AlgebraicGeometry.Stack.affineRightAdjoint g hg).obj X.unop))) :
    ((Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.directImageTensorPresheaf g hg N N').app X).hom (n ⊗ₜ n') =
      ((𝔰[𝒰]).unit.app (PresheafOfModulesOfCommRing.Monoidal.tensorObj N.val N'.val)).app
          (op ((Stacks.AlgebraicGeometry.Stack.affineRightAdjoint g hg).obj X.unop)) (n ⊗ₜ n') :=
  congrArg (((Stacks.PresheafOfModules.pushforwardComm (Stacks.AlgebraicGeometry.Stack.pushforwardCommRingHom g hg)).map
      ((𝔰[𝒰]).unit.app (PresheafOfModulesOfCommRing.Monoidal.tensorObj N.val N'.val))).app X).hom
    (Stacks.PresheafOfModules.pushforwardMu_app_tmul (F := Stacks.AlgebraicGeometry.Stack.affineRightAdjoint g hg)
      (S := Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.fppfStructurePresheaf B S hS 𝒳) (R := Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.fppfStructurePresheaf B S hS 𝒰)
      (Functor.whiskerRight (Stacks.AlgebraicGeometry.Stack.pushforwardCommRingHom g hg) (forget₂ _ _)) N.val N'.val X n n')

/-- **The lax structure `g_*N ⊗ g_*N' ⟶ g_*(N ⊗ N')` of the affine direct image** (strict
structure): the sealed sheafification `Stacks.SheafOfModules.Tensor.sheafification` of the
objectwise tensorator, followed by the counit. -/
def _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.directImageTensor (N N' : Stacks.AlgebraicGeometry.Stack.fppfModules B S hS 𝒰) :
    (Stacks.AlgebraicGeometry.Stack.affinePushforward.{u, w, u} g hg).obj N ⊗ (Stacks.AlgebraicGeometry.Stack.affinePushforward.{u, w, u} g hg).obj N' ⟶
      (Stacks.AlgebraicGeometry.Stack.affinePushforward.{u, w, u} g hg).obj (N ⊗ N') :=
  (Stacks.SheafOfModules.Invertible.structureSheafification (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.fppfStructurePresheaf B S hS 𝒳)
      (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.fppfStructurePresheaf_isSheaf B S hS 𝒳)).map (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.directImageTensorPresheaf g hg N N') ≫
    (𝔰[𝒳]).counit.app ((Stacks.AlgebraicGeometry.Stack.affinePushforward.{u, w, u} g hg).obj (N ⊗ N'))

/-- The objectwise form of the right unitor relation. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.directImageTensorPresheaf_comp_rightUnitor (N : Stacks.AlgebraicGeometry.Stack.fppfModules B S hS 𝒰) :
    Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.directImageTensorPresheaf g hg N (SheafOfModules.unit _) ≫
        ((Stacks.AlgebraicGeometry.Stack.affinePushforward.{u, w, u} g hg).map (ρ_ N).hom).val =
      Stacks.PresheafOfModules.pushforwardAct (Stacks.AlgebraicGeometry.Stack.pushforwardCommRingHom g hg) N.val := by
  refine PresheafOfModules.hom_ext fun X => ModuleCat.MonoidalCategory.tensor_ext fun n s => ?_
  have h1 := Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.directImageTensorPresheaf_app_tmul g hg N (SheafOfModules.unit _) X n s
  have h2 := h1.trans
    (Stacks.SheafOfModules.Tensor.sheafificationForgetAdjunction_unit_app_app_apply _ _ _ _)
  have h3 := Stacks.SheafOfModules.rightUnitor_hom_val_app_tmul (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.fppfStructurePresheaf B S hS 𝒰)
    (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.fppfStructurePresheaf_isSheaf B S hS 𝒰) N (op ((Stacks.AlgebraicGeometry.Stack.affineRightAdjoint g hg).obj X.unop)) n s
  have h4 := Stacks.PresheafOfModules.pushforwardAct_app_tmul (Stacks.AlgebraicGeometry.Stack.pushforwardCommRingHom g hg) N.val X n s
  exact (congrArg (fun z => (((Stacks.AlgebraicGeometry.Stack.affinePushforward.{u, w, u} g hg).map (ρ_ N).hom).val.app X).hom z)
    h2).trans (h3.trans h4.symm)

set_option maxHeartbeats 2000000 in
-- the final `exact h` is a heavy definitional check against the unfolded definitions
/-- **`λ_{N,𝒪} ≫ g_*(ρ_N)` is the action of `g_*𝒪` on `g_*N`.** -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.directImageTensor_comp_rightUnitor (N : Stacks.AlgebraicGeometry.Stack.fppfModules B S hS 𝒰) :
    Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.directImageTensor g hg N (SheafOfModules.unit _) ≫
        (Stacks.AlgebraicGeometry.Stack.affinePushforward.{u, w, u} g hg).map (ρ_ N).hom =
      Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.directImageAct g hg N := by
  have h := Stacks.SheafOfModules.structureSheafification_map_comp_counit_comp
    (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.fppfStructurePresheaf B S hS 𝒳)
    (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.fppfStructurePresheaf_isSheaf B S hS 𝒳) (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.directImageTensorPresheaf g hg N _)
    ((Stacks.AlgebraicGeometry.Stack.affinePushforward.{u, w, u} g hg).map (ρ_ N).hom)
    (Stacks.PresheafOfModules.pushforwardAct (Stacks.AlgebraicGeometry.Stack.pushforwardCommRingHom g hg) N.val)
    (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.directImageTensorPresheaf_comp_rightUnitor g hg N)
  unfold Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.directImageTensor Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.directImageAct
  exact h

/-- The objectwise form of the naturality of the lax structure in the right factor. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.directImageTensorPresheaf_naturality_right (N : Stacks.AlgebraicGeometry.Stack.fppfModules B S hS 𝒰)
    {N' N'' : Stacks.AlgebraicGeometry.Stack.fppfModules B S hS 𝒰} (ψ : N' ⟶ N'') :
    PresheafOfModulesOfCommRing.Monoidal.tensorHom (R := Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.fppfStructurePresheaf B S hS 𝒳)
        (𝟙 ((Stacks.AlgebraicGeometry.Stack.affinePushforward.{u, w, u} g hg).obj N).val)
        ((Stacks.AlgebraicGeometry.Stack.affinePushforward.{u, w, u} g hg).map ψ).val ≫ Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.directImageTensorPresheaf g hg N N'' =
      Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.directImageTensorPresheaf g hg N N' ≫
        ((Stacks.AlgebraicGeometry.Stack.affinePushforward.{u, w, u} g hg).map (𝟙 N ⊗ₘ ψ)).val := by
  refine PresheafOfModules.hom_ext fun X => ModuleCat.MonoidalCategory.tensor_ext fun n n' => ?_
  have h1 := Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.directImageTensorPresheaf_app_tmul g hg N N'' X n
    (ψ.val.app (op ((Stacks.AlgebraicGeometry.Stack.affineRightAdjoint g hg).obj X.unop)) n')
  have h2 := Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.directImageTensorPresheaf_app_tmul g hg N N' X n n'
  have h3 := Stacks.SheafOfModules.tensorHom_val_app_unit_app_tmul
    (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.fppfStructurePresheaf B S hS 𝒰) (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.fppfStructurePresheaf_isSheaf B S hS 𝒰) (𝟙 N) ψ
    (op ((Stacks.AlgebraicGeometry.Stack.affineRightAdjoint g hg).obj X.unop)) n n'
  exact h1.trans (h3.symm.trans (congrArg (fun z => (((Stacks.AlgebraicGeometry.Stack.affinePushforward.{u, w, u} g hg).map
    (𝟙 N ⊗ₘ ψ)).val.app X).hom z) h2.symm))

/-- **The lax structure of the affine direct image is natural in the right factor.** -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.directImageTensor_naturality_right (N : Stacks.AlgebraicGeometry.Stack.fppfModules B S hS 𝒰)
    {N' N'' : Stacks.AlgebraicGeometry.Stack.fppfModules B S hS 𝒰} (ψ : N' ⟶ N'') :
    (𝟙 ((Stacks.AlgebraicGeometry.Stack.affinePushforward.{u, w, u} g hg).obj N) ⊗ₘ (Stacks.AlgebraicGeometry.Stack.affinePushforward.{u, w, u} g hg).map ψ) ≫
        Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.directImageTensor g hg N N'' =
      Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.directImageTensor g hg N N' ≫ (Stacks.AlgebraicGeometry.Stack.affinePushforward.{u, w, u} g hg).map (𝟙 N ⊗ₘ ψ) :=
  Stacks.SheafOfModules.tensorHom_comp_structureSheafification_map_comp
    (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.fppfStructurePresheaf B S hS 𝒳)
    (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.fppfStructurePresheaf_isSheaf B S hS 𝒳) ((Stacks.AlgebraicGeometry.Stack.affinePushforward.{u, w, u} g hg).map ψ)
    ((Stacks.AlgebraicGeometry.Stack.affinePushforward.{u, w, u} g hg).map (𝟙 N ⊗ₘ ψ)) _ _
    (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.directImageTensorPresheaf_naturality_right g hg N ψ)

/-- The objectwise tensorator of `g^*` followed by `g^*` of the sheafification unit. -/
def _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pullbackTensorPresheaf (M N : Stacks.AlgebraicGeometry.Stack.fppfModules B S hS 𝒳) :
    PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.fppfStructurePresheaf B S hS 𝒰)
        ((Stacks.AlgebraicGeometry.Stack.stackModulePullback.{u, w, u} g).obj M).val
        ((Stacks.AlgebraicGeometry.Stack.stackModulePullback.{u, w, u} g).obj N).val ⟶
      ((Stacks.AlgebraicGeometry.Stack.stackModulePullback.{u, w, u} g).obj (M ⊗ N)).val :=
  Stacks.PresheafOfModules.pushforwardMu (F := g.hom.hom.toFunctor)
      (S := Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.fppfStructurePresheaf B S hS 𝒰) (R := Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.fppfStructurePresheaf B S hS 𝒳)
      (Stacks.AlgebraicGeometry.Stack.pullbackRingHom g).hom M.val N.val ≫
    (PresheafOfModules.pushforward (Stacks.AlgebraicGeometry.Stack.pullbackRingHom g).hom).map
      ((𝔰[𝒳]).unit.app (PresheafOfModulesOfCommRing.Monoidal.tensorObj M.val N.val))

/-- On a pure tensor `m ⊗ₜ n` at `X`, the tensorator of `g^*` is the sheafification unit of
`M ⊗ N` at `g X`. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pullbackTensorPresheaf_app_tmul (M N : Stacks.AlgebraicGeometry.Stack.fppfModules B S hS 𝒳)
    (X : 𝒰.val.val.objᵒᵖ) (m : M.val.obj (op (g.hom.hom.toFunctor.obj X.unop)))
    (n : N.val.obj (op (g.hom.hom.toFunctor.obj X.unop))) :
    ((Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pullbackTensorPresheaf g M N).app X).hom (m ⊗ₜ n) =
      ((𝔰[𝒳]).unit.app (PresheafOfModulesOfCommRing.Monoidal.tensorObj M.val N.val)).app
          (op (g.hom.hom.toFunctor.obj X.unop)) (m ⊗ₜ n) :=
  congrArg (((PresheafOfModules.pushforward (Stacks.AlgebraicGeometry.Stack.pullbackRingHom g).hom).map
      ((𝔰[𝒳]).unit.app (PresheafOfModulesOfCommRing.Monoidal.tensorObj M.val N.val))).app X).hom
    (Stacks.PresheafOfModules.pushforwardMu_app_tmul (F := g.hom.hom.toFunctor)
      (S := Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.fppfStructurePresheaf B S hS 𝒰) (R := Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.fppfStructurePresheaf B S hS 𝒳)
      (Stacks.AlgebraicGeometry.Stack.pullbackRingHom g).hom M.val N.val X m n)

/-- **The tensor comparison `g^*M ⊗ g^*N ⟶ g^*(M ⊗ N)` of the inverse image** (strict
structure): the sealed sheafification `Stacks.SheafOfModules.Tensor.sheafification` of the
objectwise tensorator, followed by the counit. -/
def _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pullbackTensor (M N : Stacks.AlgebraicGeometry.Stack.fppfModules B S hS 𝒳) :
    (Stacks.AlgebraicGeometry.Stack.stackModulePullback.{u, w, u} g).obj M ⊗ (Stacks.AlgebraicGeometry.Stack.stackModulePullback.{u, w, u} g).obj N ⟶
      (Stacks.AlgebraicGeometry.Stack.stackModulePullback.{u, w, u} g).obj (M ⊗ N) :=
  (Stacks.SheafOfModules.Invertible.structureSheafification (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.fppfStructurePresheaf B S hS 𝒰)
      (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.fppfStructurePresheaf_isSheaf B S hS 𝒰)).map (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pullbackTensorPresheaf g M N) ≫
    (𝔰[𝒰]).counit.app ((Stacks.AlgebraicGeometry.Stack.stackModulePullback.{u, w, u} g).obj (M ⊗ N))

/-- `g^*` of the tensor comparison on the image of a local pure tensor. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pullbackTensor_val_app_unit_app (M N : Stacks.AlgebraicGeometry.Stack.fppfModules B S hS 𝒳)
    (X : 𝒰.val.val.objᵒᵖ) (m : M.val.obj (op (g.hom.hom.toFunctor.obj X.unop)))
    (n : N.val.obj (op (g.hom.hom.toFunctor.obj X.unop))) :
    (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pullbackTensor g M N).val.app X (((𝔰[𝒰]).unit.app
        (PresheafOfModulesOfCommRing.Monoidal.tensorObj
          ((Stacks.AlgebraicGeometry.Stack.stackModulePullback.{u, w, u} g).obj M).val
          ((Stacks.AlgebraicGeometry.Stack.stackModulePullback.{u, w, u} g).obj N).val)).app X (m ⊗ₜ n)) =
      ((𝔰[𝒳]).unit.app (PresheafOfModulesOfCommRing.Monoidal.tensorObj M.val N.val)).app
          (op (g.hom.hom.toFunctor.obj X.unop)) (m ⊗ₜ n) :=
  (Stacks.SheafOfModules.structureSheafification_map_comp_counit_val_app_unit_app
    (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.fppfStructurePresheaf B S hS 𝒰) (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.fppfStructurePresheaf_isSheaf B S hS 𝒰)
    (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pullbackTensorPresheaf g M N) X (m ⊗ₜ n)).trans (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pullbackTensorPresheaf_app_tmul g M N X m n)

/-- The lax structure of `g_*` on the image of a local pure tensor. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.directImageTensor_val_app_unit_app (N N' : Stacks.AlgebraicGeometry.Stack.fppfModules B S hS 𝒰)
    (X : 𝒳.val.val.objᵒᵖ) (n : N.val.obj (op ((Stacks.AlgebraicGeometry.Stack.affineRightAdjoint g hg).obj X.unop)))
    (n' : N'.val.obj (op ((Stacks.AlgebraicGeometry.Stack.affineRightAdjoint g hg).obj X.unop))) :
    (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.directImageTensor g hg N N').val.app X (((𝔰[𝒳]).unit.app
        (PresheafOfModulesOfCommRing.Monoidal.tensorObj
          ((Stacks.AlgebraicGeometry.Stack.affinePushforward.{u, w, u} g hg).obj N).val
          ((Stacks.AlgebraicGeometry.Stack.affinePushforward.{u, w, u} g hg).obj N').val)).app X (n ⊗ₜ n')) =
      ((𝔰[𝒰]).unit.app (PresheafOfModulesOfCommRing.Monoidal.tensorObj N.val N'.val)).app
          (op ((Stacks.AlgebraicGeometry.Stack.affineRightAdjoint g hg).obj X.unop)) (n ⊗ₜ n') :=
  (Stacks.SheafOfModules.structureSheafification_map_comp_counit_val_app_unit_app
    (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.fppfStructurePresheaf B S hS 𝒳) (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.fppfStructurePresheaf_isSheaf B S hS 𝒳)
    (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.directImageTensorPresheaf g hg N N') X (n ⊗ₜ n')).trans
    (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.directImageTensorPresheaf_app_tmul g hg N N' X n n')

/-- **The unit of `g^* ⊣ g_*` is compatible with the tensor products**: `η_{M ⊗ N}` is
`η_M ⊗ η_N` followed by the lax structure of `g_*` and `g_*` of the tensor comparison of `g^*`.
On a local pure tensor `m ⊗ n` over `x` both sides are `m|_{g(r x)} ⊗ n|_{g(r x)}`. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.unit_app_tensor (M N : Stacks.AlgebraicGeometry.Stack.fppfModules B S hS 𝒳) :
    (Stacks.AlgebraicGeometry.Stack.affinePullbackPushforwardAdjunction.{u, w, u} g hg).unit.app (M ⊗ N) =
      ((Stacks.AlgebraicGeometry.Stack.affinePullbackPushforwardAdjunction.{u, w, u} g hg).unit.app M ⊗ₘ
          (Stacks.AlgebraicGeometry.Stack.affinePullbackPushforwardAdjunction.{u, w, u} g hg).unit.app N) ≫
        Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.directImageTensor g hg ((Stacks.AlgebraicGeometry.Stack.stackModulePullback.{u, w, u} g).obj M)
          ((Stacks.AlgebraicGeometry.Stack.stackModulePullback.{u, w, u} g).obj N) ≫
          (Stacks.AlgebraicGeometry.Stack.affinePushforward.{u, w, u} g hg).map (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pullbackTensor g M N) := by
  refine Stacks.SheafOfModules.structureSheafification_tensor_hom_ext
    (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.fppfStructurePresheaf B S hS 𝒳) (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.fppfStructurePresheaf_isSheaf B S hS 𝒳) fun V m n => ?_
  have e1 := PresheafOfModules.naturality_apply
    ((𝔰[𝒳]).unit.app (PresheafOfModulesOfCommRing.Monoidal.tensorObj M.val N.val))
    ((Stacks.AlgebraicGeometry.Stack.affineAdjunction g hg).counit.app V.unop).op (m ⊗ₜ n)
  have e2 := Stacks.SheafOfModules.tensorHom_val_app_unit_app_tmul
    (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.fppfStructurePresheaf B S hS 𝒳) (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.fppfStructurePresheaf_isSheaf B S hS 𝒳)
    ((Stacks.AlgebraicGeometry.Stack.affinePullbackPushforwardAdjunction.{u, w, u} g hg).unit.app M)
    ((Stacks.AlgebraicGeometry.Stack.affinePullbackPushforwardAdjunction.{u, w, u} g hg).unit.app N) V m n
  have e3 := Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.directImageTensor_val_app_unit_app g hg ((Stacks.AlgebraicGeometry.Stack.stackModulePullback.{u, w, u} g).obj M)
    ((Stacks.AlgebraicGeometry.Stack.stackModulePullback.{u, w, u} g).obj N) V
    (M.val.map ((Stacks.AlgebraicGeometry.Stack.affineAdjunction g hg).counit.app V.unop).op m)
    (N.val.map ((Stacks.AlgebraicGeometry.Stack.affineAdjunction g hg).counit.app V.unop).op n)
  have e4 := Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pullbackTensor_val_app_unit_app g M N (op ((Stacks.AlgebraicGeometry.Stack.affineRightAdjoint g hg).obj V.unop))
    (M.val.map ((Stacks.AlgebraicGeometry.Stack.affineAdjunction g hg).counit.app V.unop).op m)
    (N.val.map ((Stacks.AlgebraicGeometry.Stack.affineAdjunction g hg).counit.app V.unop).op n)
  have e5 := congrArg (fun z => (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pullbackTensor g M N).val.app
    (op ((Stacks.AlgebraicGeometry.Stack.affineRightAdjoint g hg).obj V.unop))
    ((Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.directImageTensor g hg ((Stacks.AlgebraicGeometry.Stack.stackModulePullback.{u, w, u} g).obj M)
      ((Stacks.AlgebraicGeometry.Stack.stackModulePullback.{u, w, u} g).obj N)).val.app V z)) e2
  exact e1.symm.trans ((e4.symm.trans (congrArg ((Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pullbackTensor g M N).val.app _) e3.symm)).trans
    e5.symm)

end AlgebraicGeometry.Stack.AlgebraicStacks
