module

public import StacksFrontier.AlgebraicGeometry.Constructions.SymmetricAlgebraSheafFunctorial
public import StacksFrontier.AlgebraicGeometry.DeRham.LineBundle.TotalSpaceVectorBundle
public import StacksFrontier.AlgebraicGeometry.DeRham.LineBundle.UngradedSymmetricUniversal
public import StacksFrontier.AlgebraicGeometry.Divisors.NormalCone.ConormalAlgebraSheafDegreewise
public import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentPullbackScheme
import StacksCore.Tactic.EgaSgaAttribute

/-!
# The functor of points of a vector bundle

Let `ℱ` be a quasi-coherent `𝒪_X`-module and `𝐕(ℱ) = Spec_X(Sym(ℱ))` its vector bundle. For a
scheme `h : W ⟶ X` over `X`, a morphism `W ⟶ 𝐕(ℱ)` over `X` is the same thing as a morphism of
`𝒪_X`-modules `ℱ ⟶ h_* 𝒪_W`: by the universal property of the relative spectrum it is a morphism
of `𝒪_X`-algebras `Sym(ℱ) ⟶ h_* 𝒪_W`, and by the universal property of the symmetric algebra
such a morphism is determined by its restriction to `ℱ`. The bijection is natural in `W`, and a
morphism `𝐕(f) : 𝐕(𝒢) ⟶ 𝐕(ℱ)` induced by `f : ℱ ⟶ 𝒢` acts on it by precomposition with `f`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv` — the bijection
  `Hom_X(W, 𝐕(ℱ)) ≃ Hom_{𝒪_X}(ℱ, h_* 𝒪_W)`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv_comp` — naturality in `W`.
* `AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv_comp_vectorBundleMap` — naturality in
  `ℱ`.

## References

* [Stacks Project, Tag 01M2](https://stacks.math.columbia.edu/tag/01M2)
* [Stacks Project, Tag 01LQ](https://stacks.math.columbia.edu/tag/01LQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Stacks.RelativeSpec Stacks.AffineAlgebraEquivalence

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The module `h_* 𝒪_W` of a scheme `h : W ⟶ X` over `X`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Scheme.Modules.structurePushforward {W : Scheme.{u}} (h : W ⟶ X) : X.Modules :=
  (Scheme.Modules.pushforward h).obj (SheafOfModules.unit W.ringCatSheaf)

variable (F : SheafOfModules.{u} X.ringCatSheaf) [F.IsQuasicoherent]

/-- The comparison of the two ungraded realizations of the graded algebra `Sym(ℱ)`, with its
target spelled as the algebra sheaf `Sym(ℱ)` of `𝐕(ℱ)`. -/
def _root_.Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraSheafComparison :
    ungradedAlgebraSheaf X (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebra X F) (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebra_mul_comm X F) ≅
      Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraSheaf X F :=
  ungradedAlgebraSheafIsoGradedAlgebraSheaf X (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebra X F)
    (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebra_mul_comm X F)

/-- **The functor of points of the vector bundle `𝐕(ℱ)`**: a morphism `W ⟶ 𝐕(ℱ)` of schemes over
`X` is the same thing as a morphism of `𝒪_X`-modules `ℱ ⟶ h_* 𝒪_W`. -/
def _root_.Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv (W : Over X) :
    (W ⟶ Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleOver X (F := F)) ≃ (F ⟶ Stacks.AlgebraicGeometry.Scheme.Modules.structurePushforward W.hom) :=
  haveI := Stacks.AlgebraicGeometry.Scheme.Modules.isAffineHom_vectorBundleOver X (F := F)
  (overHomEquivAlgebraHom W (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleOver X (F := F))).trans <|
    ((Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundlePushforwardIso X (F := F)).homCongr (Iso.refl _)).trans <|
    ((Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraSheafComparison F).symm.homCongr (Iso.refl _)).trans <|
    ungradedAlgebraSheafModuleHomEquiv (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebra X F) (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebra_mul_comm X F)
      (pushforwardAlgebra W.hom) (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraGen X F)
      (Stacks.AlgebraicGeometry.Scheme.Modules.isSymmetricAlgebra_symmetricAlgebra X F)

/-- The bijection, written out: the module morphism attached to `u : W ⟶ 𝐕(ℱ)` is the restriction
to `ℱ` of the morphism of algebras `Sym(ℱ) ⟶ h_* 𝒪_W` that `u` induces on pushed-forward
structure sheaves. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv_apply (W : Over X) (u : W ⟶ Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleOver X (F := F)) :
    haveI := Stacks.AlgebraicGeometry.Scheme.Modules.isAffineHom_vectorBundleOver X (F := F)
    Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv F W u =
      ungradedAlgebraSheafModuleHomEquiv (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebra X F) (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebra_mul_comm X F)
        (pushforwardAlgebra W.hom) (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraGen X F)
        (Stacks.AlgebraicGeometry.Scheme.Modules.isSymmetricAlgebra_symmetricAlgebra X F)
        ((Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraSheafComparison F).hom ≫
          (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundlePushforwardIso X (F := F)).inv ≫ pushforwardAlgebraMap u) := by
  simp only [Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv, Equiv.trans_apply, overHomEquivAlgebraHom_apply,
    Iso.homCongr_apply, Iso.refl_hom, Category.comp_id]
  rfl

/-- **The functor of points of `𝐕(ℱ)` is natural in the test scheme**: precomposing with
`a : W' ⟶ W` postcomposes the module morphism with the canonical map `h_* 𝒪_W ⟶ h'_* 𝒪_{W'}`. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv_comp {W W' : Over X} (a : W' ⟶ W)
    (u : W ⟶ Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleOver X (F := F)) :
    Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv F W' (a ≫ u) =
      Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv F W u ≫ AlgebraSheaf.underlyingModuleMap (pushforwardAlgebraMap a) := by
  have := Stacks.AlgebraicGeometry.Scheme.Modules.isAffineHom_vectorBundleOver X (F := F)
  have h : (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraSheafComparison F).hom ≫ (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundlePushforwardIso X (F := F)).inv ≫
        pushforwardAlgebraMap (a ≫ u) =
      ((Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraSheafComparison F).hom ≫ (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundlePushforwardIso X (F := F)).inv ≫
        pushforwardAlgebraMap u) ≫ pushforwardAlgebraMap a := by
    rw [pushforwardAlgebraMap_comp]
    simp only [Category.assoc]
  rw [Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv_apply, Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv_apply, h]
  exact ungradedAlgebraSheafModuleHomEquiv_comp (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebra X F)
    (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebra_mul_comm X F) (pushforwardAlgebra W.hom) (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraGen X F)
    (Stacks.AlgebraicGeometry.Scheme.Modules.isSymmetricAlgebra_symmetricAlgebra X F) (pushforwardAlgebra W'.hom) _
    (pushforwardAlgebraMap a)

variable {F} {G : SheafOfModules.{u} X.ringCatSheaf} [G.IsQuasicoherent]

omit [F.IsQuasicoherent] [G.IsQuasicoherent] in
/-- The module morphism attached to a morphism of algebras `Sym(ℱ) ⟶ 𝒜` that factors through
`Sym(f) : Sym(ℱ) ⟶ Sym(𝒢)` is `f` followed by the one attached to the second factor. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Modules.ungradedAlgebraSheafModuleHomEquiv_symmetricAlgebraSheafMap (f : F ⟶ G)
    (𝒜 : AlgebraSheaf X) (ψ : Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraSheaf X G ⟶ 𝒜) :
    ungradedAlgebraSheafModuleHomEquiv (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebra X F) (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebra_mul_comm X F)
        𝒜 (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraGen X F) (Stacks.AlgebraicGeometry.Scheme.Modules.isSymmetricAlgebra_symmetricAlgebra X F)
        ((Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraSheafComparison F).hom ≫ Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraSheafMap X f ≫ ψ) =
      f ≫ ungradedAlgebraSheafModuleHomEquiv (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebra X G)
        (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebra_mul_comm X G) 𝒜 (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraGen X G)
        (Stacks.AlgebraicGeometry.Scheme.Modules.isSymmetricAlgebra_symmetricAlgebra X G)
        ((Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraSheafComparison G).hom ≫ ψ) := by
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun W =>
    ModuleCat.hom_ext (LinearMap.ext fun s => ?_))
  obtain ⟨U⟩ := W
  change (ψ.right.hom.app (op U)).hom (((Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraSheafMap X f).right.hom.app (op U)).hom
      (((ungradedToGradedRight X (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebra X F) (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebra_mul_comm X F)).hom.app
        (op U)).hom (ungradedAlgebraSheafIncl X (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebra X F)
          (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebra_mul_comm X F) 1 U
          ((Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraGen X F).val.app (op U) s)))) =
    (ψ.right.hom.app (op U)).hom
      (((ungradedToGradedRight X (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebra X G) (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebra_mul_comm X G)).hom.app
        (op U)).hom (ungradedAlgebraSheafIncl X (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebra X G)
          (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebra_mul_comm X G) 1 U
          ((Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraGen X G).val.app (op U) (f.val.app (op U) s))))
  rw [ungradedToGradedRight_ungradedAlgebraSheafIncl,
    ungradedToGradedRight_ungradedAlgebraSheafIncl]
  refine congrArg (ψ.right.hom.app (op U)).hom ((Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraSheafMap_ungradedIncl X f (op U) 1
    _).trans (congrArg ((Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebra X G).ungradedIncl 1) ?_))
  exact congrArg (fun φ : F ⟶ (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebra X G).piece 1 => φ.val.app (op U) s)
    (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraGen_comp_symmetricAlgebraUnitalHom X f)

/-- **The functor of points of `𝐕` is natural in the module**: composing `u : W ⟶ 𝐕(𝒢)` with
`𝐕(f) : 𝐕(𝒢) ⟶ 𝐕(ℱ)` precomposes the module morphism attached to `u` with `f : ℱ ⟶ 𝒢`. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv_comp_vectorBundleMap (f : F ⟶ G) (W : Over X)
    (u : W ⟶ Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleOver X (F := G)) :
    Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv F W (u ≫ Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleMap X f) = f ≫ Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv G W u := by
  have := Stacks.AlgebraicGeometry.Scheme.Modules.isAffineHom_vectorBundleOver X (F := F)
  have := Stacks.AlgebraicGeometry.Scheme.Modules.isAffineHom_vectorBundleOver X (F := G)
  have h : (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraSheafComparison F).hom ≫ (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundlePushforwardIso X (F := F)).inv ≫
        pushforwardAlgebraMap (u ≫ Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleMap X f) =
      (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraSheafComparison F).hom ≫ Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraSheafMap X f ≫
        (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundlePushforwardIso X (F := G)).inv ≫ pushforwardAlgebraMap u := by
    rw [pushforwardAlgebraMap_comp, Stacks.AlgebraicGeometry.Scheme.Modules.pushforwardAlgebraMap_vectorBundleMap]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv_apply, Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv_apply, h]
  exact Stacks.AlgebraicGeometry.Scheme.Modules.ungradedAlgebraSheafModuleHomEquiv_symmetricAlgebraSheafMap f _ _

/-- Naturality of `vectorBundleHomEquiv` in the module, on a point given by a module morphism. -/
private theorem _root_.Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv_symm_comp_vectorBundleMap (f : F ⟶ G) (W : Over X)
    (φ : G ⟶ Stacks.AlgebraicGeometry.Scheme.Modules.structurePushforward W.hom) :
    Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv F W ((Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv G W).symm φ ≫ Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleMap X f) = f ≫ φ := by
  rw [Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv_comp_vectorBundleMap, Equiv.apply_symm_apply]

/-- Naturality of `vectorBundleHomEquiv` in the test scheme, on a point given by a module
morphism. -/
private theorem _root_.Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv_comp_symm {W W' : Over X} (a : W' ⟶ W)
    (φ : F ⟶ Stacks.AlgebraicGeometry.Scheme.Modules.structurePushforward W.hom) :
    Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv F W' (a ≫ (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv F W).symm φ) =
      φ ≫ AlgebraSheaf.underlyingModuleMap (pushforwardAlgebraMap a) := by
  rw [Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv_comp, Equiv.apply_symm_apply]

/-! ### Base change -/

section BaseChange

variable {T : Scheme.{u}} (g : T ⟶ X) (F : X.Modules) [F.IsQuasicoherent]

/-- **Transposition along `g`**: a module morphism `g^*ℱ ⟶ h_* 𝒪_W` for a scheme `h : W ⟶ T` over
`T` is the same thing as a module morphism `ℱ ⟶ (h ≫ g)_* 𝒪_W`, by the adjunction `g^* ⊣ g_*`. -/
def _root_.Stacks.AlgebraicGeometry.Scheme.Modules.transposeEquiv (W : Over T) :
    ((Scheme.Modules.pullback g).obj F ⟶ Stacks.AlgebraicGeometry.Scheme.Modules.structurePushforward W.hom) ≃
      (F ⟶ Stacks.AlgebraicGeometry.Scheme.Modules.structurePushforward ((Over.map g).obj W).hom) where
  toFun φ := (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv F _ φ ≫
    ((Scheme.Modules.pushforwardComp W.hom g).app _).hom
  invFun ψ := ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv F _).symm
    (ψ ≫ ((Scheme.Modules.pushforwardComp W.hom g).app _).inv)
  left_inv φ := by simp
  right_inv ψ := by simp

omit [SheafOfModules.IsQuasicoherent F] in
/-- Transposition, written out. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Modules.transposeEquiv_apply (W : Over T)
    (φ : (Scheme.Modules.pullback g).obj F ⟶ Stacks.AlgebraicGeometry.Scheme.Modules.structurePushforward W.hom) :
    Stacks.AlgebraicGeometry.Scheme.Modules.transposeEquiv g F W φ =
      (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv F _ φ ≫
        ((Scheme.Modules.pushforwardComp W.hom g).app _).hom := rfl

/-- The canonical maps on pushed-forward structure sheaves are compatible with pushing forward
along `g`. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Modules.pushforward_map_underlyingModuleMap {W W' : Over T} (a : W' ⟶ W) :
    (Scheme.Modules.pushforward g).map
          (AlgebraSheaf.underlyingModuleMap (pushforwardAlgebraMap a)) ≫
        ((Scheme.Modules.pushforwardComp W'.hom g).app
          (SheafOfModules.unit W'.left.ringCatSheaf)).hom =
      ((Scheme.Modules.pushforwardComp W.hom g).app
          (SheafOfModules.unit W.left.ringCatSheaf)).hom ≫
        AlgebraSheaf.underlyingModuleMap (pushforwardAlgebraMap ((Over.map g).map a)) := by
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U =>
    ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
  obtain ⟨U⟩ := U
  change ((pushforwardAlgebraMap a).right.hom.app (op (g ⁻¹ᵁ U))).hom x =
    ((pushforwardAlgebraMap ((Over.map g).map a)).right.hom.app (op U)).hom x
  rw [pushforwardAlgebraMap_app a (g ⁻¹ᵁ U) (Over.w a ▸ le_rfl),
    pushforwardAlgebraMap_app ((Over.map g).map a) U (Over.w ((Over.map g).map a) ▸ le_rfl)]
  rfl

omit [SheafOfModules.IsQuasicoherent F] in
/-- **Transposition is natural in the test scheme.** -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Modules.transposeEquiv_comp {W W' : Over T} (a : W' ⟶ W)
    (φ : (Scheme.Modules.pullback g).obj F ⟶ Stacks.AlgebraicGeometry.Scheme.Modules.structurePushforward W.hom) :
    Stacks.AlgebraicGeometry.Scheme.Modules.transposeEquiv g F W' (φ ≫ AlgebraSheaf.underlyingModuleMap (pushforwardAlgebraMap a)) =
      Stacks.AlgebraicGeometry.Scheme.Modules.transposeEquiv g F W φ ≫
        AlgebraSheaf.underlyingModuleMap (pushforwardAlgebraMap ((Over.map g).map a)) := by
  rw [Stacks.AlgebraicGeometry.Scheme.Modules.transposeEquiv_apply, Stacks.AlgebraicGeometry.Scheme.Modules.transposeEquiv_apply]
  exact (congrArg (· ≫ ((Scheme.Modules.pushforwardComp W'.hom g).app _).hom)
      (Adjunction.homEquiv_naturality_right _ φ _)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (Stacks.AlgebraicGeometry.Scheme.Modules.pushforward_map_underlyingModuleMap g a)).trans (Category.assoc _ _ _).symm))

variable [((Scheme.Modules.pullback g).obj F).IsQuasicoherent]

/-- **The base change of a vector bundle, on points**: a morphism `W ⟶ 𝐕(g^*ℱ)` over `T` is the
same thing as a morphism `W ⟶ 𝐕(ℱ) ×_X T` over `T`. -/
def _root_.Stacks.AlgebraicGeometry.Scheme.Modules.baseChangeHomEquiv (W : Over T) :
    (W ⟶ Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleOver T (F := (Scheme.Modules.pullback g).obj F)) ≃
      (W ⟶ (Over.pullback g).obj (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleOver X (F := F))) :=
  (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv _ W).trans <| (Stacks.AlgebraicGeometry.Scheme.Modules.transposeEquiv g F W).trans <|
    (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv F ((Over.map g).obj W)).symm.trans
      ((Over.mapPullbackAdj g).homEquiv _ _)

/-- The base-change bijection is natural in the test scheme. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Modules.baseChangeHomEquiv_comp {W W' : Over T} (a : W' ⟶ W)
    (u : W ⟶ Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleOver T (F := (Scheme.Modules.pullback g).obj F)) :
    Stacks.AlgebraicGeometry.Scheme.Modules.baseChangeHomEquiv g F W' (a ≫ u) = a ≫ Stacks.AlgebraicGeometry.Scheme.Modules.baseChangeHomEquiv g F W u := by
  have h1 : (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv F ((Over.map g).obj W')).symm
        (Stacks.AlgebraicGeometry.Scheme.Modules.transposeEquiv g F W' (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv _ W' (a ≫ u))) =
      (Over.map g).map a ≫ (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv F ((Over.map g).obj W)).symm
        (Stacks.AlgebraicGeometry.Scheme.Modules.transposeEquiv g F W (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv _ W u)) :=
    (Equiv.symm_apply_eq _).2 <|
      ((congrArg (Stacks.AlgebraicGeometry.Scheme.Modules.transposeEquiv g F W') (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv_comp _ a u)).trans
        (Stacks.AlgebraicGeometry.Scheme.Modules.transposeEquiv_comp g F a _)).trans
        (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv_comp_symm ((Over.map g).map a) _).symm
  exact (congrArg ((Over.mapPullbackAdj g).homEquiv W' _) h1).trans
    ((Over.mapPullbackAdj g).homEquiv_naturality_left _ _)

/-- **The vector bundle of a pullback is the pullback of the vector bundle**:
`𝐕(g^*ℱ) ≅ 𝐕(ℱ) ×_X T` as schemes over `T`. -/
@[ega "II 1.7.11"]
def _root_.Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleBaseChangeIso :
    Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleOver T (F := (Scheme.Modules.pullback g).obj F) ≅
      (Over.pullback g).obj (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleOver X (F := F)) where
  hom := Stacks.AlgebraicGeometry.Scheme.Modules.baseChangeHomEquiv g F _ (𝟙 _)
  inv := (Stacks.AlgebraicGeometry.Scheme.Modules.baseChangeHomEquiv g F _).symm (𝟙 _)
  hom_inv_id := by
    apply (Stacks.AlgebraicGeometry.Scheme.Modules.baseChangeHomEquiv g F _).injective
    rw [Stacks.AlgebraicGeometry.Scheme.Modules.baseChangeHomEquiv_comp, Equiv.apply_symm_apply, Category.comp_id]
  inv_hom_id := by
    rw [← Stacks.AlgebraicGeometry.Scheme.Modules.baseChangeHomEquiv_comp, Category.comp_id, Equiv.apply_symm_apply]

/-- The base-change bijection is composition with the base-change isomorphism. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Modules.baseChangeHomEquiv_eq (W : Over T)
    (u : W ⟶ Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleOver T (F := (Scheme.Modules.pullback g).obj F)) :
    Stacks.AlgebraicGeometry.Scheme.Modules.baseChangeHomEquiv g F W u = u ≫ (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleBaseChangeIso g F).hom := by
  rw [← Category.comp_id u, Stacks.AlgebraicGeometry.Scheme.Modules.baseChangeHomEquiv_comp, Category.comp_id]
  rfl

/-- **The base-change morphism `𝐕(g^*ℱ) ⟶ 𝐕(ℱ)`**, the second projection of the base-change
isomorphism. -/
def _root_.Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleBaseChangeMap :
    Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundle T ((Scheme.Modules.pullback g).obj F) ⟶ Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundle X F :=
  (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleBaseChangeIso g F).hom.left ≫ pullback.fst _ _

/-- **The base-change square of a vector bundle is cartesian**:
`𝐕(g^*ℱ) = 𝐕(ℱ) ×_X T`, the maps being the base-change morphism and the two projections. -/
@[ega "II 1.7.11"]
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Modules.isPullback_vectorBundleBaseChangeMap :
    IsPullback (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleBaseChangeMap g F)
      (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleToBase T ((Scheme.Modules.pullback g).obj F)) (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleToBase X F) g := by
  refine (IsPullback.of_hasPullback (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleToBase X F) g).of_iso
    ((Over.forget T).mapIso (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleBaseChangeIso g F)).symm (Iso.refl _) (Iso.refl _)
    (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · simp [Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleBaseChangeMap]
  · have h := Over.w (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleBaseChangeIso g F).inv
    simp only [Iso.symm_hom, Functor.mapIso_inv, Over.forget_map,
      Iso.refl_hom, Category.comp_id]
    exact h.symm

/-- The base-change morphism as a morphism of schemes over `X`, out of `𝐕(g^*ℱ)` viewed over `X`
through `g`: the point of `𝐕(ℱ)` whose module morphism is the transpose of the tautological one. -/
def _root_.Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleBaseChangeOver :
    (Over.map g).obj (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleOver T (F := (Scheme.Modules.pullback g).obj F)) ⟶
      Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleOver X (F := F) :=
  (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv F _).symm
    (Stacks.AlgebraicGeometry.Scheme.Modules.transposeEquiv g F _ (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv _ _ (𝟙 _)))

/-- The base-change morphism `𝐕(g^*ℱ) ⟶ 𝐕(ℱ)` is the underlying morphism of schemes of
`vectorBundleBaseChangeOver`. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleBaseChangeMap_eq :
    Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleBaseChangeMap g F = (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleBaseChangeOver g F).left := by
  have h : Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleBaseChangeOver g F = ((Over.mapPullbackAdj g).homEquiv
      (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleOver T (F := (Scheme.Modules.pullback g).obj F))
      (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleOver X (F := F))).symm (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleBaseChangeIso g F).hom :=
    (((Over.mapPullbackAdj g).homEquiv _ _).symm_apply_apply _).symm
  rw [h, Adjunction.homEquiv_counit]
  simp [Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleBaseChangeMap]

/-- The base-change morphism over `X` commutes with the morphisms induced by a morphism of
modules. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleBaseChangeOver_naturality {G : X.Modules}
    [G.IsQuasicoherent] [((Scheme.Modules.pullback g).obj G).IsQuasicoherent] (f : F ⟶ G) :
    (Over.map g).map (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleMap T ((Scheme.Modules.pullback g).map f)) ≫
        Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleBaseChangeOver g F =
      Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleBaseChangeOver g G ≫ Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleMap X f := by
  apply (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv F _).injective
  have hτ : Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv ((Scheme.Modules.pullback g).obj F) _
      (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleMap T ((Scheme.Modules.pullback g).map f)) =
      (Scheme.Modules.pullback g).map f ≫
        Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv ((Scheme.Modules.pullback g).obj G) _ (𝟙 _) :=
    (congrArg (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv ((Scheme.Modules.pullback g).obj F) _)
      (Category.id_comp _).symm).trans (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv_comp_vectorBundleMap _ _ _)
  have hτ' : Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv ((Scheme.Modules.pullback g).obj F) _
      (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleMap T ((Scheme.Modules.pullback g).map f)) =
      Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv ((Scheme.Modules.pullback g).obj F) _ (𝟙 _) ≫
        AlgebraSheaf.underlyingModuleMap
          (pushforwardAlgebraMap (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleMap T ((Scheme.Modules.pullback g).map f))) :=
    (congrArg (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv ((Scheme.Modules.pullback g).obj F) _)
      (Category.comp_id _).symm).trans (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv_comp _ _ _)
  have ht : Stacks.AlgebraicGeometry.Scheme.Modules.transposeEquiv g F _ ((Scheme.Modules.pullback g).map f ≫
        Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv ((Scheme.Modules.pullback g).obj G) _ (𝟙 _)) =
      f ≫ Stacks.AlgebraicGeometry.Scheme.Modules.transposeEquiv g G _ (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv ((Scheme.Modules.pullback g).obj G) _ (𝟙 _)) :=
    (congrArg (· ≫ ((Scheme.Modules.pushforwardComp
        (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleOver T (F := (Scheme.Modules.pullback g).obj G)).hom g).app _).hom)
      (Adjunction.homEquiv_naturality_left (Scheme.Modules.pullbackPushforwardAdjunction g) f
        (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv ((Scheme.Modules.pullback g).obj G) _ (𝟙 _)))).trans
      (Category.assoc _ _ _)
  refine (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv_comp_symm ((Over.map g).map
    (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleMap T ((Scheme.Modules.pullback g).map f))) _).trans ?_
  refine (Stacks.AlgebraicGeometry.Scheme.Modules.transposeEquiv_comp g F (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleMap T ((Scheme.Modules.pullback g).map f))
    _).symm.trans ?_
  refine (congrArg (Stacks.AlgebraicGeometry.Scheme.Modules.transposeEquiv g F _) (hτ'.symm.trans hτ)).trans ?_
  exact ht.trans (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv_symm_comp_vectorBundleMap f _ _).symm

/-- **The base-change morphism commutes with the morphisms induced by a morphism of modules**:
for `f : ℱ ⟶ 𝒢` the square `𝐕(g^*𝒢) ⟶ 𝐕(g^*ℱ) ⟶ 𝐕(ℱ)`, `𝐕(g^*𝒢) ⟶ 𝐕(𝒢) ⟶ 𝐕(ℱ)` commutes. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleMap_pullback_comp_vectorBundleBaseChangeMap {G : X.Modules}
    [G.IsQuasicoherent] [((Scheme.Modules.pullback g).obj G).IsQuasicoherent] (f : F ⟶ G) :
    (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleMap T ((Scheme.Modules.pullback g).map f)).left ≫
        Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleBaseChangeMap g F =
      Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleBaseChangeMap g G ≫ (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleMap X f).left := by
  rw [Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleBaseChangeMap_eq, Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleBaseChangeMap_eq]
  exact congrArg (fun h => h.left) (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleBaseChangeOver_naturality g F f)

end BaseChange


/-! ### The zero section, and the fibre of a surjection over it -/

section ZeroSection

variable {X : Scheme.{u}}

/-- **The zero section `o : X ⟶ 𝐕(ℱ)` as a morphism over `X`**, the point of `𝐕(ℱ)` over `𝟙 X`
whose module morphism is zero. The underlying morphism of schemes is the zero section that
`AlgebraicGeometry.Scheme.Modules.vectorBundleZeroSection` cuts out by the augmentation of
`Sym(ℱ)`; here it is read off the functor of points `vectorBundleHomEquiv`. -/
@[ega "II 1.7.9", sga "6 IX 1.6"]
def _root_.Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleOverZeroSection (F : X.Modules) [F.IsQuasicoherent] :
    Over.mk (𝟙 X) ⟶ Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleOver X (F := F) :=
  (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv F _).symm (0 : F ⟶ Stacks.AlgebraicGeometry.Scheme.Modules.structurePushforward (𝟙 X))

/-- The module morphism of the zero section is zero. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv_vectorBundleOverZeroSection (F : X.Modules) [F.IsQuasicoherent] :
    Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv F _ (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleOverZeroSection F) =
      (0 : F ⟶ Stacks.AlgebraicGeometry.Scheme.Modules.structurePushforward (𝟙 X)) :=
  (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv F _).apply_symm_apply _

/-- The zero section is a section of the projection. -/
@[reassoc]
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleOverZeroSection_left_comp (F : X.Modules) [F.IsQuasicoherent] :
    (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleOverZeroSection F).left ≫ Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleToBase X F = 𝟙 X :=
  Over.w (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleOverZeroSection F)

/-- **A point factors through the zero section exactly when its module morphism vanishes.** The
module morphism of the composite of a morphism `W ⟶ X` with the zero section is zero. -/
@[ega "II 1.7.9" "partial"]
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv_comp_vectorBundleOverZeroSection (F : X.Modules) [F.IsQuasicoherent]
    {W : Over X} (a : W ⟶ Over.mk (𝟙 X)) :
    Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv F W (a ≫ Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleOverZeroSection F) =
      (0 : F ⟶ Stacks.AlgebraicGeometry.Scheme.Modules.structurePushforward W.hom) :=
  (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv_comp F a _).trans ((congrArg (· ≫ _)
    (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv_vectorBundleOverZeroSection F)).trans Limits.zero_comp)

variable {A B C : X.Modules} [A.IsQuasicoherent] [B.IsQuasicoherent]
  [C.IsQuasicoherent] (f : A ⟶ B) (g : B ⟶ C) (w : f ≫ g = 0)
  (hg : IsColimit (CokernelCofork.ofπ g w))

include w in
/-- The square of `AlgebraicGeometry.Scheme.Modules.isPullback_vectorBundleMap_zeroSection`
commutes, as a square of schemes over `X`. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleMap_comp_vectorBundleMap_eq_zeroSection :
    Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleMap X g ≫ Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleMap X f =
      Over.homMk (U := Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleOver X (F := C)) (V := Over.mk (𝟙 X))
        (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleToBase X C) (Category.comp_id _) ≫ Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleOverZeroSection A := by
  apply (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv A _).injective
  refine (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv_comp_vectorBundleMap f _ _).trans ?_
  refine Eq.trans ?_ (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv_comp_vectorBundleOverZeroSection A _).symm
  refine (congrArg (f ≫ ·) ((congrArg (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv B _) (Category.id_comp _).symm).trans
    (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv_comp_vectorBundleMap g _ _))).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) w).trans Limits.zero_comp)

variable {f g w} {W : Scheme.{u}} (x : W ⟶ Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundle X B) (y : W ⟶ X)
  (hxy : x ≫ (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleMap X f).left = y ≫ (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleOverZeroSection A).left)

include hxy in
/-- A point `x` of `𝐕(ℬ)` whose image in `𝐕(𝒜)` is `y` followed by the zero section lies over
`y`. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Modules.cokernelFibre_comp_toBase : x ≫ Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleToBase X B = y := by
  rw [← Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleMap_left_comp X f, ← Category.assoc, hxy, Category.assoc,
    Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleOverZeroSection_left_comp, Category.comp_id]

/-- The point of `𝐕(ℬ)` over `y` given by `x`, as a morphism of schemes over `X`. -/
def _root_.Stacks.AlgebraicGeometry.Scheme.Modules.cokernelFibrePoint : Over.mk y ⟶ Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleOver X (F := B) :=
  Over.homMk x (Stacks.AlgebraicGeometry.Scheme.Modules.cokernelFibre_comp_toBase x y hxy)

include hxy in
/-- The module morphism of `cokernelFibrePoint x y hxy` vanishes on `𝒜`. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Modules.comp_cokernelFibrePoint_eq_zero :
    f ≫ Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv B (Over.mk y) (Stacks.AlgebraicGeometry.Scheme.Modules.cokernelFibrePoint x y hxy) = 0 := by
  refine (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv_comp_vectorBundleMap f (Over.mk y)
    (Stacks.AlgebraicGeometry.Scheme.Modules.cokernelFibrePoint x y hxy)).symm.trans ?_
  refine Eq.trans ?_ (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv_comp_vectorBundleOverZeroSection A
    (Over.homMk (U := Over.mk y) (V := Over.mk (𝟙 X)) y (Category.comp_id _)))
  exact congrArg (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv A (Over.mk y)) (Over.OverMorphism.ext hxy)

/-- The module morphism `𝒞 ⟶ y_* 𝒪_W` through which the module morphism of `x` factors. -/
def _root_.Stacks.AlgebraicGeometry.Scheme.Modules.cokernelFibreDesc : C ⟶ Stacks.AlgebraicGeometry.Scheme.Modules.structurePushforward y :=
  hg.desc (CokernelCofork.ofπ _ (Stacks.AlgebraicGeometry.Scheme.Modules.comp_cokernelFibrePoint_eq_zero x y hxy))

omit [SheafOfModules.IsQuasicoherent C] in
/-- The module morphism of `cokernelFibrePoint x y hxy` is `g` followed by
`cokernelFibreDesc hg x y hxy`. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Modules.cokernelFibreDesc_spec :
    g ≫ Stacks.AlgebraicGeometry.Scheme.Modules.cokernelFibreDesc hg x y hxy =
      Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv B (Over.mk y) (Stacks.AlgebraicGeometry.Scheme.Modules.cokernelFibrePoint x y hxy) :=
  Cofork.IsColimit.π_desc hg

/-- **The lift to `𝐕(𝒞)`** of a point of `𝐕(ℬ)` lying over the zero section of `𝐕(𝒜)`. -/
def _root_.Stacks.AlgebraicGeometry.Scheme.Modules.cokernelFibreLift : Over.mk y ⟶ Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleOver X (F := C) :=
  (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv C (Over.mk y)).symm (Stacks.AlgebraicGeometry.Scheme.Modules.cokernelFibreDesc hg x y hxy)

/-- The lift `cokernelFibreLift hg x y hxy` composed with `𝐕(𝒞) ⟶ 𝐕(ℬ)` is the point given by
`x`. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Modules.cokernelFibreLift_comp :
    Stacks.AlgebraicGeometry.Scheme.Modules.cokernelFibreLift hg x y hxy ≫ Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleMap X g = Stacks.AlgebraicGeometry.Scheme.Modules.cokernelFibrePoint x y hxy := by
  apply (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv B (Over.mk y)).injective
  exact (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv_symm_comp_vectorBundleMap g (Over.mk y) _).trans
    (Stacks.AlgebraicGeometry.Scheme.Modules.cokernelFibreDesc_spec hg x y hxy)

/-- A morphism `Over.mk y ⟶ 𝐕(𝒞)` whose composite with `𝐕(𝒞) ⟶ 𝐕(ℬ)` is `x` equals
`cokernelFibreLift hg x y hxy`. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Modules.cokernelFibreLift_unique (m : Over.mk y ⟶ Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleOver X (F := C))
    (hm : m.left ≫ (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleMap X g).left = x) : m = Stacks.AlgebraicGeometry.Scheme.Modules.cokernelFibreLift hg x y hxy := by
  refine ((Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv C (Over.mk y)).symm_apply_apply m).symm.trans
    (congrArg (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv C (Over.mk y)).symm ?_)
  refine Cofork.IsColimit.hom_ext hg ?_
  refine (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv_comp_vectorBundleMap g (Over.mk y) m).symm.trans ?_
  refine Eq.trans ?_ (Stacks.AlgebraicGeometry.Scheme.Modules.cokernelFibreDesc_spec hg x y hxy).symm
  exact congrArg (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv B (Over.mk y)) (Over.OverMorphism.ext hm)

variable (f g w) in
include hg in
/-- **The vector bundle of a cokernel is the fibre over the zero section.** For `ℬ ⟶ 𝒞` the
cokernel of `𝒜 ⟶ ℬ`, the square formed by `𝐕(𝒞) ⟶ 𝐕(ℬ)`, the projection `𝐕(𝒞) ⟶ X`, the zero
section `X ⟶ 𝐕(𝒜)` and `𝐕(ℬ) ⟶ 𝐕(𝒜)` is cartesian: a point of `𝐕(ℬ)` lies over the zero section of
`𝐕(𝒜)` exactly when its module morphism kills `𝒜`, that is factors through `𝒞`. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Modules.isPullback_vectorBundleMap_zeroSection :
    IsPullback (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleMap X g).left (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleToBase X C) (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleMap X f).left
      (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleOverZeroSection A).left :=
  IsPullback.of_isLimit (PullbackCone.IsLimit.mk
    (congrArg (fun h => h.left) (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleMap_comp_vectorBundleMap_eq_zeroSection f g w))
    (fun s => (Stacks.AlgebraicGeometry.Scheme.Modules.cokernelFibreLift hg s.fst s.snd s.condition).left)
    (fun s => congrArg (fun h => h.left) (Stacks.AlgebraicGeometry.Scheme.Modules.cokernelFibreLift_comp hg s.fst s.snd s.condition))
    (fun s => Over.w (Stacks.AlgebraicGeometry.Scheme.Modules.cokernelFibreLift hg s.fst s.snd s.condition))
    (fun s m h₁ h₂ => congrArg (fun h => h.left)
      (Stacks.AlgebraicGeometry.Scheme.Modules.cokernelFibreLift_unique hg s.fst s.snd s.condition (Over.homMk m h₂) h₁)))

/-- **The morphism induced by a morphism of modules carries the zero section to the zero
section.** -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleOverZeroSection_comp_vectorBundleMap {F G : X.Modules} [F.IsQuasicoherent]
    [G.IsQuasicoherent] (f : F ⟶ G) :
    Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleOverZeroSection G ≫ Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleMap X f = Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleOverZeroSection F := by
  apply (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv F _).injective
  exact (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv_symm_comp_vectorBundleMap f _ _).trans
    (Limits.comp_zero.trans (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv_vectorBundleOverZeroSection F).symm)

/-- Transposition along `g` carries the zero morphism to the zero morphism. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Modules.transposeEquiv_zero {T : Scheme.{u}} (g : T ⟶ X) (F : X.Modules) [F.IsQuasicoherent]
    (W : Over T) :
    Stacks.AlgebraicGeometry.Scheme.Modules.transposeEquiv g F W 0 = 0 := by
  rw [Stacks.AlgebraicGeometry.Scheme.Modules.transposeEquiv_apply, Adjunction.homEquiv_unit, Functor.map_zero, Limits.comp_zero,
    Limits.zero_comp]

/-- **The base-change morphism carries the zero section to the zero section**: for `g : T ⟶ X`,
the zero section of `𝐕(g^*ℱ)` followed by `𝐕(g^*ℱ) ⟶ 𝐕(ℱ)` is `g` followed by the zero section
of `𝐕(ℱ)`. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleOverZeroSection_comp_vectorBundleBaseChangeMap {T : Scheme.{u}} (g : T ⟶ X)
    (F : X.Modules) [F.IsQuasicoherent] [((Scheme.Modules.pullback g).obj F).IsQuasicoherent] :
    (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleOverZeroSection ((Scheme.Modules.pullback g).obj F)).left ≫
        Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleBaseChangeMap g F =
      g ≫ (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleOverZeroSection F).left := by
  rw [Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleBaseChangeMap_eq]
  let o' := Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleOverZeroSection ((Scheme.Modules.pullback g).obj F)
  let a := (Over.map g).map o'
  let τ := Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv ((Scheme.Modules.pullback g).obj F)
    (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleOver T (F := (Scheme.Modules.pullback g).obj F)) (𝟙 _)
  have h4 : τ ≫ AlgebraSheaf.underlyingModuleMap (pushforwardAlgebraMap o') =
      (0 : (Scheme.Modules.pullback g).obj F ⟶ Stacks.AlgebraicGeometry.Scheme.Modules.structurePushforward (𝟙 T)) :=
    (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv_comp ((Scheme.Modules.pullback g).obj F) o' (𝟙 _)).symm.trans
      ((congrArg (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv ((Scheme.Modules.pullback g).obj F) (Over.mk (𝟙 T)))
        (Category.comp_id o')).trans
        (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv_vectorBundleOverZeroSection ((Scheme.Modules.pullback g).obj F)))
  have h : a ≫ Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleBaseChangeOver g F =
      Over.homMk (U := (Over.map g).obj (Over.mk (𝟙 T))) (V := Over.mk (𝟙 X)) g
        (by simp) ≫ Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleOverZeroSection F := by
    apply (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv F ((Over.map g).obj (Over.mk (𝟙 T)))).injective
    refine (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv_comp_symm a _).trans ?_
    refine Eq.trans ?_ (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleHomEquiv_comp_vectorBundleOverZeroSection F _).symm
    refine (Stacks.AlgebraicGeometry.Scheme.Modules.transposeEquiv_comp g F o' τ).symm.trans ?_
    exact (congrArg (Stacks.AlgebraicGeometry.Scheme.Modules.transposeEquiv g F (Over.mk (𝟙 T))) h4).trans (Stacks.AlgebraicGeometry.Scheme.Modules.transposeEquiv_zero g F _)
  exact congrArg (fun h => h.left) h

end ZeroSection

end AlgebraicGeometry.Scheme.Modules

end
