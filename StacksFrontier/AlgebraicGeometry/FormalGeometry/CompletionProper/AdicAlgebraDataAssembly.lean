module

public import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionProper.AdicUnitFromSystem
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.ModuleAlgebraData
public import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionProper.TensorComparisonAssociator
public import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionProper.AdicAlgebraAssembly
public import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionProper.AdicAlgebraMultiplicationDescent

/-!
# The associativity and left unit laws of the descended multiplication

`AlgebraicGeometry.existsUnique_multiplication_of_adicAlgebraModuleSystem` descends the
multiplications of a cartesian system `(B n)` of quasi-coherent algebra sheaves to a morphism
`μ : 𝒩 ⊗ 𝒩 ⟶ 𝒩` on the algebraization `𝒩`. This file proves that the induced multiplication on
local sections is associative and has the descended unit as a left unit, and assembles the
resulting `Stacks.FundamentalGroup.ModuleAlgebraData` on `𝒩`.

## Main definitions

* `AlgebraicGeometry.properModule`: the algebraization, as an object of
  `AlgebraicGeometry.Scheme.Modules`.
* `AlgebraicGeometry.moduleAlgebraDataOfAdicAlgebraModuleSystem`: the
  `Stacks.FundamentalGroup.ModuleAlgebraData` on the algebraization.

## Main results

* `AlgebraicGeometry.mulPresheafOfHom_assoc`: the sheaf-level identity
  `(μ ▷ E) ≫ μ = α ≫ (E ◁ μ) ≫ μ` makes the induced multiplication associative on local
  sections.
* `AlgebraicGeometry.mulPresheafOfHom_one_mul`: the sheaf-level identity
  `λ⁻¹ ≫ (η ▷ E) ≫ μ = 𝟙 E` makes `η(1)` a left unit on local sections.
* `AlgebraicGeometry.eq_of_map_eq_tensorCube`: two morphisms out of the tensor cube of the
  algebraization that agree on every adic thickening are equal.
* `AlgebraicGeometry.hom_assoc_of_adicAlgebraMulApp`: the descended multiplication is
  associative.
* `AlgebraicGeometry.hom_one_of_adicAlgebraMulApp`: the descended unit is a left unit for the
  descended multiplication.
* `AlgebraicGeometry.exists_moduleAlgebraData_of_adicAlgebraModuleSystem`: the algebraization
  carries a `Stacks.FundamentalGroup.ModuleAlgebraData`.

## References

* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 088F](https://stacks.math.columbia.edu/tag/088F)
* [Stacks Project, Tag 09ZT](https://stacks.math.columbia.edu/tag/09ZT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct
open Stacks.Algebraization (HasProperSupport)
open Stacks.RelativeSpec (AlgebraSheaf)
open Stacks.RelativeSpec.AlgebraSheaf (multiplication unitModuleMap)
open Stacks.AffineAlgebraEquivalence (algebraPullback)
open Stacks.SheafOfModules.TensorStalkRingedSpace (toTensorSheafSection)
open Stacks.PullbackTensorCoherence (tmul tensor_hom_ext₂ whiskerLeft_tmul whiskerRight_tmul
  associator_hom_tmul leftUnitor_hom_tmul oneSec)
open Stacks.SheafOfModules (comp_val_app_apply)

universe u

namespace AlgebraicGeometry

attribute [local instance] Stacks.AlgebraicGeometry.monoidalOfScheme Stacks.AlgebraicGeometry.moduleOnSectionsAtSchemePresheaf

/-! ### The section-level associativity from the sheaf-level one -/

/-- If `μ : E ⊗ E ⟶ E` satisfies the sheaf-level associativity
`(μ ▷ E) ≫ μ = α ≫ (E ◁ μ) ≫ μ` on the tensor cube, then the multiplication
`AlgebraicGeometry.mulPresheafOfHom E μ` is associative on local sections. -/
public theorem _root_.Stacks.AlgebraicGeometry.mulPresheafOfHom_assoc {Y : Scheme.{u}} (E : Y.Modules)
    (μ : (E ⊗ E : Y.Modules) ⟶ E)
    (hassoc : (μ ▷ E) ≫ μ = (α_ E E E).hom ≫ (E ◁ μ) ≫ μ)
    (U : (Y.Opens)ᵒᵖ) (x y z : E.val.obj U) :
    PresheafOfModules.Hom.app (Stacks.AlgebraicGeometry.mulPresheafOfHom E μ) U
        (PresheafOfModules.Hom.app (Stacks.AlgebraicGeometry.mulPresheafOfHom E μ) U (x ⊗ₜ[Γ(Y, U.unop)] y) ⊗ₜ z) =
      PresheafOfModules.Hom.app (Stacks.AlgebraicGeometry.mulPresheafOfHom E μ) U
        (x ⊗ₜ PresheafOfModules.Hom.app (Stacks.AlgebraicGeometry.mulPresheafOfHom E μ) U (y ⊗ₜ[Γ(Y, U.unop)] z)) := by
  refine Eq.trans ?_ (Eq.trans (congrArg
    (fun k : (E ⊗ E : Y.Modules) ⊗ E ⟶ E =>
      (k.val.app U).hom (tmul Y.toRingedSpace (E ⊗ E : Y.Modules) E U
        (tmul Y.toRingedSpace E E U x y) z)) hassoc) ?_)
  · exact ((comp_val_app_apply _ _ U _).trans
      (congrArg (fun t => (μ.val.app U).hom t)
        (whiskerRight_tmul μ U (tmul Y.toRingedSpace E E U x y) z))).symm
  · exact (comp_val_app_apply _ _ U _).trans
      ((congrArg (fun t => (((E ◁ μ) ≫ μ).val.app U).hom t)
          (associator_hom_tmul U x y z)).trans
        ((comp_val_app_apply _ _ U _).trans
          (congrArg (fun t => (μ.val.app U).hom t)
            (whiskerLeft_tmul μ U x (tmul Y.toRingedSpace E E U y z)))))

/-- The algebraization `P.obj.obj`, as an object of `AlgebraicGeometry.Scheme.Modules`. -/
public def _root_.Stacks.AlgebraicGeometry.properModule {X S : Scheme.{u}} {f : X ⟶ S} [LocallyOfFiniteType f]
    (P : Stacks.Algebraization.CoherentModulesProperOver f) : X.Modules := P.obj.obj


/-! ### The section-level left unit law from the sheaf-level one -/

/-- If `λ⁻¹ ≫ (η ▷ E) ≫ μ` is the identity of `E`, then `η(1)` is a left unit for the
multiplication `AlgebraicGeometry.mulPresheafOfHom E μ` on local sections. -/
public theorem _root_.Stacks.AlgebraicGeometry.mulPresheafOfHom_one_mul {Y : Scheme.{u}} (E : Y.Modules)
    (μ : (E ⊗ E : Y.Modules) ⟶ E) (η : (𝟙_ Y.Modules) ⟶ E)
    (hone : (λ_ E).inv ≫ (η ▷ E) ≫ μ = 𝟙 E)
    (U : (Y.Opens)ᵒᵖ) (x : E.val.obj U) :
    PresheafOfModules.Hom.app (Stacks.AlgebraicGeometry.mulPresheafOfHom E μ) U
        (η.val.app U (1 : Γ(Y, U.unop)) ⊗ₜ x) = x := by
  have hunitor : ((λ_ E).hom.val.app U).hom
      (tmul Y.toRingedSpace (𝟙_ Y.Modules) E U (oneSec Y.toRingedSpace U) x) = x := by
    refine (leftUnitor_hom_tmul U (oneSec Y.toRingedSpace U) x).trans ?_
    simp [Stacks.PullbackTensorCoherence.oneSec]
  have hinv : ((λ_ E).inv.val.app U).hom x =
      tmul Y.toRingedSpace (𝟙_ Y.Modules) E U (oneSec Y.toRingedSpace U) x :=
    (congrArg ((λ_ E).inv.val.app U).hom hunitor).symm.trans
      (Stacks.SheafOfModules.inv_val_app_hom_val_app
        (show ((𝟙_ Y.Modules) ⊗ E : Y.Modules) ≅ E from λ_ E) U _)
  refine Eq.trans ?_ (congrArg (fun k : E ⟶ E => (k.val.app U).hom x) hone)
  exact (((congrArg (fun t => (μ.val.app U).hom t)
        (whiskerRight_tmul η U (oneSec Y.toRingedSpace U) x)).symm.trans
      (congrArg (fun t => (μ.val.app U).hom (((η ▷ E).val.app U).hom t)) hinv.symm)).trans
    ((comp_val_app_apply _ _ U _).symm.trans (comp_val_app_apply _ _ U _).symm))

/-! ### The descent of the associativity and of the left unit law -/

section Descent

variable (A : Type u) [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{u}}
  (f : X ⟶ Spec (.of A)) [LocallyOfFiniteType f]
  (hpullback : ∀ {T S : Scheme.{u}} (g : T ⟶ S) (E : AlgebraSheaf S),
    AlgebraSheaf.IsQuasicoherent E → Stacks.AlgebraicGeometry.AlgebraPullbackModuleIso g E)
  (B : ∀ n : ℕ, AlgebraSheaf (Stacks.AlgebraicGeometry.adicBaseChange A I f n))
  (hqc : ∀ n, AlgebraSheaf.IsQuasicoherent (B n))
  (hBtrans : ∀ n, Nonempty
    ((algebraPullback (Stacks.AlgebraicGeometry.adicBaseChangeSucc A I f n)).obj (B (n + 1)) ≅ B n))
  (hMcoh : ∀ n, Stacks.Root.SheafOfModules.IsCoherent.{u} (AlgebraSheaf.underlyingModule (B n)))
  (hM0 : HasProperSupport (pullback.snd f (Stacks.AlgebraicGeometry.adicThickeningι A I 0))
    (AlgebraSheaf.underlyingModule (B 0)))
  (P : Stacks.Algebraization.CoherentModulesProperOver f)
  (e : (Stacks.AlgebraicGeometry.adicThickeningCompletionFunctor A I f).obj P ≅
    Stacks.AlgebraicGeometry.adicAlgebraModuleSystem A I f hpullback B hqc hBtrans hMcoh hM0)

/-- The two directions of an isomorphism of adic systems cancel on each component:
`e.inv.app n ≫ e.hom.app n = 𝟙`. -/
public theorem _root_.Stacks.AlgebraicGeometry.inv_app_comp_hom_app (n : ℕ) :
    e.inv.app n ≫ e.hom.app n = 𝟙 (AlgebraSheaf.underlyingModule (B n)) :=
  congrArg (fun t : Stacks.AlgebraicGeometry.adicAlgebraModuleSystem A I f hpullback B hqc hBtrans hMcoh hM0 ⟶
      Stacks.AlgebraicGeometry.adicAlgebraModuleSystem A I f hpullback B hqc hBtrans hMcoh hM0 => t.app n) e.inv_hom_id

/-- If `μ : 𝒩 ⊗ 𝒩 ⟶ 𝒩` restricts to `AlgebraicGeometry.adicAlgebraMulApp` on every adic
thickening, then the two bracketings `(μ ▷ 𝒩) ≫ μ` and `α ≫ (𝒩 ◁ μ) ≫ μ` agree after pullback
to the `n`-th thickening. -/
public theorem _root_.Stacks.AlgebraicGeometry.map_assoc_adicAlgebraMulApp
    (μ : (Stacks.AlgebraicGeometry.properModule P ⊗ Stacks.AlgebraicGeometry.properModule P) ⟶ Stacks.AlgebraicGeometry.properModule P)
    (hμ : ∀ n : ℕ,
      (Scheme.Modules.pullback (pullback.fst f (Stacks.AlgebraicGeometry.adicThickeningι A I n))).map μ =
        Stacks.AlgebraicGeometry.adicAlgebraMulApp A I f hpullback B hqc hBtrans hMcoh hM0 P e n)
    (n : ℕ) :
    (Scheme.Modules.pullback (pullback.fst f (Stacks.AlgebraicGeometry.adicThickeningι A I n))).map
        ((μ ▷ Stacks.AlgebraicGeometry.properModule P) ≫ μ) =
      (Scheme.Modules.pullback (pullback.fst f (Stacks.AlgebraicGeometry.adicThickeningι A I n))).map
        ((α_ (Stacks.AlgebraicGeometry.properModule P) (Stacks.AlgebraicGeometry.properModule P) (Stacks.AlgebraicGeometry.properModule P)).hom ≫ (Stacks.AlgebraicGeometry.properModule P ◁ μ) ≫ μ) :=
  Stacks.AlgebraicGeometry.map_assoc_of_tensorDescentApp (pullback.fst f (Stacks.AlgebraicGeometry.adicThickeningι A I n)) (Stacks.AlgebraicGeometry.properModule P) μ
    (e.hom.app n) (e.inv.app n)
    (Stacks.AlgebraicGeometry.inv_app_comp_hom_app A I f hpullback B hqc hBtrans hMcoh hM0 P e n)
    (multiplication (B n))
    (Stacks.AlgebraicGeometry.multiplication_assoc (B n) (multiplication (B n)) rfl) (hμ n)

omit [IsNoetherianRing A] in
/-- The underlying module of `AlgebraicGeometry.tensorCubeProperOver` is the tensor cube
`(𝒩 ⊗ 𝒩) ⊗ 𝒩` of the algebraization. -/
public theorem _root_.Stacks.AlgebraicGeometry.tensorCubeProperOver_obj_obj :
    (Stacks.AlgebraicGeometry.tensorCubeProperOver f (Stacks.AlgebraicGeometry.properModule P) P.obj.property P.property).obj.obj =
      (Stacks.AlgebraicGeometry.properModule P ⊗ Stacks.AlgebraicGeometry.properModule P) ⊗ Stacks.AlgebraicGeometry.properModule P := rfl

/-- If the Stacks 088F functor is an equivalence, two morphisms between the underlying modules
of coherent modules proper over `f` that agree after pullback to every adic thickening are
equal. -/
private theorem _root_.Stacks.AlgebraicGeometry.eq_of_map_eq_of_isEquivalence
    (h088F : (Stacks.AlgebraicGeometry.adicThickeningCompletionFunctor A I f).IsEquivalence)
    {Q Q' : Stacks.Algebraization.CoherentModulesProperOver f} (L R : Q.obj.obj ⟶ Q'.obj.obj)
    (h : ∀ n : ℕ,
      (Scheme.Modules.pullback (pullback.fst f (Stacks.AlgebraicGeometry.adicThickeningι A I n))).map L =
        (Scheme.Modules.pullback (pullback.fst f (Stacks.AlgebraicGeometry.adicThickeningι A I n))).map R) :
    L = R := by
  have := h088F
  have hmap : (Stacks.AlgebraicGeometry.adicThickeningCompletionFunctor A I f).map (⟨⟨L⟩⟩ : Q ⟶ Q') =
      (Stacks.AlgebraicGeometry.adicThickeningCompletionFunctor A I f).map ⟨⟨R⟩⟩ :=
    Stacks.AlgebraicGeometry.AdicCoherentModuleSystem.Hom.ext (funext h)
  exact congrArg (fun t : Q ⟶ Q' => t.hom.hom)
    (Functor.map_injective (Stacks.AlgebraicGeometry.adicThickeningCompletionFunctor A I f) hmap)

/-- If the Stacks 088F functor is an equivalence, two morphisms out of the tensor cube of the
algebraization that agree after pullback to every adic thickening are equal. -/
public theorem _root_.Stacks.AlgebraicGeometry.eq_of_map_eq_tensorCube
    (h088F : (Stacks.AlgebraicGeometry.adicThickeningCompletionFunctor A I f).IsEquivalence)
    (L R : ((Stacks.AlgebraicGeometry.properModule P ⊗ Stacks.AlgebraicGeometry.properModule P) ⊗ Stacks.AlgebraicGeometry.properModule P) ⟶ Stacks.AlgebraicGeometry.properModule P)
    (h : ∀ n : ℕ,
      (Scheme.Modules.pullback (pullback.fst f (Stacks.AlgebraicGeometry.adicThickeningι A I n))).map L =
        (Scheme.Modules.pullback (pullback.fst f (Stacks.AlgebraicGeometry.adicThickeningι A I n))).map R) :
    L = R :=
  Stacks.AlgebraicGeometry.eq_of_map_eq_of_isEquivalence A I f h088F
    (Q := Stacks.AlgebraicGeometry.tensorCubeProperOver f (Stacks.AlgebraicGeometry.properModule P) P.obj.property P.property) (Q' := P) L R h

/-- If the Stacks 088F functor is an equivalence and `μ : 𝒩 ⊗ 𝒩 ⟶ 𝒩` restricts to
`AlgebraicGeometry.adicAlgebraMulApp` on every adic thickening, then `μ` is associative:
`(μ ▷ 𝒩) ≫ μ = α ≫ (𝒩 ◁ μ) ≫ μ`. -/
public theorem _root_.Stacks.AlgebraicGeometry.hom_assoc_of_adicAlgebraMulApp
    (h088F : (Stacks.AlgebraicGeometry.adicThickeningCompletionFunctor A I f).IsEquivalence)
    (μ : (Stacks.AlgebraicGeometry.properModule P ⊗ Stacks.AlgebraicGeometry.properModule P) ⟶ Stacks.AlgebraicGeometry.properModule P)
    (hμ : ∀ n : ℕ,
      (Scheme.Modules.pullback (pullback.fst f (Stacks.AlgebraicGeometry.adicThickeningι A I n))).map μ =
        Stacks.AlgebraicGeometry.adicAlgebraMulApp A I f hpullback B hqc hBtrans hMcoh hM0 P e n) :
    (μ ▷ Stacks.AlgebraicGeometry.properModule P) ≫ μ =
      (α_ (Stacks.AlgebraicGeometry.properModule P) (Stacks.AlgebraicGeometry.properModule P) (Stacks.AlgebraicGeometry.properModule P)).hom ≫
        (Stacks.AlgebraicGeometry.properModule P ◁ μ) ≫ μ :=
  Stacks.AlgebraicGeometry.eq_of_map_eq_tensorCube A I f P h088F _ _
    (Stacks.AlgebraicGeometry.map_assoc_adicAlgebraMulApp A I f hpullback B hqc hBtrans hMcoh hM0 P e μ hμ)

/-- If the Stacks 088F functor is an equivalence and `μ : 𝒩 ⊗ 𝒩 ⟶ 𝒩` restricts to
`AlgebraicGeometry.adicAlgebraMulApp` on every adic thickening, then the multiplication
`AlgebraicGeometry.mulPresheafOfHom 𝒩 μ` is associative on local sections. -/
public theorem _root_.Stacks.AlgebraicGeometry.mulPresheafOfHom_assoc_of_adicAlgebraMulApp
    (h088F : (Stacks.AlgebraicGeometry.adicThickeningCompletionFunctor A I f).IsEquivalence)
    (μ : (Stacks.AlgebraicGeometry.properModule P ⊗ Stacks.AlgebraicGeometry.properModule P) ⟶ Stacks.AlgebraicGeometry.properModule P)
    (hμ : ∀ n : ℕ,
      (Scheme.Modules.pullback (pullback.fst f (Stacks.AlgebraicGeometry.adicThickeningι A I n))).map μ =
        Stacks.AlgebraicGeometry.adicAlgebraMulApp A I f hpullback B hqc hBtrans hMcoh hM0 P e n)
    (U : (X.Opens)ᵒᵖ) (x y z : (Stacks.AlgebraicGeometry.properModule P).val.obj U) :
    PresheafOfModules.Hom.app (Stacks.AlgebraicGeometry.mulPresheafOfHom (Stacks.AlgebraicGeometry.properModule P) μ) U
        (PresheafOfModules.Hom.app (Stacks.AlgebraicGeometry.mulPresheafOfHom (Stacks.AlgebraicGeometry.properModule P) μ) U
          (x ⊗ₜ[Γ(X, U.unop)] y) ⊗ₜ z) =
      PresheafOfModules.Hom.app (Stacks.AlgebraicGeometry.mulPresheafOfHom (Stacks.AlgebraicGeometry.properModule P) μ) U
        (x ⊗ₜ PresheafOfModules.Hom.app (Stacks.AlgebraicGeometry.mulPresheafOfHom (Stacks.AlgebraicGeometry.properModule P) μ) U
          (y ⊗ₜ[Γ(X, U.unop)] z)) :=
  Stacks.AlgebraicGeometry.mulPresheafOfHom_assoc (Stacks.AlgebraicGeometry.properModule P) μ
    (Stacks.AlgebraicGeometry.hom_assoc_of_adicAlgebraMulApp A I f hpullback B hqc hBtrans hMcoh hM0 P e h088F μ hμ) U x y z

/-- If the Stacks 088F functor is an equivalence, two endomorphisms of the algebraization that
agree after pullback to every adic thickening are equal. -/
public theorem _root_.Stacks.AlgebraicGeometry.eq_of_map_eq_self
    (h088F : (Stacks.AlgebraicGeometry.adicThickeningCompletionFunctor A I f).IsEquivalence)
    (L R : Stacks.AlgebraicGeometry.properModule P ⟶ Stacks.AlgebraicGeometry.properModule P)
    (h : ∀ n : ℕ,
      (Scheme.Modules.pullback (pullback.fst f (Stacks.AlgebraicGeometry.adicThickeningι A I n))).map L =
        (Scheme.Modules.pullback (pullback.fst f (Stacks.AlgebraicGeometry.adicThickeningι A I n))).map R) :
    L = R :=
  Stacks.AlgebraicGeometry.eq_of_map_eq_of_isEquivalence A I f h088F (Q := P) (Q' := P) L R h

/-- The two directions of an isomorphism of adic systems cancel on each component:
`e.hom.app n ≫ e.inv.app n = 𝟙`. -/
public theorem _root_.Stacks.AlgebraicGeometry.hom_app_comp_inv_app (n : ℕ) :
    e.hom.app n ≫ e.inv.app n =
      𝟙 (Stacks.AlgebraicGeometry.adicThickeningCompletion A I f P.obj.obj n) :=
  congrArg (fun t : (Stacks.AlgebraicGeometry.adicThickeningCompletionFunctor A I f).obj P ⟶
      (Stacks.AlgebraicGeometry.adicThickeningCompletionFunctor A I f).obj P => t.app n) e.hom_inv_id

/-- If `μ` and `η` restrict to the multiplication and the unit of `B n` on every adic
thickening, then `λ⁻¹ ≫ (η ▷ 𝒩) ≫ μ` pulls back to the identity on the `n`-th thickening. -/
public theorem _root_.Stacks.AlgebraicGeometry.map_one_adicAlgebraMulApp
    (μ : (Stacks.AlgebraicGeometry.properModule P ⊗ Stacks.AlgebraicGeometry.properModule P) ⟶ Stacks.AlgebraicGeometry.properModule P)
    (η : (𝟙_ X.Modules) ⟶ Stacks.AlgebraicGeometry.properModule P)
    (hμ : ∀ n : ℕ,
      (Scheme.Modules.pullback (pullback.fst f (Stacks.AlgebraicGeometry.adicThickeningι A I n))).map μ =
        Stacks.AlgebraicGeometry.adicAlgebraMulApp A I f hpullback B hqc hBtrans hMcoh hM0 P e n)
    (hη : ∀ n : ℕ,
      (Stacks.AlgebraicGeometry.AffineBaseChange.pullbackUnitIso
            (pullback.fst f (Stacks.AlgebraicGeometry.adicThickeningι A I n))).inv ≫
          (Scheme.Modules.pullback (pullback.fst f (Stacks.AlgebraicGeometry.adicThickeningι A I n))).map η =
        unitModuleMap (B n) ≫ e.inv.app n)
    (n : ℕ) :
    (Scheme.Modules.pullback (pullback.fst f (Stacks.AlgebraicGeometry.adicThickeningι A I n))).map
        ((λ_ (Stacks.AlgebraicGeometry.properModule P)).inv ≫ (η ▷ Stacks.AlgebraicGeometry.properModule P) ≫ μ) =
      𝟙 ((Scheme.Modules.pullback (pullback.fst f (Stacks.AlgebraicGeometry.adicThickeningι A I n))).obj
        (Stacks.AlgebraicGeometry.properModule P)) :=
  Stacks.AlgebraicGeometry.map_one_of_tensorDescentApp (pullback.fst f (Stacks.AlgebraicGeometry.adicThickeningι A I n)) (Stacks.AlgebraicGeometry.properModule P) μ η
    (e.hom.app n) (e.inv.app n)
    (Stacks.AlgebraicGeometry.inv_app_comp_hom_app A I f hpullback B hqc hBtrans hMcoh hM0 P e n)
    (Stacks.AlgebraicGeometry.hom_app_comp_inv_app A I f hpullback B hqc hBtrans hMcoh hM0 P e n)
    (multiplication (B n)) (unitModuleMap (B n))
    (Stacks.AlgebraicGeometry.unitModuleMap_comp_multiplication (B n) (multiplication (B n)) rfl (unitModuleMap (B n)) rfl)
    (hμ n) (hη n)

/-- If the Stacks 088F functor is an equivalence and `μ`, `η` restrict to the multiplication
and the unit of `B n` on every adic thickening, then `λ⁻¹ ≫ (η ▷ 𝒩) ≫ μ = 𝟙 𝒩`. -/
public theorem _root_.Stacks.AlgebraicGeometry.hom_one_of_adicAlgebraMulApp
    (h088F : (Stacks.AlgebraicGeometry.adicThickeningCompletionFunctor A I f).IsEquivalence)
    (μ : (Stacks.AlgebraicGeometry.properModule P ⊗ Stacks.AlgebraicGeometry.properModule P) ⟶ Stacks.AlgebraicGeometry.properModule P)
    (η : (𝟙_ X.Modules) ⟶ Stacks.AlgebraicGeometry.properModule P)
    (hμ : ∀ n : ℕ,
      (Scheme.Modules.pullback (pullback.fst f (Stacks.AlgebraicGeometry.adicThickeningι A I n))).map μ =
        Stacks.AlgebraicGeometry.adicAlgebraMulApp A I f hpullback B hqc hBtrans hMcoh hM0 P e n)
    (hη : ∀ n : ℕ,
      (Stacks.AlgebraicGeometry.AffineBaseChange.pullbackUnitIso
            (pullback.fst f (Stacks.AlgebraicGeometry.adicThickeningι A I n))).inv ≫
          (Scheme.Modules.pullback (pullback.fst f (Stacks.AlgebraicGeometry.adicThickeningι A I n))).map η =
        unitModuleMap (B n) ≫ e.inv.app n) :
    (λ_ (Stacks.AlgebraicGeometry.properModule P)).inv ≫ (η ▷ Stacks.AlgebraicGeometry.properModule P) ≫ μ = 𝟙 (Stacks.AlgebraicGeometry.properModule P) :=
  Stacks.AlgebraicGeometry.eq_of_map_eq_self A I f P h088F _ _ fun n =>
    (Stacks.AlgebraicGeometry.map_one_adicAlgebraMulApp A I f hpullback B hqc hBtrans hMcoh hM0 P e μ η hμ hη n).trans
      ((Scheme.Modules.pullback (pullback.fst f (Stacks.AlgebraicGeometry.adicThickeningι A I n))).map_id
        (Stacks.AlgebraicGeometry.properModule P)).symm

/-- If the Stacks 088F functor is an equivalence and `μ`, `η` restrict to the multiplication
and the unit of `B n` on every adic thickening, then `η(1)` is a left unit for
`AlgebraicGeometry.mulPresheafOfHom 𝒩 μ` on local sections. -/
public theorem _root_.Stacks.AlgebraicGeometry.mulPresheafOfHom_one_mul_of_adicAlgebraMulApp
    (h088F : (Stacks.AlgebraicGeometry.adicThickeningCompletionFunctor A I f).IsEquivalence)
    (μ : (Stacks.AlgebraicGeometry.properModule P ⊗ Stacks.AlgebraicGeometry.properModule P) ⟶ Stacks.AlgebraicGeometry.properModule P)
    (η : (𝟙_ X.Modules) ⟶ Stacks.AlgebraicGeometry.properModule P)
    (hμ : ∀ n : ℕ,
      (Scheme.Modules.pullback (pullback.fst f (Stacks.AlgebraicGeometry.adicThickeningι A I n))).map μ =
        Stacks.AlgebraicGeometry.adicAlgebraMulApp A I f hpullback B hqc hBtrans hMcoh hM0 P e n)
    (hη : ∀ n : ℕ,
      (Stacks.AlgebraicGeometry.AffineBaseChange.pullbackUnitIso
            (pullback.fst f (Stacks.AlgebraicGeometry.adicThickeningι A I n))).inv ≫
          (Scheme.Modules.pullback (pullback.fst f (Stacks.AlgebraicGeometry.adicThickeningι A I n))).map η =
        unitModuleMap (B n) ≫ e.inv.app n)
    (U : (X.Opens)ᵒᵖ) (x : (Stacks.AlgebraicGeometry.properModule P).val.obj U) :
    PresheafOfModules.Hom.app (Stacks.AlgebraicGeometry.mulPresheafOfHom (Stacks.AlgebraicGeometry.properModule P) μ) U
        (η.val.app U (1 : Γ(X, U.unop)) ⊗ₜ x) = x :=
  Stacks.AlgebraicGeometry.mulPresheafOfHom_one_mul (Stacks.AlgebraicGeometry.properModule P) μ η
    (Stacks.AlgebraicGeometry.hom_one_of_adicAlgebraMulApp A I f hpullback B hqc hBtrans hMcoh hM0 P e h088F μ η hμ hη) U x

/-! ### The four fields and the three laws, assembled -/

/-- The `Stacks.FundamentalGroup.ModuleAlgebraData` on the algebraization with unit `η` and
multiplication `AlgebraicGeometry.mulPresheafOfHom 𝒩 μ`, for `μ` and `η` restricting to the
multiplication and the unit of `B n` on every adic thickening. -/
public def _root_.Stacks.AlgebraicGeometry.moduleAlgebraDataOfAdicAlgebraModuleSystem
    (h088F : (Stacks.AlgebraicGeometry.adicThickeningCompletionFunctor A I f).IsEquivalence)
    (μ : (Stacks.AlgebraicGeometry.properModule P ⊗ Stacks.AlgebraicGeometry.properModule P) ⟶ Stacks.AlgebraicGeometry.properModule P)
    (η : (𝟙_ X.Modules) ⟶ Stacks.AlgebraicGeometry.properModule P)
    (hμ : ∀ n : ℕ,
      (Scheme.Modules.pullback (pullback.fst f (Stacks.AlgebraicGeometry.adicThickeningι A I n))).map μ =
        Stacks.AlgebraicGeometry.adicAlgebraMulApp A I f hpullback B hqc hBtrans hMcoh hM0 P e n)
    (hη : ∀ n : ℕ,
      (Stacks.AlgebraicGeometry.AffineBaseChange.pullbackUnitIso
            (pullback.fst f (Stacks.AlgebraicGeometry.adicThickeningι A I n))).inv ≫
          (Scheme.Modules.pullback (pullback.fst f (Stacks.AlgebraicGeometry.adicThickeningι A I n))).map η =
        unitModuleMap (B n) ≫ e.inv.app n) :
    Stacks.FundamentalGroup.ModuleAlgebraData (Stacks.AlgebraicGeometry.properModule P) where
  unit := η
  mul := Stacks.AlgebraicGeometry.mulPresheafOfHom (Stacks.AlgebraicGeometry.properModule P) μ
  mul_comm := Stacks.AlgebraicGeometry.mulPresheafOfHom_comm_of_adicAlgebraMulApp A I f hpullback B hqc hBtrans hMcoh hM0
    P e h088F μ hμ
  mul_assoc := Stacks.AlgebraicGeometry.mulPresheafOfHom_assoc_of_adicAlgebraMulApp A I f hpullback B hqc hBtrans hMcoh
    hM0 P e h088F μ hμ
  one_mul := Stacks.AlgebraicGeometry.mulPresheafOfHom_one_mul_of_adicAlgebraMulApp A I f hpullback B hqc hBtrans hMcoh
    hM0 P e h088F μ η hμ hη

include hpullback hqc hBtrans hMcoh hM0 e in
/-- If `A` is `I`-adically complete and the Stacks 088F functor is an equivalence, then the
algebraization carries a `Stacks.FundamentalGroup.ModuleAlgebraData`. -/
public theorem _root_.Stacks.AlgebraicGeometry.exists_moduleAlgebraData_of_adicAlgebraModuleSystem [IsAdicComplete I A]
    (h088F : (Stacks.AlgebraicGeometry.adicThickeningCompletionFunctor A I f).IsEquivalence) :
    Nonempty (Stacks.FundamentalGroup.ModuleAlgebraData (Stacks.AlgebraicGeometry.properModule P)) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨μ, hμ, -⟩ := Stacks.AlgebraicGeometry.existsUnique_multiplication_of_adicAlgebraModuleSystem A I f hpullback B
    hqc hBtrans hMcoh hM0 P e h088F
  obtain ⟨η, hη⟩ := Stacks.AlgebraicGeometry.exists_unit_of_adicAlgebraModuleSystem A I f hpullback B hqc hBtrans hMcoh
    hM0 P e
  exact ⟨Stacks.AlgebraicGeometry.moduleAlgebraDataOfAdicAlgebraModuleSystem A I f hpullback B hqc hBtrans hMcoh hM0 P e
    h088F μ η hμ hη⟩

end Descent

end AlgebraicGeometry

end
