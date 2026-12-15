module

public import StacksFrontier.AlgebraicGeometry.AffineDifferentialsIso.DeRhamComplexSections
public import StacksFrontier.AlgebraicGeometry.DeRham.CechCupProduct
public import
  StacksFrontier.Topology.Sheaves.Cohomology.CechTotalComplex.HypercohomologyCechTransferCup
public import StacksFrontier.Topology.Sheaves.Cohomology.CechTotalComplex.HypercohomologyGlobalScalars
public import
  StacksFrontier.Topology.Sheaves.Cohomology.CechTotalComplex.HypercohomologyVanishingAboveDimension
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GradedAlgebraCounitEssentiallySmall
public import StacksFrontier.Algebra.Homology.DerivedCategory.StandardModelScoped

/-!
# The graded pieces of the de Rham complex and Hodge cohomology, on Čech cocycles

Let `f : X ⟶ S` be a morphism of schemes with `X` of affine diagonal, and write
`Ω^•_{X/S}` for its relative de Rham complex, a complex of sheaves of `f⁻¹𝒪_S`-modules whose
term in degree `n ≥ 0` is the `𝒪_X`-module `Ωⁿ_{X/S}` read over `f⁻¹𝒪_S`. Since restriction of
scalars does not change the underlying abelian sheaves, the Čech cocycles of the two readings are
the same, and the hypercohomology `H^{p+n}(X, Ωⁿ[-n])`, computed in sheaves of `f⁻¹𝒪_S`-modules,
is identified with the cohomology `H^p(X, Ωⁿ)` of the `𝒪_X`-module `Ωⁿ`
(`Stacks.Cech.Hypercohomology.cechTransferEquiv`). This file records this identification for the
de Rham complex and its compatibility with the global sections of `f⁻¹𝒪_S`, acting through
`𝒪_X`, and with the wedge product.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.deRhamPlus`: the relative de Rham complex as a bounded below
  complex of sheaves of `f⁻¹𝒪_S`-modules.
* `AlgebraicGeometry.Scheme.Hom.deRhamTermTransfer`: `H^{p+n}(X, Ωⁿ[-n]) ≃ H^p(X, Ωⁿ)`.

## References

* [Stacks Project, Section 01FP](https://stacks.math.columbia.edu/tag/01FP)
* [Stacks Project, Tag 0FKQ](https://stacks.math.columbia.edu/tag/0FKQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.SheafOfModules.Tensor (ringSheaf)
open Stacks.Cohomology.CechSheaf (abSections SectionRing)
open Stacks.Cech.Hypercohomology
open Stacks.Sheaves.GradedAlgebraEssentiallySmall (bilinearPostcomp bilinearPostcomp_app)

universe u

namespace AlgebraicGeometry.Scheme.Hom

open scoped Stacks.StandardDerivedModel
attribute [local implicit_reducible] Stacks.SheafOfModules.Tensor.ringSheaf

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- **The relative de Rham complex `Ω^•_{X/S}` as a bounded below complex** of sheaves of
`f⁻¹𝒪_S`-modules. -/
abbrev _root_.Stacks.AlgebraicGeometry.Scheme.Hom.deRhamPlus :
    CochainComplex.Plus (_root_.SheafOfModules.{u} (ringSheaf (Stacks.AlgebraicGeometry.Scheme.Hom.inverseImageRingSheaf f))) :=
  Stacks.AlgebraicGeometry.SheafOfModules.deRhamComplexPlus (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamAlgebras f)
    (Stacks.AlgebraicGeometry.SheafOfModules.deRhamDifferential (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamAlgebras f))

/-- The structural morphism `f⁻¹𝒪_S ⟶ 𝒪_X`, on sheaves of rings. -/
abbrev _root_.Stacks.AlgebraicGeometry.Scheme.Hom.formsRingHom : ringSheaf (Stacks.AlgebraicGeometry.Scheme.Hom.inverseImageRingSheaf f) ⟶ ringSheaf X.sheaf :=
  Stacks.AlgebraicGeometry.SheafOfModules.underlyingRingHom (φ := Stacks.AlgebraicGeometry.inverseImageStructureMap f)

/-- **The term of degree `n ≥ 0` of the relative de Rham complex is `Ωⁿ_{X/S}`**, read over
`f⁻¹𝒪_S`. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.deRhamPlus_X (n : ℕ) :
    (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamPlus f).obj.X (n : ℤ) =
      (_root_.SheafOfModules.restrictScalars (Stacks.AlgebraicGeometry.Scheme.Hom.formsRingHom f)).obj
        (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f (n : ℤ)) :=
  Stacks.AlgebraicGeometry.SheafOfModules.deRhamComplexInt_X_of_nonneg _ _ n (Int.natCast_nonneg n)

/-- The underlying abelian presheaves of the term of degree `n` of the de Rham complex and of
`Ωⁿ_{X/S}` agree. -/
def _root_.Stacks.AlgebraicGeometry.Scheme.Hom.deRhamTermAbIso (n : ℕ) :
    abSections ((Stacks.AlgebraicGeometry.Scheme.Hom.deRhamPlus f).obj.X (n : ℤ)) ≅ abSections (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f (n : ℤ)) :=
  eqToIso (congrArg abSections (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamPlus_X f n)) ≪≫ (sheafToPresheaf _ _).mapIso
    ((Stacks.SheafOfModules.CoextendScalars.restrictScalarsCompToSheafIso (Stacks.AlgebraicGeometry.Scheme.Hom.formsRingHom f)).app
      (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f (n : ℤ)))

/-- The identification of underlying abelian presheaves is the identity on local sections. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.deRhamTermAbIso_hom_app_heq (n : ℕ) (V : (TopologicalSpace.Opens X.carrier)ᵒᵖ)
    (x : ((Stacks.AlgebraicGeometry.Scheme.Hom.deRhamPlus f).obj.X (n : ℤ)).val.obj V) :
    HEq ((Stacks.AlgebraicGeometry.Scheme.Hom.deRhamTermAbIso f n).hom.app V x) x := by
  have key : ∀ {M : _root_.SheafOfModules.{u} (ringSheaf (Stacks.AlgebraicGeometry.Scheme.Hom.inverseImageRingSheaf f))}
      (h : M = (_root_.SheafOfModules.restrictScalars (Stacks.AlgebraicGeometry.Scheme.Hom.formsRingHom f)).obj
        (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f (n : ℤ))) (x : M.val.obj V),
      HEq ((eqToIso (congrArg abSections h) ≪≫ (sheafToPresheaf _ _).mapIso
        ((Stacks.SheafOfModules.CoextendScalars.restrictScalarsCompToSheafIso (Stacks.AlgebraicGeometry.Scheme.Hom.formsRingHom f)).app
          (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f (n : ℤ)))).hom.app V x) x := by
    rintro M rfl x
    rfl
  exact key (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamPlus_X f n) x

/-! ### The wedge product -/

/-- **The wedge product `Ωᵃ × Ωᵇ ⟶ Ωⁿ`**, `a + b = n`, of the relative de Rham differential
graded algebra (Tag 0FU6), as a bilinear map of the terms of the de Rham complex. -/
def _root_.Stacks.AlgebraicGeometry.Scheme.Hom.deRhamWedge (a b n : ℤ) (h : a + b = n) :
    Stacks.BilinearMap ((Stacks.AlgebraicGeometry.Scheme.Hom.deRhamPlus f).obj.X a).val ((Stacks.AlgebraicGeometry.Scheme.Hom.deRhamPlus f).obj.X b).val
      ((Stacks.AlgebraicGeometry.Scheme.Hom.deRhamPlus f).obj.X n).val :=
  bilinearPostcomp ((Stacks.AlgebraicGeometry.SheafOfModules.deRhamDifferentialGradedAlgebra (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamAlgebras f)
      (Stacks.AlgebraicGeometry.SheafOfModules.deRhamDifferential (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamAlgebras f))).mul a b)
    ((Stacks.AlgebraicGeometry.Scheme.Hom.deRhamPlus f).obj.XIsoOfEq h).hom.val

/-- **The wedge product `Ωᵃ × Ωᵇ ⟶ Ωⁿ`**, `a + b = n`, of the algebra of differential forms, as
a bilinear map of sheaves of `𝒪_X`-modules. -/
def _root_.Stacks.AlgebraicGeometry.Scheme.Hom.formsWedge (a b n : ℤ) (h : a + b = n) :
    Stacks.BilinearMap (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f a).val (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f b).val
      (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f n).val :=
  bilinearPostcomp ((Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialFormsAlgebra f).mul a b)
    (eqToHom (congrArg (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f) h)).val

/-- The pairing on sections attached to a bilinear map followed by a morphism is the pairing
attached to the bilinear map, followed by the morphism on sections. -/
theorem _root_.Stacks.Cech.Hypercohomology.bilinearPairing_bilinearPostcomp {Y : TopCat.{u}}
    {O : Sheaf (Opens.grothendieckTopology Y) CommRingCat.{u}}
    {F G H H' : _root_.SheafOfModules.{u} (ringSheaf O)} (β : Stacks.BilinearMap F.val G.val H.val)
    (φ : H ⟶ H') :
    bilinearPairing (bilinearPostcomp β φ.val) =
      bilinearPairing β ≫ (Stacks.Cohomology.CechSheaf.sectionsPresheafFunctor (R := ringSheaf O)
        (⊤ : TopologicalSpace.Opens Y)).map φ := by
  refine NatTrans.ext (funext fun Z => ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_))
  rfl

/-- **The wedge product of the de Rham complex is the pairing of the de Rham complex with itself
in each bidegree.** -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.deRhamCechPairing_μ (a b n : ℤ) (h : a + b = n) :
    (Stacks.AlgebraicGeometry.SheafOfModules.deRhamCechPairing (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamAlgebras f)
      (Stacks.AlgebraicGeometry.SheafOfModules.deRhamDifferential (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamAlgebras f))).μ a b n h =
      bilinearPairing (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamWedge f a b n h) :=
  (Stacks.Cech.Hypercohomology.bilinearPairing_bilinearPostcomp _ _).symm

/-- A morphism `eqToHom` of sheaves of modules is the identity on local sections. -/
theorem _root_.Stacks.SheafOfModules.eqToHom_val_app_heq {C : Type*} [Category* C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}} {M N : _root_.SheafOfModules.{u} R}
    (h : M = N) (V : Cᵒᵖ) (z : M.val.obj V) : HEq ((eqToHom h).val.app V z) z := by
  subst h
  rfl

/-- **The identifications of the terms of the de Rham complex with the sheaves of differential
forms carry the wedge product of the de Rham complex to the wedge product of forms.** -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.deRhamTermAbIso_deRhamWedge (a b n : ℕ) (h : (a : ℤ) + b = n)
    (V : (TopologicalSpace.Opens X.carrier)ᵒᵖ) (x : ((Stacks.AlgebraicGeometry.Scheme.Hom.deRhamPlus f).obj.X (a : ℤ)).val.obj V)
    (y : ((Stacks.AlgebraicGeometry.Scheme.Hom.deRhamPlus f).obj.X (b : ℤ)).val.obj V) :
    (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamTermAbIso f n).hom.app V ((Stacks.AlgebraicGeometry.Scheme.Hom.deRhamWedge f a b n h).app V x y) =
      (Stacks.AlgebraicGeometry.Scheme.Hom.formsWedge f a b n h).app V ((Stacks.AlgebraicGeometry.Scheme.Hom.deRhamTermAbIso f a).hom.app V x)
        ((Stacks.AlgebraicGeometry.Scheme.Hom.deRhamTermAbIso f b).hom.app V y) := by
  have hm := Stacks.AlgebraicGeometry.SheafOfModules.deRhamDifferentialGradedAlgebra_mul (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamAlgebras f)
    (Stacks.AlgebraicGeometry.SheafOfModules.deRhamDifferential (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamAlgebras f)) a b V x y _ _
    (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamTermAbIso_hom_app_heq f a V x).symm (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamTermAbIso_hom_app_heq f b V y).symm
  have e₁ : HEq ((Stacks.AlgebraicGeometry.Scheme.Hom.deRhamWedge f a b n h).app V x y)
      (((Stacks.AlgebraicGeometry.SheafOfModules.deRhamDifferentialGradedAlgebra (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamAlgebras f)
        (Stacks.AlgebraicGeometry.SheafOfModules.deRhamDifferential (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamAlgebras f))).mul a b).app V x y) :=
    Stacks.SheafOfModules.eqToHom_val_app_heq (congrArg (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamPlus f).obj.X h) V _
  have e₂ : HEq ((Stacks.AlgebraicGeometry.Scheme.Hom.formsWedge f a b n h).app V ((Stacks.AlgebraicGeometry.Scheme.Hom.deRhamTermAbIso f a).hom.app V x)
        ((Stacks.AlgebraicGeometry.Scheme.Hom.deRhamTermAbIso f b).hom.app V y))
      (((Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialFormsAlgebra f).mul a b).app V ((Stacks.AlgebraicGeometry.Scheme.Hom.deRhamTermAbIso f a).hom.app V x)
        ((Stacks.AlgebraicGeometry.Scheme.Hom.deRhamTermAbIso f b).hom.app V y)) :=
    Stacks.SheafOfModules.eqToHom_val_app_heq (congrArg (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f) h) V _
  exact eq_of_heq ((Stacks.AlgebraicGeometry.Scheme.Hom.deRhamTermAbIso_hom_app_heq f n V _).trans (e₁.trans (hm.trans e₂.symm)))

section Transfer

variable [IsAffineHom (pullback.diagonal (terminal.from X))]

/-- Čech cohomology computes the hypercohomology of a term of the de Rham complex placed in its
degree. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.cechComputes_deRhamPlus_X (n : ℤ) :
    CechComputes (Stacks.AlgebraicGeometry.Scheme.Hom.inverseImageRingSheaf f)
      (singlePlus (Stacks.AlgebraicGeometry.Scheme.Hom.inverseImageRingSheaf f) ((Stacks.AlgebraicGeometry.Scheme.Hom.deRhamPlus f).obj.X n) n) :=
  (Stacks.AlgebraicGeometry.Scheme.Hom.cechComputesSheaf_deRhamComplexInt_X f n).singlePlus _ n

/-- Čech cohomology computes the cohomology of the sheaf of differential forms of degree `n`. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.cechComputes_relativeDifferentialForms (n : ℕ) :
    CechComputes X.sheaf (singlePlus X.sheaf (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f (n : ℤ)) 0) :=
  have := Stacks.AlgebraicGeometry.Scheme.Hom.isQuasicoherent_relativeDifferentialForms f n
  (cechComputesSheaf_of_isQuasicoherent X (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f (n : ℤ))).singlePlus _ 0

/-- **The hypercohomology of a term of the de Rham complex is the cohomology of the sheaf of
differential forms**: `H^{p+n}(X, Ωⁿ[-n])`, computed in sheaves of `f⁻¹𝒪_S`-modules, is
`H^p(X, Ωⁿ)`, computed in sheaves of `𝒪_X`-modules; the class of a Čech cocycle goes to the class
of the same cocycle. -/
def _root_.Stacks.AlgebraicGeometry.Scheme.Hom.deRhamTermTransfer (n p : ℕ) :
    hypercohomology (Stacks.AlgebraicGeometry.Scheme.Hom.inverseImageRingSheaf f)
        (singlePlus (Stacks.AlgebraicGeometry.Scheme.Hom.inverseImageRingSheaf f) ((Stacks.AlgebraicGeometry.Scheme.Hom.deRhamPlus f).obj.X (n : ℤ)) n) ((p : ℤ) + n) ≃+
      hypercohomology X.sheaf (singlePlus X.sheaf (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f (n : ℤ)) 0) p :=
  cechTransferEquiv (n : ℤ) 0 (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamTermAbIso f n) (Stacks.AlgebraicGeometry.Scheme.Hom.cechComputes_deRhamPlus_X f n)
    (Stacks.AlgebraicGeometry.Scheme.Hom.cechComputes_relativeDifferentialForms f n) p

/-- The structural morphism `Γ(X, f⁻¹𝒪_S) ⟶ Γ(X, 𝒪_X)` on global sections. -/
abbrev _root_.Stacks.AlgebraicGeometry.Scheme.Hom.inverseImageRingTop : (Stacks.AlgebraicGeometry.Scheme.Hom.inverseImageRingSheaf f).obj.obj (op ⊤) ⟶ X.presheaf.obj (op ⊤) :=
  (Stacks.AlgebraicGeometry.inverseImageStructureMap f).hom.app (op ⊤)

omit [IsAffineHom (pullback.diagonal (terminal.from X))] in
/-- **Multiplication by a global section of `f⁻¹𝒪_S` on a term of the de Rham complex is
multiplication by its image in `Γ(X, 𝒪_X)` on the sheaf of differential forms**, on the
underlying abelian presheaves. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.smulHom_comp_deRhamTermAbIso (n : ℕ) (r : (Stacks.AlgebraicGeometry.Scheme.Hom.inverseImageRingSheaf f).obj.obj (op ⊤)) :
    ((_root_.SheafOfModules.toSheaf _).map (Stacks.Cohomology.InvertibleDerived.smulHom
        (X := ringedSpaceOf (Stacks.AlgebraicGeometry.Scheme.Hom.inverseImageRingSheaf f)) r ((Stacks.AlgebraicGeometry.Scheme.Hom.deRhamPlus f).obj.X (n : ℤ)))).hom ≫
      (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamTermAbIso f n).hom =
    (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamTermAbIso f n).hom ≫ ((_root_.SheafOfModules.toSheaf _).map
      (Stacks.Cohomology.InvertibleDerived.smulHom (X := X.toRingedSpace)
        (Stacks.AlgebraicGeometry.Scheme.Hom.inverseImageRingTop f r) (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f (n : ℤ)))).hom := by
  have key : ∀ {M : _root_.SheafOfModules.{u} (ringSheaf (Stacks.AlgebraicGeometry.Scheme.Hom.inverseImageRingSheaf f))}
      (h : M = (_root_.SheafOfModules.restrictScalars (Stacks.AlgebraicGeometry.Scheme.Hom.formsRingHom f)).obj
        (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f (n : ℤ))),
      ((_root_.SheafOfModules.toSheaf _).map (Stacks.Cohomology.InvertibleDerived.smulHom
          (X := ringedSpaceOf (Stacks.AlgebraicGeometry.Scheme.Hom.inverseImageRingSheaf f)) r M)).hom ≫
        (eqToIso (congrArg abSections h) ≪≫ (sheafToPresheaf _ _).mapIso
          ((Stacks.SheafOfModules.CoextendScalars.restrictScalarsCompToSheafIso
            (Stacks.AlgebraicGeometry.Scheme.Hom.formsRingHom f)).app
            (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f (n : ℤ)))).hom =
      (eqToIso (congrArg abSections h) ≪≫ (sheafToPresheaf _ _).mapIso
          ((Stacks.SheafOfModules.CoextendScalars.restrictScalarsCompToSheafIso
            (Stacks.AlgebraicGeometry.Scheme.Hom.formsRingHom f)).app
            (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f (n : ℤ)))).hom ≫
        ((_root_.SheafOfModules.toSheaf _).map (Stacks.Cohomology.InvertibleDerived.smulHom
          (X := X.toRingedSpace) (Stacks.AlgebraicGeometry.Scheme.Hom.inverseImageRingTop f r)
            (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f (n : ℤ)))).hom := by
    rintro M rfl
    refine NatTrans.ext (funext fun V => ?_)
    ext x
    change (show (ringSheaf X.sheaf).obj.obj V from (Stacks.AlgebraicGeometry.inverseImageStructureMap f).hom.app V
        ((Stacks.AlgebraicGeometry.Scheme.Hom.inverseImageRingSheaf f).obj.map (homOfLE le_top).op r)) •
        (show (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f (n : ℤ)).val.obj V from x) =
      (show (ringSheaf X.sheaf).obj.obj V from
        X.presheaf.map (homOfLE le_top).op (Stacks.AlgebraicGeometry.Scheme.Hom.inverseImageRingTop f r)) •
        (show (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f (n : ℤ)).val.obj V from x)
    exact congrArg (fun a : (ringSheaf X.sheaf).obj.obj V =>
        a • (show (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f (n : ℤ)).val.obj V from x))
      (ConcreteCategory.congr_hom ((Stacks.AlgebraicGeometry.inverseImageStructureMap f).hom.naturality
        (homOfLE (le_top : V.unop ≤ ⊤)).op) r)
  exact key (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamPlus_X f n)

/-- **The identification `H^{p+n}(X, Ωⁿ[-n]) ≃ H^p(X, Ωⁿ)` is semilinear along
`Γ(X, f⁻¹𝒪_S) ⟶ Γ(X, 𝒪_X)`.** -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.deRhamTermTransfer_smul (n p : ℕ) (r : SectionRing (ringSheaf (Stacks.AlgebraicGeometry.Scheme.Hom.inverseImageRingSheaf f)) ⊤)
    (x : hypercohomology (Stacks.AlgebraicGeometry.Scheme.Hom.inverseImageRingSheaf f)
      (singlePlus (Stacks.AlgebraicGeometry.Scheme.Hom.inverseImageRingSheaf f) ((Stacks.AlgebraicGeometry.Scheme.Hom.deRhamPlus f).obj.X (n : ℤ)) n) ((p : ℤ) + n)) :
    Stacks.AlgebraicGeometry.Scheme.Hom.deRhamTermTransfer f n p (r • x) =
      (show SectionRing (ringSheaf X.sheaf) ⊤ from Stacks.AlgebraicGeometry.Scheme.Hom.inverseImageRingTop f r) •
        Stacks.AlgebraicGeometry.Scheme.Hom.deRhamTermTransfer f n p x := by
  have h₁ := hypercohomologyMap_smulHom (X := ringedSpaceOf (Stacks.AlgebraicGeometry.Scheme.Hom.inverseImageRingSheaf f)) r
    ((Stacks.AlgebraicGeometry.Scheme.Hom.deRhamPlus f).obj.X (n : ℤ)) n (Stacks.AlgebraicGeometry.Scheme.Hom.cechComputes_deRhamPlus_X f n) _ x
  have h₃ := hypercohomologyMap_smulHom (X := X.toRingedSpace) (Stacks.AlgebraicGeometry.Scheme.Hom.inverseImageRingTop f r)
    (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f (n : ℤ)) 0 (Stacks.AlgebraicGeometry.Scheme.Hom.cechComputes_relativeDifferentialForms f n) _
    (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamTermTransfer f n p x)
  have h₂ := cechTransfer_hypercohomologyMap (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamTermAbIso f n).hom (n : ℤ) 0
    (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamTermAbIso f n).hom _ _ (Stacks.AlgebraicGeometry.Scheme.Hom.smulHom_comp_deRhamTermAbIso f n r)
    (Stacks.AlgebraicGeometry.Scheme.Hom.cechComputes_deRhamPlus_X f n) (Stacks.AlgebraicGeometry.Scheme.Hom.cechComputes_deRhamPlus_X f n) p x
  exact (congrArg (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamTermTransfer f n p) h₁.symm).trans (h₂.trans h₃)

/-- **The identifications `H^{p+n}(X, Ωⁿ[-n]) ≃ H^p(X, Ωⁿ)` carry the cup product along the wedge
product of the de Rham complex to the cup product along the wedge product of forms**, up to the
sign `(-1)^{aq}`. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.deRhamTermTransfer_cup (a b n : ℕ) (h : (a : ℤ) + b = n) (p q : ℕ)
    (x : hypercohomology (Stacks.AlgebraicGeometry.Scheme.Hom.inverseImageRingSheaf f)
      (singlePlus (Stacks.AlgebraicGeometry.Scheme.Hom.inverseImageRingSheaf f) ((Stacks.AlgebraicGeometry.Scheme.Hom.deRhamPlus f).obj.X (a : ℤ)) a) ((p : ℤ) + a))
    (y : hypercohomology (Stacks.AlgebraicGeometry.Scheme.Hom.inverseImageRingSheaf f)
      (singlePlus (Stacks.AlgebraicGeometry.Scheme.Hom.inverseImageRingSheaf f) ((Stacks.AlgebraicGeometry.Scheme.Hom.deRhamPlus f).obj.X (b : ℤ)) b) ((q : ℤ) + b)) :
    Stacks.AlgebraicGeometry.Scheme.Hom.deRhamTermTransfer f n (p + q)
        (cup (Stacks.AlgebraicGeometry.Scheme.Hom.inverseImageRingSheaf f) (Stacks.AlgebraicGeometry.Scheme.Hom.cechComputes_deRhamPlus_X f a)
          (Stacks.AlgebraicGeometry.Scheme.Hom.cechComputes_deRhamPlus_X f b)
          (singlePairingAtTo (Stacks.AlgebraicGeometry.Scheme.Hom.inverseImageRingSheaf f) a b n h
            (bilinearPairing (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamWedge f a b n h)))
          ((p : ℤ) + a) ((q : ℤ) + b) (((p + q : ℕ) : ℤ) + n) (by push_cast; omega) x y) =
      ((a * q : ℤ).negOnePow : ℤ) • cup X.sheaf (Stacks.AlgebraicGeometry.Scheme.Hom.cechComputes_relativeDifferentialForms f a)
        (Stacks.AlgebraicGeometry.Scheme.Hom.cechComputes_relativeDifferentialForms f b)
          (singlePairing (bilinearPairing (Stacks.AlgebraicGeometry.Scheme.Hom.formsWedge f a b n h))) p q ((p + q : ℕ) : ℤ)
          (by push_cast; rfl) (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamTermTransfer f a p x) (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamTermTransfer f b q y) := by
  have key := cechTransfer_cupTo (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamTermAbIso f a).hom (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamTermAbIso f b).hom
    (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamTermAbIso f n).hom (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamWedge f a b n h) (Stacks.AlgebraicGeometry.Scheme.Hom.formsWedge f a b n h)
    (fun V x y => Stacks.AlgebraicGeometry.Scheme.Hom.deRhamTermAbIso_deRhamWedge f a b n h (op V) x y) (a : ℤ) b n 0 0 0 h rfl
    (Stacks.AlgebraicGeometry.Scheme.Hom.cechComputes_deRhamPlus_X f a) (Stacks.AlgebraicGeometry.Scheme.Hom.cechComputes_deRhamPlus_X f b) (Stacks.AlgebraicGeometry.Scheme.Hom.cechComputes_deRhamPlus_X f n)
    (Stacks.AlgebraicGeometry.Scheme.Hom.cechComputes_relativeDifferentialForms f a) (Stacks.AlgebraicGeometry.Scheme.Hom.cechComputes_relativeDifferentialForms f b) p q
    x y
  rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul] at key
  exact key

/-- `deRhamTermTransfer_cup` with the total Čech degree given by an equation. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.deRhamTermTransfer_cup' (a b n : ℕ) (h : (a : ℤ) + b = n) (p q P : ℕ) (hP : p + q = P)
    (x : hypercohomology (Stacks.AlgebraicGeometry.Scheme.Hom.inverseImageRingSheaf f)
      (singlePlus (Stacks.AlgebraicGeometry.Scheme.Hom.inverseImageRingSheaf f) ((Stacks.AlgebraicGeometry.Scheme.Hom.deRhamPlus f).obj.X (a : ℤ)) a) ((p : ℤ) + a))
    (y : hypercohomology (Stacks.AlgebraicGeometry.Scheme.Hom.inverseImageRingSheaf f)
      (singlePlus (Stacks.AlgebraicGeometry.Scheme.Hom.inverseImageRingSheaf f) ((Stacks.AlgebraicGeometry.Scheme.Hom.deRhamPlus f).obj.X (b : ℤ)) b) ((q : ℤ) + b)) :
    Stacks.AlgebraicGeometry.Scheme.Hom.deRhamTermTransfer f n P
        (cup (Stacks.AlgebraicGeometry.Scheme.Hom.inverseImageRingSheaf f) (Stacks.AlgebraicGeometry.Scheme.Hom.cechComputes_deRhamPlus_X f a)
          (Stacks.AlgebraicGeometry.Scheme.Hom.cechComputes_deRhamPlus_X f b)
          (singlePairingAtTo (Stacks.AlgebraicGeometry.Scheme.Hom.inverseImageRingSheaf f) a b n h
            (bilinearPairing (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamWedge f a b n h)))
          ((p : ℤ) + a) ((q : ℤ) + b) ((P : ℤ) + n) (by subst hP; push_cast; omega) x y) =
      ((a * q : ℤ).negOnePow : ℤ) • cup X.sheaf (Stacks.AlgebraicGeometry.Scheme.Hom.cechComputes_relativeDifferentialForms f a)
        (Stacks.AlgebraicGeometry.Scheme.Hom.cechComputes_relativeDifferentialForms f b)
          (singlePairing (bilinearPairing (Stacks.AlgebraicGeometry.Scheme.Hom.formsWedge f a b n h))) p q (P : ℤ)
          (by subst hP; push_cast; rfl) (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamTermTransfer f a p x)
          (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamTermTransfer f b q y) := by
  subst hP
  exact Stacks.AlgebraicGeometry.Scheme.Hom.deRhamTermTransfer_cup f a b n h p q x y

end Transfer

end AlgebraicGeometry.Scheme.Hom

end
