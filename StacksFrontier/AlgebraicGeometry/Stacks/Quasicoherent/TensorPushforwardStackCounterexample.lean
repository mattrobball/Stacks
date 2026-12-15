module

public import StacksFrontier.AlgebraicGeometry.Stacks.TensorPushforwardPlanes
public import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.QuasicoherentHigherDirectImageDeltaFunctor
public import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.CoheratorMonoidal
public import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.CoheratorCanonical
public import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.FppfTensorAffineSections
public import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.AffineFlatBaseChangeSections
public import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.FppfModulesBaseChange
public import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.SheafFlatBaseChangeTensor
public import StacksFrontier.AlgebraicGeometry.Stacks.SchemeStackTerminalSubsite
public import StacksFrontier.AlgebraicGeometry.Stacks.ReducedUniquePointStack
public import StacksFrontier.AlgebraicGeometry.Stacks.QuasiCompactQuasiSeparatedStack
public import StacksFrontier.AlgebraicGeometry.Stacks.QuasiSeparatedSchemeStack
public import StacksFrontier.AlgebraicGeometry.Stacks.QuasiCompactStructureMorphism
public import StacksFrontier.AlgebraicGeometry.Stacks.Sheaves.Representable
public import StacksFrontier.AlgebraicGeometry.Stacks.TwoFibreProductSquareAlgebraicStack
public import StacksFrontier.AlgebraicGeometry.Stacks.QuasiCompactPointRepresentative
public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet

/-!
# Stacks 0GRN fails as printed: the counterexample on algebraic stacks

**Stacks 0GRN** asserts that for 1-morphisms `a : 𝒴 ⟶ 𝒳`, `b : 𝒵 ⟶ 𝒳` of algebraic stacks which
are representable by schemes, quasi-compact, quasi-separated and flat,

`a_{QCoh,*}𝒪_𝒴 ⊗_{𝒪_𝒳} b_{QCoh,*}𝒪_𝒵 = f_{QCoh,*}𝒪_{𝒴 ×_𝒳 𝒵}`

for the projection `f` of the 2-fibre product. This file proves that this is false, with
`QCoh(𝒪_𝒳)` the quasi-coherent modules
`AlgebraicGeometry.Stack.AlgebraicStacks.quasicoherentModules` with the monoidal structure of
**Stacks 0GQM** (`AlgebraicGeometry.Stack.AlgebraicStacks.fppfModulesMonoidal` restricted to the
full subcategory) and `f_{QCoh,*}` the quasi-coherent direct image
`AlgebraicGeometry.Stack.AlgebraicStacks.quasicoherentDirectImage` of **Stacks 077A**.

The counterexample is the scheme-level one of `AlgebraicGeometry.TensorPushforwardPlanes`, read
on the algebraic stacks of schemes: `X = Spec A`, `A = k[x, y, z, w] / (xz, xw, yz, yw)` (two
planes meeting at the origin), over itself, and `a`, `b` the open immersions of the punctured
planes `V = D(z) ∪ D(w)` and `W = D(x) ∪ D(y)`.

* **The right hand side is zero.** For any 2-commutative square over `(a, b)`, an object of the
  apex lies over a scheme `T` with maps to `V` and to `W` agreeing in `X` up to an automorphism of
  `T`; as `V ∩ W = ∅`, `T` is empty, so every module on the apex is zero and so is its direct image
  (`AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.isEmpty_of_twoCommSq`,
  `AlgebraicGeometry.Stack.AlgebraicStacks.isZero_pushforwardUnit_of_isEmpty`).
* **The left hand side is not.** The sections over `id_X` of `a_{QCoh,*}𝒪_V = Q(a_*𝒪_V)` are those
  of `a_*𝒪_V` (`id_X` is a flat object; **Stacks 0GQQ**), which are `Γ(V, 𝒪)` semilinearly over the
  restriction `Γ(X, 𝒪) → Γ(V, 𝒪)` (the sections formula of a direct image at a terminal arrow,
  which is semilinear: `fppfModulesPushforwardSectionsIsoOfIsTerminal_hom_smul`). The sections over
  `id_X` of the tensor product are the tensor product of the sections (the factors being in
  `LQCoh^fbc`; `AlgebraicGeometry.FibredSite.bijective_sheafTensor_unit_app_of_isAffine`), and the
  two evaluations at the origin `Γ(V, 𝒪) → k`, `Γ(W, 𝒪) → k`, which agree on `Γ(X, 𝒪)`, give a
  nonzero balanced map on it.

The failing step of the source's proof is its last: the Künneth formula (**Lemma 0FLQ**) gives
`Rf_*𝒪 = Ra_*𝒪 ⊗^𝐋 Rb_*𝒪`, and `H⁰` of the right hand side is `a_*𝒪 ⊗ b_*𝒪` only when the higher
cohomology or the flatness permits; here `H¹(V, 𝒪) ≠ 0` and `Γ(V, 𝒪) = k[z, w] = A / (x, y)` is not
flat over `A`.

## Main results

* `AlgebraicGeometry.Stack.AlgebraicStacks.not_forall_nonempty_tensorPushforwardUnits_iso`:
  **Stacks 0GRN as printed is false**.
* `AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.counterexample`: the
  counterexample with its four hypotheses on each leg.
* `AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.isEmpty_tensorIso`: for every
  2-commutative square over the two punctured planes there is no isomorphism.

General results used on the way:

* `AlgebraicGeometry.BigFppfOver.isRepresentableMorphism_of_forall_isRepresentable` and
  `AlgebraicGeometry.Stack.AlgebraicStacks.isRepresentableMorphism_schemeStackMap`: a morphism of
  the site gives a 1-morphism representable by schemes.
* `AlgebraicGeometry.Stack.AlgebraicStacks.fppfModulesPushforwardSectionsIsoOfIsTerminal_hom_smul`.
* `AlgebraicGeometry.Stack.AlgebraicStacks.exists_eval_pushforwardUnit` and
  `AlgebraicGeometry.Stack.AlgebraicStacks.not_isZero_tensorObj_of_eval`.

## Implementation notes

The generic lemmas are stated for arbitrary algebraic stacks and only then specialised: on the
concrete stacks of schemes, the kernel's check that the additive structure of a module of sections
agrees with that of the underlying ring unfolds the structure sheaf of the spectrum, while for a
variable stack it is immediate.

## References

* [Stacks Project, Tag 0GRN](https://stacks.math.columbia.edu/tag/0GRN)
* [Stacks Project, Tag 0GQQ](https://stacks.math.columbia.edu/tag/0GQQ)
* [Stacks Project, Tag 0GQM](https://stacks.math.columbia.edu/tag/0GQM)
* [Stacks Project, Tag 077A](https://stacks.math.columbia.edu/tag/077A)
* [Stacks Project, Tag 0FLQ](https://stacks.math.columbia.edu/tag/0FLQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory

universe u w

namespace AlgebraicGeometry.Stack.AlgebraicStacks

attribute [local instance] Stacks.AlgebraicGeometry.hasSheafCompose_forget_ringCat
  Stacks.AlgebraicGeometry.hasSheafCompose_forget_commRingCat Stacks.hasSheafCompose_forget₂_commRingCat
  Stacks.AlgebraicGeometry.Stack.FlatFppf.hasSheafify_addCommGrpCat Stacks.AlgebraicGeometry.Stack.FlatFppf.wEqualsLocallyBijective_addCommGrpCat
  Stacks.AlgebraicGeometry.Stack.FlatFppf.hasSheafify_fppf_addCommGrpCat Stacks.AlgebraicGeometry.Stack.FlatFppf.wEqualsLocallyBijective_fppf_addCommGrpCat
  Stacks.AlgebraicGeometry.Stack.FlatFppf.hasSheafify_associatedTopology_ab
  Stacks.AlgebraicGeometry.Stack.FlatFppf.wEqualsLocallyBijective_fppfTopology_addCommGrpCat
  Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.fppfModulesMonoidal Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.fppfModulesBraided Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.fppfModulesSymmetric

/-! ### Generic facts -/

/-- The addition of the unit module is the addition of the ring. -/
lemma _root_.Stacks.SheafOfModules.unit_add {C : Type*} [Category C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} {X : Cᵒᵖ} (a b : (SheafOfModules.unit R).val.obj X) :
    @id (R.obj.obj X) (a + b) = @id (R.obj.obj X) a + @id (R.obj.obj X) b :=
  rfl

/-- The scalar multiplication of the unit module is the multiplication of the ring. -/
lemma _root_.Stacks.SheafOfModules.unit_smul {C : Type*} [Category C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}} {X : Cᵒᵖ} (s : R.obj.obj X)
    (a : (SheafOfModules.unit R).val.obj X) :
    @id (R.obj.obj X) (s • a) = s * @id (R.obj.obj X) a :=
  rfl

/-- A morphism between the abelian groups of sections of two sheaves of modules is additive for
the additions of the modules. -/
lemma _root_.Stacks.SheafOfModules.toAbelianPresheaf_map_add {C C' : Type*} [Category C]
    [Category C'] {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}
    {R : Sheaf J RingCat.{u}} {R' : Sheaf J' RingCat.{u}} {P : SheafOfModules.{u} R}
    {Q : SheafOfModules.{u} R'} {X : Cᵒᵖ} {X' : C'ᵒᵖ}
    (g : (Stacks.SheafOfModules.toAbelianPresheaf R ⋙ (evaluation Cᵒᵖ AddCommGrpCat).obj X).obj P ⟶
      (Stacks.SheafOfModules.toAbelianPresheaf R' ⋙
        (evaluation C'ᵒᵖ AddCommGrpCat).obj X').obj Q)
    (a b : P.val.obj X) :
    @id (Q.val.obj X') (g (a + b)) =
      @id (Q.val.obj X') (g a) + @id (Q.val.obj X') (g b) :=
  g.hom.map_add a b

section Generic

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The structure sheaf `𝒪_𝒴`, the unit of `QCoh(𝒪_𝒴)`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.qcUnit (𝒴 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS) : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.quasicoherentModules B S hS 𝒴 := 𝟙_ _

/-- `f_{QCoh,*}𝒪`, for a 1-morphism `f : 𝒴 ⟶ 𝒳` of algebraic stacks. -/
abbrev _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pushforwardUnit {𝒳 𝒴 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS} (f : 𝒴 ⟶ 𝒳) :
    Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.quasicoherentModules B S hS 𝒳 :=
  (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.quasicoherentDirectImage B S hS f).obj (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.qcUnit 𝒴)

/-- The left hand side `a_{QCoh,*}𝒪_𝒴 ⊗_{𝒪_𝒳} b_{QCoh,*}𝒪_𝒵` of Stacks 0GRN. -/
abbrev _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.tensorPushforwardUnits {𝒳 𝒴 𝒵 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS} (a : 𝒴 ⟶ 𝒳)
    (b : 𝒵 ⟶ 𝒳) : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.quasicoherentModules B S hS 𝒳 :=
  Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pushforwardUnit a ⊗ Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pushforwardUnit b

/-- The 1-morphism of algebraic stacks of a morphism of the site is representable (by
schemes). -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isRepresentableMorphism_schemeStackMap {U V : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (g : U ⟶ V) :
    Stacks.RepresentableMorphism.IsRepresentableMorphism
      (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS U).val.val.p (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS V).val.val.p
      (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS g).hom) := by
  have := Stacks.AlgebraicGeometry.hasPullbacks_bigFppfOver B S hS
  refine Stacks.AlgebraicGeometry.BigFppfOver.isRepresentableMorphism_of_forall_isRepresentable (Over.map g) rfl
    (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids.over_forget U) (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids.over_forget V)
    (fun y => ⟨(Over.pullback g).obj y, ⟨?_⟩⟩)
  exact
    { homEquiv := ((Over.mapPullbackAdj g).homEquiv _ y).symm
      homEquiv_comp := fun f h => (Over.mapPullbackAdj g).homEquiv_naturality_left_symm f h }

/-- The ring map `𝒪_𝒴(y) ⟶ 𝒪_𝒳(x₀)` that the structure map of the direct image along `f` cuts out
at an arrow `t : f(x₀) ⟶ y`: the leg of the right Kan extension of the structure sheaf. -/
def _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pushforwardSectionsRingHom {𝒳 𝒴 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS} (f : 𝒳 ⟶ 𝒴)
    {y : 𝒴.val.val.obj} (t : CostructuredArrow (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor f.hom) y) :
    (Stacks.AlgebraicGeometry.FibredSite.ringStructureSheafCore B S hS 𝒴.val.val.p 𝒴.val.isFiberedInGroupoids
      .fppf).obj.obj (op y) →+*
    (Stacks.AlgebraicGeometry.FibredSite.ringStructureSheafCore B S hS 𝒳.val.val.p 𝒳.val.isFiberedInGroupoids
      .fppf).obj.obj (op t.left) :=
  (Stacks.SheafOfModules.scalarπ (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor f.hom)
    (Stacks.AlgebraicGeometry.Stack.moduleDirectImageStructureMap B S hS 𝒳.val.val.p 𝒴.val.val.p 𝒳.val.isFiberedInGroupoids
      𝒴.val.isFiberedInGroupoids (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor f.hom)
      (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor_comp_p f.hom) B.topology le_rfl).hom (op y)
      (StructuredArrow.mk (Y := op t.left) t.hom.op)).hom

/-- **The sections formula for the fppf direct image is semilinear.** For a terminal arrow
`t : f(x₀) ⟶ y` the identification `Γ(y, f_* M) ≅ Γ(x₀, M)` of
`AlgebraicGeometry.Stack.fppfModulesPushforwardSectionsIsoOfIsTerminal` carries multiplication by
`r ∈ 𝒪_𝒴(y)` to multiplication by its image under `pushforwardSectionsRingHom`. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.fppfModulesPushforwardSectionsIsoOfIsTerminal_hom_smul
    {𝒳 𝒴 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS} (f : 𝒳 ⟶ 𝒴) {y : 𝒴.val.val.obj}
    {t : CostructuredArrow (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor f.hom) y} (ht : IsTerminal t)
    (M : Stacks.AlgebraicGeometry.Stack.fppfModules B S hS 𝒳)
    (r : (Stacks.AlgebraicGeometry.FibredSite.ringStructureSheafCore B S hS 𝒴.val.val.p 𝒴.val.isFiberedInGroupoids
      .fppf).obj.obj (op y))
    (m : ((Stacks.AlgebraicGeometry.Stack.fppfModulesPushforward B S hS f).obj M).val.obj (op y)) :
    @id (M.val.obj (op t.left))
        (((Stacks.AlgebraicGeometry.Stack.fppfModulesPushforwardSectionsIsoOfIsTerminal B S hS f ht).hom.app M).hom (r • m)) =
      Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pushforwardSectionsRingHom f t r • @id (M.val.obj (op t.left))
        (((Stacks.AlgebraicGeometry.Stack.fppfModulesPushforwardSectionsIsoOfIsTerminal B S hS f ht).hom.app M).hom m) := by
  let ι := ((Stacks.AlgebraicGeometry.Stack.fppfModulesPushforwardIsoModuleDirectImage B S hS f).hom.app M).val.app (op y)
  have h1 : ι (r • m) = r • ι m := ι.hom.map_smul r m
  have key := Stacks.SheafOfModules.ranSMul_π (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor f.hom)
    (Stacks.AlgebraicGeometry.Stack.moduleDirectImageStructureMap B S hS 𝒳.val.val.p 𝒴.val.val.p 𝒳.val.isFiberedInGroupoids
      𝒴.val.isFiberedInGroupoids (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor f.hom)
      (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor_comp_p f.hom) B.topology le_rfl).hom M.val (op y) r
    (StructuredArrow.mk (Y := op t.left) t.hom.op)
  change (Stacks.SheafOfModules.ranπ (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor f.hom).op M.val.presheaf
      (op y) (StructuredArrow.mk (Y := op t.left) t.hom.op)) (ι (r • m)) = _
  rw [h1]
  exact ConcreteCategory.congr_hom key (ι m)

/-- On an algebraic stack all of whose objects lie over the empty scheme, every module is
zero. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isZero_fppfModules_of_isEmpty (𝒲 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS)
    (h : ∀ x : 𝒲.val.val.obj, IsEmpty ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj (𝒲.val.val.p.obj x)))
    (M : Stacks.AlgebraicGeometry.Stack.fppfModules B S hS 𝒲) : IsZero M := by
  rw [Stacks.AlgebraicGeometry.Stack.isZero_sheafOfModules_iff_forall_subsingleton]
  intro X
  have := h X.unop
  have : Subsingleton ((Stacks.AlgebraicGeometry.FibredSite.ringStructureSheafCore B S hS 𝒲.val.val.p
      𝒲.val.isFiberedInGroupoids .fppf).obj.obj X) :=
    inferInstanceAs (Subsingleton Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj (𝒲.val.val.p.obj X.unop),
      ⊤))
  exact Module.subsingleton ((Stacks.AlgebraicGeometry.FibredSite.ringStructureSheafCore B S hS 𝒲.val.val.p
      𝒲.val.isFiberedInGroupoids .fppf).obj.obj X) _

/-- If every object of `𝒲` lies over the empty scheme, then `f_{QCoh,*}𝒪_𝒲 = 0`. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isZero_pushforwardUnit_of_isEmpty {𝒳 𝒲 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS} (f : 𝒲 ⟶ 𝒳)
    (h : ∀ x : 𝒲.val.val.obj, IsEmpty ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj (𝒲.val.val.p.obj x))) :
    IsZero (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pushforwardUnit f) := by
  have h1 := (Stacks.AlgebraicGeometry.Stack.fppfModulesPushforward B S hS f).map_isZero
    (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isZero_fppfModules_of_isEmpty 𝒲 h ((Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.quasicoherentInclusion B S hS 𝒲).obj (𝟙_ _)))
  have : (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.coherator B S hS 𝒳).IsRightAdjoint := (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.coheratorAdjunction B S hS 𝒳).isRightAdjoint
  exact (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.coherator B S hS 𝒳).map_isZero h1

/-- `f_{QCoh,*}𝒪 = Q(f_*𝒪)`, on the nose. -/
lemma _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pushforwardUnit_eq {𝒳 𝒴 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS} (f : 𝒴 ⟶ 𝒳) :
    Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pushforwardUnit f = (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.coherator B S hS 𝒳).obj
      ((Stacks.AlgebraicGeometry.Stack.fppfModulesPushforward B S hS f).obj ((Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.quasicoherentInclusion B S hS 𝒴).obj (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.qcUnit 𝒴))) :=
  rfl

/-- **A character of the functions at the terminal arrow gives a semilinear functional on the
sections of `f_{QCoh,*}𝒪` over a flat object.** Let `f : 𝒴 ⟶ 𝒳` be quasi-compact and
quasi-separated, `x₀` a flat object of `𝒳`, `t : f(y₀) ⟶ x₀` terminal and `ε` a ring map out of
`𝒪_𝒴(y₀)`. Then the sections over `x₀` of `f_{QCoh,*}𝒪_𝒴` carry an additive functional,
semilinear over `ε ∘ pushforwardSectionsRingHom f t`, taking the value `1`. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.exists_eval_pushforwardUnit {𝒳 𝒴 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS} (f : 𝒴 ⟶ 𝒳)
    (hqc : Stacks.AlgebraicGeometry.Stack.IsQuasiCompactMorphism B S hS f) (hqs : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsQuasiSeparated B S hS f)
    {x₀ : 𝒳.val.val.obj} (hx₀ : Stacks.AlgebraicGeometry.Stack.flatObject B S hS 𝒳.val x₀)
    {t : CostructuredArrow (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor f.hom) x₀} (ht : IsTerminal t)
    {K : Type*} [CommRing K]
    (ε : (Stacks.AlgebraicGeometry.FibredSite.ringStructureSheafCore B S hS 𝒴.val.val.p 𝒴.val.isFiberedInGroupoids
      .fppf).obj.obj (op t.left) →+* K) :
    ∃ (l : (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pushforwardUnit f).obj.val.obj (op x₀) → K)
      (m₀ : (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pushforwardUnit f).obj.val.obj (op x₀)),
      l m₀ = 1 ∧ (∀ m m', l (m + m') = l m + l m') ∧
        ∀ (r : (Stacks.AlgebraicGeometry.FibredSite.ringStructureSheafCore B S hS 𝒳.val.val.p 𝒳.val.isFiberedInGroupoids
            .fppf).obj.obj (op x₀)) m,
          l (r • m) = ε (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pushforwardSectionsRingHom f t r) * l m := by
  have hc := (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.bijective_coheratorAdjunction_counit_directImage B S hS f hqc hqs (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.qcUnit _) x₀
    hx₀).1
  let N := (Stacks.AlgebraicGeometry.Stack.fppfModulesPushforward B S hS f).obj ((Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.quasicoherentInclusion B S hS 𝒴).obj (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.qcUnit 𝒴))
  let c : (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pushforwardUnit f).obj.val.obj (op x₀) ⟶ N.val.obj (op x₀) :=
    ((Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.coheratorAdjunction B S hS 𝒳).counit.app N).val.app (op x₀)
  let R := Stacks.AlgebraicGeometry.FibredSite.ringStructureSheafCore B S hS 𝒴.val.val.p 𝒴.val.isFiberedInGroupoids .fppf
  let e : (Stacks.SheafOfModules.toAbelianPresheaf _ ⋙ (evaluation _ AddCommGrpCat).obj
        (op x₀)).obj N ≅
      (Stacks.SheafOfModules.toAbelianPresheaf R ⋙ (evaluation _ AddCommGrpCat).obj
        (op t.left)).obj (SheafOfModules.unit R) :=
    ((Stacks.AlgebraicGeometry.Stack.fppfModulesPushforwardSectionsIsoOfIsTerminal B S hS f ht).app
      ((Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.quasicoherentInclusion B S hS 𝒴).obj (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.qcUnit 𝒴)))
  have he : Function.Bijective e.hom := ConcreteCategory.bijective_of_isIso e.hom
  let l := fun m => ε (@id (R.obj.obj (op t.left)) (e.hom (c m)))
  obtain ⟨n₀, hn₀⟩ := he.2 (1 : R.obj.obj (op t.left))
  obtain ⟨m₀, hm₀⟩ := hc.2 n₀
  refine ⟨l, m₀, ?_, fun m m' => ?_, fun r m => ?_⟩
  · change ε (@id (R.obj.obj (op t.left)) (e.hom (c m₀))) = 1
    rw [show c m₀ = n₀ from hm₀, hn₀]
    exact map_one ε
  · change ε (@id (R.obj.obj (op t.left)) (e.hom (c (m + m')))) =
      ε (@id (R.obj.obj (op t.left)) (e.hom (c m))) + ε (@id (R.obj.obj (op t.left)) (e.hom (c m')))
    have h3 : @id (R.obj.obj (op t.left)) (e.hom (c m + c m')) =
        @id (R.obj.obj (op t.left)) (e.hom (c m)) + @id (R.obj.obj (op t.left)) (e.hom (c m')) :=
      (Stacks.SheafOfModules.toAbelianPresheaf_map_add e.hom (c m) (c m')).trans
        (Stacks.SheafOfModules.unit_add _ _)
    rw [map_add, h3, map_add]
  · change ε (@id (R.obj.obj (op t.left)) (e.hom (c (r • m)))) =
      ε (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pushforwardSectionsRingHom f t r) * ε (@id (R.obj.obj (op t.left)) (e.hom (c m)))
    have h1 : c (r • m) = r • c m := c.hom.map_smul r m
    have h4 : @id (R.obj.obj (op t.left)) (e.hom (r • c m)) =
        Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pushforwardSectionsRingHom f t r * @id (R.obj.obj (op t.left)) (e.hom (c m)) :=
      (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.fppfModulesPushforwardSectionsIsoOfIsTerminal_hom_smul f ht
        ((Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.quasicoherentInclusion B S hS 𝒴).obj (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.qcUnit 𝒴)) r (c m)).trans
        (Stacks.SheafOfModules.unit_smul _ _)
    rw [h1, h4, map_mul]

/-- A tensor product of modules is nontrivial as soon as its factors carry additive functionals,
semilinear over a common character into a nontrivial ring and taking the value `1`. -/
lemma _root_.Stacks.PresheafOfModules.nontrivial_tensorObj_obj_of_eval {C : Type*} [Category C]
    {O : Cᵒᵖ ⥤ CommRingCat.{u}} (M₁ M₂ : PresheafOfModules.{u} (O ⋙ forget₂ _ _)) (X : Cᵒᵖ)
    {K : Type*} [CommRing K] [Nontrivial K] (χ : O.obj X →+* K) (l₁ : M₁.obj X → K)
    (l₂ : M₂.obj X → K) (hadd₁ : ∀ m m', l₁ (m + m') = l₁ m + l₁ m')
    (hadd₂ : ∀ m m', l₂ (m + m') = l₂ m + l₂ m')
    (hsmul₁ : ∀ (r : O.obj X) m, l₁ (r • m) = χ r * l₁ m)
    (hsmul₂ : ∀ (r : O.obj X) m, l₂ (r • m) = χ r * l₂ m)
    (m₁ : M₁.obj X) (m₂ : M₂.obj X) (h₁ : l₁ m₁ = 1) (h₂ : l₂ m₂ = 1) :
    Nontrivial ((PresheafOfModulesOfCommRing.Monoidal.tensorObj M₁ M₂).obj X) := by
  let : Algebra (O.obj X) K := χ.toAlgebra
  let L₁ : M₁.obj X →ₗ[O.obj X] K :=
    { toFun := l₁
      map_add' := hadd₁
      map_smul' := fun r m => by rw [hsmul₁, RingHom.id_apply, Algebra.smul_def]; rfl }
  let L₂ : M₂.obj X →ₗ[O.obj X] K :=
    { toFun := l₂
      map_add' := hadd₂
      map_smul' := fun r m => by rw [hsmul₂, RingHom.id_apply, Algebra.smul_def]; rfl }
  let Φ : TensorProduct (O.obj X) (M₁.obj X) (M₂.obj X) →ₗ[O.obj X] K :=
    TensorProduct.lift ((LinearMap.mul (O.obj X) K).compl₁₂ L₁ L₂)
  have hΦ : Φ (m₁ ⊗ₜ m₂) = 1 := by
    simp only [Φ, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply']
    change l₁ m₁ * l₂ m₂ = 1
    rw [h₁, h₂, one_mul]
  exact ⟨⟨m₁ ⊗ₜ m₂, 0, fun h => one_ne_zero (hΦ.symm.trans ((congrArg Φ h).trans
    (map_zero Φ)))⟩⟩

/-- **A tensor product of quasi-coherent modules is nonzero as soon as its factors carry
functionals over an affine object, semilinear over a common character and taking the value
`1`.** -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.not_isZero_tensorObj_of_eval {𝒳 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS}
    (F G : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.quasicoherentModules B S hS 𝒳) {x₀ : 𝒳.val.val.obj}
    (hx₀ : IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj (𝒳.val.val.p.obj x₀)))
    {K : Type*} [CommRing K] [Nontrivial K]
    (χ : (Stacks.AlgebraicGeometry.FibredSite.ringStructureSheafCore B S hS 𝒳.val.val.p 𝒳.val.isFiberedInGroupoids
      .fppf).obj.obj (op x₀) →+* K)
    (lF : F.obj.val.obj (op x₀) → K) (lG : G.obj.val.obj (op x₀) → K)
    (haddF : ∀ m m', lF (m + m') = lF m + lF m') (haddG : ∀ m m', lG (m + m') = lG m + lG m')
    (hsmulF : ∀ r m, lF (r • m) = χ r * lF m) (hsmulG : ∀ r m, lG (r • m) = χ r * lG m)
    (mF : F.obj.val.obj (op x₀)) (mG : G.obj.val.obj (op x₀)) (hF : lF mF = 1)
    (hG : lG mG = 1) : ¬ IsZero (F ⊗ G) := by
  intro hT
  have hT' := ((Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.quasicoherentInclusion B S hS 𝒳).map_isZero hT).of_iso
    (Stacks.SheafOfModules.Tensor.sheafTensorObjIso (Stacks.AlgebraicGeometry.FibredSite.structureSheaf B S hS
      𝒳.val.val.p 𝒳.val.isFiberedInGroupoids .fppf) F.obj G.obj).symm
  have hsub := (Stacks.AlgebraicGeometry.Stack.isZero_sheafOfModules_iff_forall_subsingleton _).1 hT' (op x₀)
  let E := Stacks.AlgebraicGeometry.associatedBigEtaleSite B
  have h : E.cutoff = B.cutoff := rfl
  have key := fun (H : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.quasicoherentModules B S hS 𝒳) {z x : 𝒳.val.val.obj} (ψ : z ⟶ x) hz hx hψ =>
    Stacks.AlgebraicGeometry.Stack.isIso_restrictionBaseChange_of_flat B E h S hS _ _ H.obj.val
      (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.lqcohSheafFbcFppfModules_quasicoherentInclusion B E h S hS 𝒳 H) ψ hψ hz hx
  have hbij := Stacks.AlgebraicGeometry.FibredSite.bijective_sheafTensor_unit_app_of_isAffine B S hS 𝒳.val.val.p
    𝒳.val.isFiberedInGroupoids F.obj G.obj (key F) (key G) hx₀
  have hnt := Stacks.PresheafOfModules.nontrivial_tensorObj_obj_of_eval
    (O := (Stacks.AlgebraicGeometry.FibredSite.structureSheaf B S hS 𝒳.val.val.p 𝒳.val.isFiberedInGroupoids .fppf).obj)
    F.obj.val G.obj.val (op x₀) χ lF lG haddF haddG hsmulF hsmulG mF mG hF hG
  obtain ⟨a, b, hab⟩ := hnt
  exact hab (hbij.1 (@Subsingleton.elim _ hsub _ _))

end Generic

namespace TensorPushforwardPlanes

open _root_.Stacks.AlgebraicGeometry.TensorPushforwardPlanes

variable (k : Type u) [Field k]

/-- `X = Spec A`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.planesScheme : Scheme.{u} := Spec (CommRingCat.of (planesRing k))

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.planesScheme k))

/-- `X` as an object of the big fppf site over itself. -/
abbrev _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.baseObj : Stacks.AlgebraicGeometry.BigFppfOver B (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.planesScheme k) hS := Over.mk (𝟙 _)

include hS in
/-- Every open subscheme of `X` lies in the big fppf site `B`. -/
lemma _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.contains_opens (U : (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.planesScheme k).Opens) : B.Contains U.toScheme :=
  lt_of_le_of_lt (Stacks.AlgebraicGeometry.Scheme.size_le_of_isOpenImmersion U.ι) hS

/-- An open of `X` as an object of the big fppf site over `X`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensObj (U : (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.planesScheme k).Opens) : Stacks.AlgebraicGeometry.BigFppfOver B (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.planesScheme k) hS :=
  Stacks.AlgebraicGeometry.siteObject B (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.planesScheme k) hS (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.contains_opens k B hS U) U.ι

/-- The open immersion of an open of `X`, as a morphism of the big fppf site over `X`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensHom (U : (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.planesScheme k).Opens) : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensObj k B hS U ⟶ Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.baseObj k B hS :=
  Over.homMk (ObjectProperty.homMk U.ι) (by cat_disch)

/-- The open immersion `V → X` as a 1-morphism of algebraic stacks. -/
abbrev _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensMap (U : (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.planesScheme k).Opens) :
    Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B _ hS (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensObj k B hS U) ⟶ Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B _ hS (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.baseObj k B hS) :=
  Stacks.AlgebraicGeometry.Stack.schemeStackMap B _ hS (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensHom k B hS U)

/-! ### The right hand side vanishes -/

/-- Over the open immersions of two disjoint opens `U`, `U'` of `X`, every 2-commutative square
has empty apex: every object of the apex lies over the empty scheme. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.isEmpty_of_twoCommSq {U U' : (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.planesScheme k).Opens} (hUU' : U ⊓ U' = ⊥)
    (sq : Stacks.CategoryTheory.Bicategory.TwoCommSq (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensMap.{u, w} k B hS U) (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensMap.{u, w} k B hS U'))
    (x : sq.pt.val.val.obj) :
    IsEmpty ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj (sq.pt.val.val.p.obj x)) := by
  let φ := sq.iso.hom.hom.hom.toNatTrans.app x
  have hy := Functor.congr_obj (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor_comp_p sq.fst.hom) x
  rw [← hy]
  refine ⟨fun t => ?_⟩
  let y := (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor sq.fst.hom).obj x
  let z := (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor sq.snd.hom).obj x
  have hw : φ.left ≫ z.hom ≫ Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensHom k B hS U' = y.hom ≫ Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensHom k B hS U := Over.w φ
  have h1 := congrArg (fun m => ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map m) t) hw
  simp only at h1
  let a : U.toScheme := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map y.hom t
  let b : U'.toScheme := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map z.hom
    ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map φ.left t)
  have hab : U.ι a = U'.ι b := h1.symm
  have hmem : U.ι a ∈ U ⊓ U' := ⟨a.property, hab ▸ b.property⟩
  rw [hUU'] at hmem
  exact hmem

/-! ### Sections of the left hand side over `X` -/

/-- The object `id_X` of the stack of `X`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.baseTop : (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B _ hS (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.baseObj k B hS)).val.val.obj := Over.mk (𝟙 _)

/-- The terminal arrow of `CostructuredArrow (U → X) (id_X)`: `id_U` with the open immersion. -/
def _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensArrow (U : (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.planesScheme k).Opens) :
    CostructuredArrow (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensMap.{u, w} k B hS U).hom)
      (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.baseTop.{u, w} k B hS) :=
  CostructuredArrow.mk (Y := (Over.mk (𝟙 (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensObj k B hS U)) :
      (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B _ hS (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensObj k B hS U)).val.val.obj))
    (Over.homMk (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensHom k B hS U) (by cat_disch))

/-- `opensArrow` is terminal. -/
def _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.isTerminalOpensArrow (U : (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.planesScheme k).Opens) : IsTerminal (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensArrow.{u, w} k B hS U) :=
  IsTerminal.ofUniqueHom
    (fun Z => CostructuredArrow.homMk (Over.homMk Z.left.hom (by cat_disch))
      ((Over.mkIdTerminal (X := Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.baseObj k B hS)).hom_ext _ _))
    (fun Z m => CostructuredArrow.hom_ext _ _
      ((Over.mkIdTerminal (X := Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensObj k B hS U)).hom_ext _ _))

/-- The ring map at the terminal arrow is restriction of functions along `U → X`. -/
lemma _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.pushforwardSectionsRingHom_opensArrow (U : (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.planesScheme k).Opens)
    (r : Γ(Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.planesScheme k, ⊤)) :
    Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pushforwardSectionsRingHom (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensMap.{u, w} k B hS U) (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensArrow.{u, w} k B hS U) r =
      U.ι.appTop r := by
  rw [Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pushforwardSectionsRingHom, Stacks.AlgebraicGeometry.Stack.scalarπ_moduleDirectImageStructureMap]
  rfl

/-! ### The four hypotheses of Stacks 0GRN on an open immersion into `X` -/

/-- An open immersion into `X = Spec A` with quasi-compact source is quasi-compact and
quasi-separated as a 1-morphism of algebraic stacks. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.isQuasiCompactMorphism_and_isQuasiSeparated_opensMap (U : (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.planesScheme k).Opens)
    (hU : IsCompact (U : Set (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.planesScheme k))) :
    Stacks.AlgebraicGeometry.Stack.IsQuasiCompactMorphism.{u, w} B _ hS (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensMap.{u, w} k B hS U) ∧
      Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsQuasiSeparated.{u, w} B _ hS (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensMap.{u, w} k B hS U) := by
  have hc : CompactSpace ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensObj k B hS U)) :=
    isCompact_iff_compactSpace.1 hU
  exact Stacks.AlgebraicGeometry.Stack.isQuasiCompactMorphism_and_isQuasiSeparated B _ hS inferInstance _
    (Stacks.AlgebraicGeometry.Stack.isQuasiCompactStack_schemeStack_of_compactSpace.{u, w} B _ hS _ hc)
    (Stacks.AlgebraicGeometry.Stack.isQuasiSeparatedOver_schemeStack.{u, w} B _ hS _ (quasiSeparatedSpace_of_quasiSeparated U.ι))
    (Stacks.AlgebraicGeometry.Stack.isQuasiSeparatedOver_schemeStack_of_isAffine.{u, w} B _ hS _
      (inferInstanceAs (IsAffine (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.planesScheme k))))

/-- An open immersion into `X` is flat as a 1-morphism of algebraic stacks. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.isFlat_opensMap (U : (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.planesScheme k).Opens) :
    Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsFlat B _ hS (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensMap.{u, w} k B hS U) :=
  Stacks.AlgebraicGeometry.Stack.isFlat_schemeFibredCategoryMap.{u, w} B _ hS _ (inferInstanceAs (Flat U.ι))

/-- The punctured plane `V = D(z) ∪ D(w)` is quasi-compact. -/
lemma _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.isCompact_openV :
    IsCompact ((openV k : TopologicalSpace.Opens (PrimeSpectrum (planesRing k))) :
      Set (PrimeSpectrum (planesRing k))) :=
  (PrimeSpectrum.isCompact_basicOpen _).union (PrimeSpectrum.isCompact_basicOpen _)

/-- The punctured plane `W = D(x) ∪ D(y)` is quasi-compact. -/
lemma _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.isCompact_openW :
    IsCompact ((openW k : TopologicalSpace.Opens (PrimeSpectrum (planesRing k))) :
      Set (PrimeSpectrum (planesRing k))) :=
  (PrimeSpectrum.isCompact_basicOpen _).union (PrimeSpectrum.isCompact_basicOpen _)

/-- Restricting a global function of `X` to an open `U`, read through `U.topIso`, is the
restriction map of the structure presheaf of `X` along `U ≤ ⊤`. -/
lemma _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.topIso_hom_ι_appTop (U : (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.planesScheme k).Opens) (r : Γ(Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.planesScheme k, ⊤)) :
    U.topIso.hom (U.ι.appTop r) = (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.planesScheme k).presheaf.map (homOfLE le_top : U ⟶ ⊤).op r := by
  simp only [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom]
  rfl

/-- The evaluation at the origin of the punctured plane `U`, read on the functions of the stack of
`U` at `id_U`. -/
def _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.evalOpens (U : (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.planesScheme k).Opens)
    (ε : (Spec.structureSheaf (planesRing k)).obj.obj (op U) →+* k) :
    (Stacks.AlgebraicGeometry.FibredSite.ringStructureSheafCore B _ hS
      (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B _ hS (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensObj k B hS U)).val.val.p
      (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B _ hS (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensObj k B hS U)).val.isFiberedInGroupoids .fppf).obj.obj
      (op (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensArrow.{u, w} k B hS U).left) →+* k :=
  ε.comp (U.topIso.hom.hom.comp (RingHom.id Γ(U.toScheme, ⊤)))

/-- `evalOpens U ε` on the image of a global function `r` of `X` under the ring map at the
terminal arrow is `ε` applied to the restriction of `r` to `U`. -/
lemma _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.evalOpens_pushforwardSectionsRingHom (U : (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.planesScheme k).Opens)
    (ε : (Spec.structureSheaf (planesRing k)).obj.obj (op U) →+* k) (r : Γ(Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.planesScheme k, ⊤)) :
    Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.evalOpens.{u, w} k B hS U ε
        (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pushforwardSectionsRingHom (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensMap.{u, w} k B hS U) (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensArrow.{u, w} k B hS U) r) =
      ε ((Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.planesScheme k).presheaf.map (homOfLE le_top : U ⟶ ⊤).op r) := by
  rw [← Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.topIso_hom_ι_appTop, ← Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.pushforwardSectionsRingHom_opensArrow.{u, w} k B hS U r]
  rfl

/-- **The left hand side of Stacks 0GRN is nonzero** for the two punctured planes `V`, `W` of
`X`: `(V → X)_{QCoh,*}𝒪 ⊗ (W → X)_{QCoh,*}𝒪` is not zero. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.not_isZero_tensorPushforwardUnits :
    ¬ IsZero (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.tensorPushforwardUnits (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensMap.{u, w} k B hS (openV k))
      (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensMap.{u, w} k B hS (openW k))) := by
  obtain ⟨hqcV, hqsV⟩ :=
    Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.isQuasiCompactMorphism_and_isQuasiSeparated_opensMap.{u, w} k B hS _ (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.isCompact_openV k)
  obtain ⟨hqcW, hqsW⟩ :=
    Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.isQuasiCompactMorphism_and_isQuasiSeparated_opensMap.{u, w} k B hS _ (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.isCompact_openW k)
  have hx₀ := Stacks.AlgebraicGeometry.Stack.flatObject_schemeStack_id.{u, w} B _ hS (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.baseObj k B hS)
  obtain ⟨lV, mV, h1V, haddV, hsmulV⟩ := Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.exists_eval_pushforwardUnit _ hqcV hqsV hx₀
    (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.isTerminalOpensArrow.{u, w} k B hS (openV k)) (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.evalOpens.{u, w} k B hS _ (evalV k))
  obtain ⟨lW, mW, h1W, haddW, hsmulW⟩ := Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.exists_eval_pushforwardUnit _ hqcW hqsW hx₀
    (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.isTerminalOpensArrow.{u, w} k B hS (openW k)) (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.evalOpens.{u, w} k B hS _ (evalW k))
  refine Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.not_isZero_tensorObj_of_eval _ _ (inferInstanceAs (IsAffine (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.planesScheme k)))
    ((Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.evalOpens.{u, w} k B hS _ (evalV k)).comp
      (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pushforwardSectionsRingHom _ (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensArrow.{u, w} k B hS (openV k))))
    lV lW haddV haddW hsmulV (fun r m => ?_) mV mW h1V h1W
  rw [hsmulW]
  congr 1
  change Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.evalOpens.{u, w} k B hS _ (evalW k) (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pushforwardSectionsRingHom _ _ r) =
    Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.evalOpens.{u, w} k B hS _ (evalV k) (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pushforwardSectionsRingHom _ _ r)
  exact ((Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.evalOpens_pushforwardSectionsRingHom.{u, w} k B hS (openW k) (evalW k) r).trans
    (evalV_res_eq_evalW_res k r).symm).trans
    (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.evalOpens_pushforwardSectionsRingHom.{u, w} k B hS (openV k) (evalV k) r).symm

/-- **Stacks 0GRN fails for the two punctured planes `V`, `W` of `X`**: for every 2-commutative
square over `(V → X, W → X)` — in particular for the 2-fibre product `V ×_X W` — there is no
isomorphism `(V → X)_{QCoh,*}𝒪_V ⊗ (W → X)_{QCoh,*}𝒪_W ≅ f_{QCoh,*}𝒪_{V ×_X W}`. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.isEmpty_tensorIso
    (sq : Stacks.CategoryTheory.Bicategory.TwoCommSq (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensMap.{u, w} k B hS (openV k))
      (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensMap.{u, w} k B hS (openW k))) :
    IsEmpty (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.tensorPushforwardUnits (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensMap.{u, w} k B hS (openV k))
        (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensMap.{u, w} k B hS (openW k)) ≅
      Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pushforwardUnit (sq.fst ≫ Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensMap.{u, w} k B hS (openV k))) :=
  ⟨fun e => Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.not_isZero_tensorPushforwardUnits.{u, w} k B hS
    ((Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isZero_pushforwardUnit_of_isEmpty _ (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.isEmpty_of_twoCommSq.{u, w} k B hS
      (openV_inf_openW k) sq)).of_iso e)⟩

/-- The counterexample to Stacks 0GRN, with its hypotheses: the open immersions of the two
punctured planes of `X` are representable, quasi-compact, quasi-separated and flat, and for the
2-fibre product there is no isomorphism between the two sides. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.counterexample :
    Stacks.RepresentableMorphism.IsRepresentableMorphism
        (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B _ hS (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensObj k B hS (openV k))).val.val.p
        (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B _ hS (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.baseObj k B hS)).val.val.p
        (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensMap.{u, w} k B hS (openV k)).hom) ∧
      Stacks.AlgebraicGeometry.Stack.IsQuasiCompactMorphism B _ hS (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensMap.{u, w} k B hS (openV k)) ∧
      Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsQuasiSeparated B _ hS (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensMap.{u, w} k B hS (openV k)) ∧
      Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsFlat B _ hS (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensMap.{u, w} k B hS (openV k)) ∧
      Stacks.RepresentableMorphism.IsRepresentableMorphism
        (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B _ hS (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensObj k B hS (openW k))).val.val.p
        (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B _ hS (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.baseObj k B hS)).val.val.p
        (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensMap.{u, w} k B hS (openW k)).hom) ∧
      Stacks.AlgebraicGeometry.Stack.IsQuasiCompactMorphism B _ hS (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensMap.{u, w} k B hS (openW k)) ∧
      Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsQuasiSeparated B _ hS (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensMap.{u, w} k B hS (openW k)) ∧
      Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsFlat B _ hS (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensMap.{u, w} k B hS (openW k)) ∧
      IsEmpty (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.tensorPushforwardUnits (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensMap.{u, w} k B hS (openV k))
          (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensMap.{u, w} k B hS (openW k)) ≅
        Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pushforwardUnit ((Stacks.AlgebraicGeometry.Stack.twoFibreProductSquareAlgebraicStacks B _ hS
          (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensMap.{u, w} k B hS (openV k)) (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensMap.{u, w} k B hS (openW k))).fst ≫
            Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.opensMap.{u, w} k B hS (openV k))) :=
  ⟨Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isRepresentableMorphism_schemeStackMap _,
    (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.isQuasiCompactMorphism_and_isQuasiSeparated_opensMap.{u, w} k B hS _ (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.isCompact_openV k)).1,
    (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.isQuasiCompactMorphism_and_isQuasiSeparated_opensMap.{u, w} k B hS _ (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.isCompact_openV k)).2,
    Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.isFlat_opensMap.{u, w} k B hS _, Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isRepresentableMorphism_schemeStackMap _,
    (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.isQuasiCompactMorphism_and_isQuasiSeparated_opensMap.{u, w} k B hS _ (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.isCompact_openW k)).1,
    (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.isQuasiCompactMorphism_and_isQuasiSeparated_opensMap.{u, w} k B hS _ (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.isCompact_openW k)).2,
    Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.isFlat_opensMap.{u, w} k B hS _, Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.isEmpty_tensorIso.{u, w} k B hS _⟩

end TensorPushforwardPlanes

open _root_.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes in
/-- **Stacks 0GRN, as printed, is false.** It is not true that for all 1-morphisms
`a : 𝒴 ⟶ 𝒳`, `b : 𝒵 ⟶ 𝒳` of algebraic stacks which are representable (by schemes),
quasi-compact, quasi-separated and flat,
`a_{QCoh,*}𝒪_𝒴 ⊗_{𝒪_𝒳} b_{QCoh,*}𝒪_𝒵 ≅ f_{QCoh,*}𝒪_{𝒴 ×_𝒳 𝒵}` for the projection
`f : 𝒴 ×_𝒳 𝒵 ⟶ 𝒳` of the 2-fibre product; not even an abstract isomorphism exists in general.

The counterexample: `X = Spec A`, `A = k[x, y, z, w] / (xz, xw, yz, yw)` the union of two planes
meeting at the origin, viewed as an algebraic stack over itself, and `a`, `b` the open immersions
of the punctured planes `V = D(z) ∪ D(w)` and `W = D(x) ∪ D(y)`. They are disjoint, so the right
hand side is `0`, while on global sections the left hand side is
`Γ(V, 𝒪) ⊗_A Γ(W, 𝒪) = k[z, w] ⊗_A k[x, y] = k`. Here `quasicoherentDirectImage` is
`f_{QCoh,*}` of Stacks 077A, `⊗` the tensor product of `QCoh(𝒪_𝒳)` of Stacks 0GQM (the local
instance `fppfModulesMonoidal`, the tensor product sheaf) and `𝟙_` the structure sheaf. The
source's proof breaks at its last step: the
Künneth formula (**Lemma 0FLQ**) computes `Rf_*𝒪 = Ra_*𝒪 ⊗^𝐋 Rb_*𝒪`, and reading off `H⁰` of the
right hand side as `a_*𝒪 ⊗ b_*𝒪` needs `H¹(V, 𝒪) = 0` or flatness; here `H¹(V, 𝒪) ≠ 0` (a punctured
plane) and `Γ(V, 𝒪) = A / (x, y)` is not flat over `A`. The same failure occurs with `a = b` the
open immersion `D(x) ∪ D(z) → Spec k[x, y, z, w] / (xy - zw)`
(`AlgebraicGeometry.TensorPushforwardCounterexample.not_injective_lmul'_coneSections`). The
statement holds when one leg is affine
(`AlgebraicGeometry.Stack.AlgebraicStacks.isIso_tensorPushforwardMap`). -/
@[stacks 0GRN "as printed it is false: a counterexample at X = Spec A, \
  A = k[x,y,z,w]/(xz,xw,yz,yw), with a, b the open immersions of the two punctured planes \
  D(z) ∪ D(w) and D(x) ∪ D(y); the 2-fibre product is empty so f_{QCoh,*}O = 0, while \
  a_{QCoh,*}O ⊗ b_{QCoh,*}O ≠ 0 since Γ(V,O) ⊗_A Γ(W,O) = k (H¹(V,O) ≠ 0 and Γ(V,O) is not A-flat)"]
theorem _root_.Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.not_forall_nonempty_tensorPushforwardUnits_iso :
    ¬ ∀ (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
      (𝒳 𝒴 𝒵 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS) (a : 𝒴 ⟶ 𝒳) (b : 𝒵 ⟶ 𝒳),
      Stacks.RepresentableMorphism.IsRepresentableMorphism 𝒴.val.val.p 𝒳.val.val.p
        (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor a.hom) →
      Stacks.AlgebraicGeometry.Stack.IsQuasiCompactMorphism B S hS a → Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsQuasiSeparated B S hS a →
      Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsFlat B S hS a →
      Stacks.RepresentableMorphism.IsRepresentableMorphism 𝒵.val.val.p 𝒳.val.val.p
        (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor b.hom) →
      Stacks.AlgebraicGeometry.Stack.IsQuasiCompactMorphism B S hS b → Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsQuasiSeparated B S hS b →
      Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsFlat B S hS b →
      Nonempty ((Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.quasicoherentDirectImage B S hS a).obj (𝟙_ _) ⊗
          (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.quasicoherentDirectImage B S hS b).obj (𝟙_ _) ≅
        (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.quasicoherentDirectImage B S hS
          ((Stacks.AlgebraicGeometry.Stack.twoFibreProductSquareAlgebraicStacks B S hS a b).fst ≫ a)).obj (𝟙_ _)) := by
  intro h
  obtain ⟨B, hS⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_contains (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.planesScheme (ULift.{u} ℚ))
  obtain ⟨hrV, hqcV, hqsV, hfV, hrW, hqcW, hqsW, hfW, hE⟩ :=
    Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.TensorPushforwardPlanes.counterexample.{u, w} (ULift.{u} ℚ) B hS
  exact hE.false (h B _ hS _ _ _ _ _ hrV hqcV hqsV hfV hrW hqcW hqsW hfW).some

end AlgebraicGeometry.Stack.AlgebraicStacks
