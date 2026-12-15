module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import StacksFrontier.Algebra.DifferentialGraded.Module.CochainComplex
public import StacksFrontier.Algebra.DifferentialGraded.Module.Homotopy
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GoodDifferentialGradedResolutionColimit
import StacksFrontier.Homology.HomologyColimit

/-!
# Filtered colimits of differential graded modules

Let `(B, d)` be a differential graded algebra over a commutative ring `R` and let
`T : J ⥤ Mod_{(B, d)}` be a filtered diagram of right differential graded `B`-modules. This file
constructs its colimit concretely. The underlying right `B`-module is the colimit of the
underlying modules, so its elements are germs `ι_j x`; its homogeneous part of degree `n` is the
union of the images of the homogeneous parts of degree `n` of the terms, and its differential is
the colimit of the differentials. The cochain complex underlying the colimit is then the
colimit of the cochain complexes underlying the terms, so cohomology commutes with the colimit.

## Main definitions

* `DifferentialGradedModule.FilteredColimit.colimitModule`: the colimit, a right differential
  graded `B`-module, with coprojections `DifferentialGradedModule.FilteredColimit.ι`.
* `DifferentialGradedModule.FilteredColimit.desc`: the homomorphism out of the colimit attached
  to a cocone.

## Main results

* `DifferentialGradedModule.FilteredColimit.isColimit`: the colimit cocone is a colimit.
* `DifferentialGradedModule.FilteredColimit.isColimitToCochainComplex`: the cochain complexes
  underlying the coprojections form a colimit cocone of cochain complexes.
* `DifferentialGradedModule.FilteredColimit.quasiIso_ι`: **a filtered colimit of differential
  graded modules whose transition maps are quasi-isomorphisms is quasi-isomorphic to each of its
  terms.**

## References

* [Stacks Project, Tag 09JJ](https://stacks.math.columbia.edu/tag/09JJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped DirectSum

universe w x b v u

namespace Stacks.FilteredColimit

variable {Jdx : Type w} [Category.{x} Jdx] [IsFiltered Jdx] {B : Type u} [Category.{v} B]
  [Abelian B] [HasColimitsOfShape Jdx B] [HasExactColimitsOfShape Jdx B] {I : Type b}
  {cs : ComplexShape I}

/-- **A filtered colimit of complexes all of whose transition maps are quasi-isomorphisms is
quasi-isomorphic to each of its terms**, in an abelian category whose colimits of that shape are
exact. Cohomology commutes with the colimit, and the resulting diagram of cohomology objects has
invertible transition maps, so its colimit is attained at every index. -/
theorem quasiIso_ι_of_isColimit (G : Jdx ⥤ HomologicalComplex B cs)
    (hG : ∀ ⦃i j : Jdx⦄ (f : i ⟶ j), QuasiIso (G.map f)) {c : Cocone G} (hc : IsColimit c)
    (j : Jdx) : QuasiIso (c.ι.app j) := by
  rw [quasiIso_iff_isIso_homologyMap]
  intro i
  have := Stacks.HomologyColimit.preservesColimitsOfShape_homologyFunctor (A := B) (J := Jdx) cs i
  have hec : (G ⋙ HomologicalComplex.homologyFunctor B cs i).IsEventuallyConstantFrom j :=
    fun _ f ↦ (quasiIso_iff_isIso_homologyMap (G.map f)).mp (hG f) i
  exact hec.isIso_ι_of_isColimit (isColimitOfPreserves _ hc)

omit [IsFiltered Jdx] in
/-- **A natural transformation of filtered diagrams of complexes all of whose components are
quasi-isomorphisms induces a quasi-isomorphism of colimits**, in an abelian category whose
colimits of that shape are exact: cohomology commutes with the colimits. -/
theorem quasiIso_of_isColimit {G G' : Jdx ⥤ HomologicalComplex B cs} (τ : G ⟶ G')
    (hτ : ∀ j, QuasiIso (τ.app j)) {c : Cocone G} (hc : IsColimit c) {c' : Cocone G'}
    (hc' : IsColimit c') (φ : c.pt ⟶ c'.pt) (hφ : ∀ j, c.ι.app j ≫ φ = τ.app j ≫ c'.ι.app j) :
    QuasiIso φ := by
  rw [quasiIso_iff_isIso_homologyMap]
  intro i
  have := Stacks.HomologyColimit.preservesColimitsOfShape_homologyFunctor (A := B) (J := Jdx) cs i
  let H := HomologicalComplex.homologyFunctor B cs i
  have hτH : ∀ j, IsIso ((Functor.whiskerRight τ H).app j) := fun j =>
    (quasiIso_iff_isIso_homologyMap (τ.app j)).mp (hτ j) i
  have : IsIso (Functor.whiskerRight τ H) := NatIso.isIso_of_isIso_app _
  let e := IsColimit.coconePointsIsoOfNatIso (isColimitOfPreserves H hc)
    (isColimitOfPreserves H hc') (asIso (Functor.whiskerRight τ H))
  have he : H.map φ = e.hom := by
    refine (isColimitOfPreserves H hc).hom_ext fun j => ?_
    rw [IsColimit.coconePointsIsoOfNatIso_hom, IsColimit.ι_map]
    change H.map (c.ι.app j) ≫ H.map φ = H.map (τ.app j) ≫ H.map (c'.ι.app j)
    rw [← H.map_comp, ← H.map_comp, hφ]
  change IsIso (H.map φ)
  rw [he]
  infer_instance

end Stacks.FilteredColimit

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] {B : Stacks.DifferentialGradedAlgebra.{u, u} R}

/-! ### The underlying right module -/

/-- A homomorphism of differential graded modules, as a homomorphism of right modules. -/
def _root_.Stacks.DifferentialGradedModule.Hom.toRightLinearMap {M N : Stacks.DifferentialGradedModule.{u, u, u} B} (f : M ⟶ N) :
    M.M →ₗ[(B.A)ᵐᵒᵖ] N.M where
  toFun := f.toFun
  map_add' := map_add f.toFun
  map_smul' b x := f.map_smul x b.unop

/-- The right linear map underlying `f` sends `x` to `f x`. -/
@[simp] theorem _root_.Stacks.DifferentialGradedModule.Hom.toRightLinearMap_apply {M N : Stacks.DifferentialGradedModule.{u, u, u} B}
    (f : M ⟶ N) (x : M.M) : f.toRightLinearMap x = f.toFun x := rfl

/-- The forgetful functor to right `B`-modules. -/
def _root_.Stacks.DifferentialGradedModule.forgetRightModule (B : Stacks.DifferentialGradedAlgebra.{u, u} R) :
    Stacks.DifferentialGradedModule.{u, u, u} B ⥤ ModuleCat.{u} (B.A)ᵐᵒᵖ where
  obj M := ModuleCat.of _ M.M
  map f := ModuleCat.ofHom f.toRightLinearMap

/-- The image of `f` under `forgetRightModule` sends `x` to `f x`. -/
@[simp] theorem _root_.Stacks.DifferentialGradedModule.forgetRightModule_map_apply {M N : Stacks.DifferentialGradedModule.{u, u, u} B}
    (f : M ⟶ N) (x : M.M) : (Stacks.DifferentialGradedModule.forgetRightModule B).map f x = f.toFun x := rfl

namespace FilteredColimit

variable {J : Type u} [SmallCategory J] [IsFiltered J]
  (T : J ⥤ Stacks.DifferentialGradedModule.{u, u, u} B)

/-- The colimit of the underlying right modules. -/
abbrev _root_.Stacks.DifferentialGradedModule.FilteredColimit.carrier : ModuleCat.{u} (B.A)ᵐᵒᵖ := colimit (T ⋙ Stacks.DifferentialGradedModule.forgetRightModule B)

/-- The germ of an element of a term. -/
abbrev _root_.Stacks.DifferentialGradedModule.FilteredColimit.germ (j : J) (x : (T.obj j).M) : Stacks.DifferentialGradedModule.FilteredColimit.carrier T :=
  colimit.ι (T ⋙ Stacks.DifferentialGradedModule.forgetRightModule B) j x

omit [IsFiltered J] in
/-- The germ of `x` is the germ of its image under a transition map. -/
theorem _root_.Stacks.DifferentialGradedModule.FilteredColimit.germ_map {j k : J} (f : j ⟶ k) (x : (T.obj j).M) :
    Stacks.DifferentialGradedModule.FilteredColimit.germ T k ((T.map f).toFun x) = Stacks.DifferentialGradedModule.FilteredColimit.germ T j x :=
  ConcreteCategory.congr_hom (colimit.w (T ⋙ Stacks.DifferentialGradedModule.forgetRightModule B) f) x

omit [IsFiltered J] in
/-- Taking germs is additive. -/
theorem _root_.Stacks.DifferentialGradedModule.FilteredColimit.germ_add (j : J) (x y : (T.obj j).M) :
    Stacks.DifferentialGradedModule.FilteredColimit.germ T j (x + y) = Stacks.DifferentialGradedModule.FilteredColimit.germ T j x + Stacks.DifferentialGradedModule.FilteredColimit.germ T j y := map_add _ x y

omit [IsFiltered J] in
/-- Taking germs commutes with the right action of `B`. -/
theorem _root_.Stacks.DifferentialGradedModule.FilteredColimit.germ_smul (j : J) (b : (B.A)ᵐᵒᵖ) (x : (T.obj j).M) :
    Stacks.DifferentialGradedModule.FilteredColimit.germ T j (b • x) = b • Stacks.DifferentialGradedModule.FilteredColimit.germ T j x := map_smul _ b x

omit [IsFiltered J] in
/-- The germ of zero is zero. -/
theorem _root_.Stacks.DifferentialGradedModule.FilteredColimit.germ_zero (j : J) : Stacks.DifferentialGradedModule.FilteredColimit.germ T j 0 = 0 := map_zero _

/-- Every element of the colimit is a germ. -/
theorem _root_.Stacks.DifferentialGradedModule.FilteredColimit.exists_germ (z : Stacks.DifferentialGradedModule.FilteredColimit.carrier T) : ∃ (j : J) (x : (T.obj j).M), Stacks.DifferentialGradedModule.FilteredColimit.germ T j x = z :=
  Concrete.colimit_exists_rep _ z

/-- Two germs are equal if and only if the elements become equal under transition maps to a
common index. -/
theorem _root_.Stacks.DifferentialGradedModule.FilteredColimit.germ_eq_iff {i j : J} (x : (T.obj i).M) (y : (T.obj j).M) :
    Stacks.DifferentialGradedModule.FilteredColimit.germ T i x = Stacks.DifferentialGradedModule.FilteredColimit.germ T j y ↔
      ∃ (k : J) (f : i ⟶ k) (g : j ⟶ k), (T.map f).toFun x = (T.map g).toFun y :=
  Concrete.colimit_rep_eq_iff_exists (T ⋙ Stacks.DifferentialGradedModule.forgetRightModule B) x y

/-- Two elements of the colimit are germs at a common index. -/
theorem _root_.Stacks.DifferentialGradedModule.FilteredColimit.exists_germ₂ (z w : Stacks.DifferentialGradedModule.FilteredColimit.carrier T) :
    ∃ (j : J) (x y : (T.obj j).M), Stacks.DifferentialGradedModule.FilteredColimit.germ T j x = z ∧ Stacks.DifferentialGradedModule.FilteredColimit.germ T j y = w := by
  obtain ⟨i, x, rfl⟩ := Stacks.DifferentialGradedModule.FilteredColimit.exists_germ T z
  obtain ⟨i', y, rfl⟩ := Stacks.DifferentialGradedModule.FilteredColimit.exists_germ T w
  exact ⟨IsFiltered.max i i', (T.map (IsFiltered.leftToMax i i')).toFun x,
    (T.map (IsFiltered.rightToMax i i')).toFun y, Stacks.DifferentialGradedModule.FilteredColimit.germ_map T _ x, Stacks.DifferentialGradedModule.FilteredColimit.germ_map T _ y⟩

/-- The structure ring homomorphism `R → Bᵐᵒᵖ`. -/
def _root_.Stacks.DifferentialGradedModule.FilteredColimit.scalarHom : R →+* (B.A)ᵐᵒᵖ :=
  (algebraMap R B.A).toOpposite fun _ _ => Algebra.commutes' _ _

/-- The colimit as an `R`-module, through the structure homomorphism. -/
@[implicit_reducible]
def _root_.Stacks.DifferentialGradedModule.FilteredColimit.moduleR : Module R (Stacks.DifferentialGradedModule.FilteredColimit.carrier T) := Module.compHom _ (Stacks.DifferentialGradedModule.FilteredColimit.scalarHom (B := B))

attribute [local instance] Stacks.DifferentialGradedModule.FilteredColimit.moduleR

omit [IsFiltered J] in
/-- The action of `r : R` on the colimit is the action of its image in `Bᵐᵒᵖ`. -/
theorem _root_.Stacks.DifferentialGradedModule.FilteredColimit.smul_def (r : R) (z : Stacks.DifferentialGradedModule.FilteredColimit.carrier T) : r • z = Stacks.DifferentialGradedModule.FilteredColimit.scalarHom (B := B) r • z := rfl

/-- The actions of `R` and `Bᵐᵒᵖ` on the colimit form a scalar tower. -/
instance _root_.Stacks.DifferentialGradedModule.FilteredColimit.instIsScalarTowerMulOppositeACarrierCarrier : IsScalarTower R (B.A)ᵐᵒᵖ (Stacks.DifferentialGradedModule.FilteredColimit.carrier T) where
  smul_assoc r b z := by
    change (r • b) • z = Stacks.DifferentialGradedModule.FilteredColimit.scalarHom (B := B) r • (b • z)
    rw [← mul_smul]
    congr 1
    apply MulOpposite.unop_injective
    change r • b.unop = b.unop * algebraMap R B.A r
    rw [Algebra.smul_def, Algebra.commutes]

omit [IsFiltered J] in
/-- In a differential graded module, the action of `r` is the action of its image in `Bᵐᵒᵖ`. -/
theorem _root_.Stacks.DifferentialGradedModule.FilteredColimit.smul_eq_scalarHom (M : Stacks.DifferentialGradedModule.{u, u, u} B) (r : R) (x : M.M) :
    r • x = Stacks.DifferentialGradedModule.FilteredColimit.scalarHom (B := B) r • x := by
  calc r • x = r • ((1 : (B.A)ᵐᵒᵖ) • x) := by rw [one_smul]
    _ = (r • (1 : (B.A)ᵐᵒᵖ)) • x := (smul_assoc r (1 : (B.A)ᵐᵒᵖ) x).symm
    _ = Stacks.DifferentialGradedModule.FilteredColimit.scalarHom (B := B) r • x := by
      congr 1
      apply MulOpposite.unop_injective
      change r • (1 : B.A) = algebraMap R B.A r
      rw [Algebra.smul_def, mul_one]

omit [IsFiltered J] in
/-- Taking germs is `R`-linear. -/
theorem _root_.Stacks.DifferentialGradedModule.FilteredColimit.germ_smulR (j : J) (r : R) (x : (T.obj j).M) :
    Stacks.DifferentialGradedModule.FilteredColimit.germ T j (r • x) = r • Stacks.DifferentialGradedModule.FilteredColimit.germ T j x := by
  rw [Stacks.DifferentialGradedModule.FilteredColimit.smul_eq_scalarHom, Stacks.DifferentialGradedModule.FilteredColimit.germ_smul, Stacks.DifferentialGradedModule.FilteredColimit.smul_def]

/-- The germ map, as an `R`-linear map. -/
def _root_.Stacks.DifferentialGradedModule.FilteredColimit.germₗ (j : J) : (T.obj j).M →ₗ[R] Stacks.DifferentialGradedModule.FilteredColimit.carrier T where
  toFun := Stacks.DifferentialGradedModule.FilteredColimit.germ T j
  map_add' := Stacks.DifferentialGradedModule.FilteredColimit.germ_add T j
  map_smul' := Stacks.DifferentialGradedModule.FilteredColimit.germ_smulR T j

omit [IsFiltered J] in
/-- The `R`-linear germ map sends `x` to its germ. -/
@[simp] theorem _root_.Stacks.DifferentialGradedModule.FilteredColimit.germₗ_apply (j : J) (x : (T.obj j).M) : Stacks.DifferentialGradedModule.FilteredColimit.germₗ T j x = Stacks.DifferentialGradedModule.FilteredColimit.germ T j x := rfl

/-! ### The grading -/

/-- The homogeneous part of degree `n` of the colimit: the union of the images of the homogeneous
parts of degree `n` of the terms. -/
def _root_.Stacks.DifferentialGradedModule.FilteredColimit.grading (n : ℤ) : Submodule R (Stacks.DifferentialGradedModule.FilteredColimit.carrier T) :=
  ⨆ j, ((T.obj j).grading n).map (Stacks.DifferentialGradedModule.FilteredColimit.germₗ T j)

omit [IsFiltered J] in
/-- The germ of a homogeneous element of degree `n` is homogeneous of degree `n`. -/
theorem _root_.Stacks.DifferentialGradedModule.FilteredColimit.germ_mem_grading {j : J} {n : ℤ} {x : (T.obj j).M} (hx : x ∈ (T.obj j).grading n) :
    Stacks.DifferentialGradedModule.FilteredColimit.germ T j x ∈ Stacks.DifferentialGradedModule.FilteredColimit.grading T n :=
  Submodule.mem_iSup_of_mem j ⟨x, hx, rfl⟩

omit [IsFiltered J] in
/-- The image of the degree-`n` part of a term is contained in the image of the degree-`n` part
of any later term. -/
private theorem _root_.Stacks.DifferentialGradedModule.FilteredColimit.map_grading_le_map_grading {i k : J} (f : i ⟶ k) (n : ℤ) :
    ((T.obj i).grading n).map (Stacks.DifferentialGradedModule.FilteredColimit.germₗ T i) ≤ ((T.obj k).grading n).map (Stacks.DifferentialGradedModule.FilteredColimit.germₗ T k) := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨(T.map f).toFun x, (T.map f).map_grading n x hx, Stacks.DifferentialGradedModule.FilteredColimit.germ_map T f x⟩

/-- An element of the colimit is homogeneous of degree `n` if and only if it is the germ of a
homogeneous element of degree `n` of some term. -/
theorem _root_.Stacks.DifferentialGradedModule.FilteredColimit.mem_grading_iff (n : ℤ) (z : Stacks.DifferentialGradedModule.FilteredColimit.carrier T) :
    z ∈ Stacks.DifferentialGradedModule.FilteredColimit.grading T n ↔ ∃ (j : J) (x : (T.obj j).M), x ∈ (T.obj j).grading n ∧ Stacks.DifferentialGradedModule.FilteredColimit.germ T j x = z := by
  refine ⟨fun hz => ?_, ?_⟩
  · have : Nonempty J := IsFiltered.nonempty
    obtain ⟨j, x, hx, rfl⟩ := (Submodule.mem_iSup_of_directed _ fun i k =>
      ⟨IsFiltered.max i k, Stacks.DifferentialGradedModule.FilteredColimit.map_grading_le_map_grading T (IsFiltered.leftToMax i k) n,
        Stacks.DifferentialGradedModule.FilteredColimit.map_grading_le_map_grading T (IsFiltered.rightToMax i k) n⟩).1 hz
    exact ⟨j, x, hx, rfl⟩
  · rintro ⟨j, x, hx, rfl⟩
    exact Stacks.DifferentialGradedModule.FilteredColimit.germ_mem_grading T hx

/-! ### Additive maps out of the colimit -/

/-- The colimit cocone of abelian groups underlying the colimit of right modules. -/
def _root_.Stacks.DifferentialGradedModule.FilteredColimit.isColimitAdd : IsColimit ((forget₂ (ModuleCat.{u} (B.A)ᵐᵒᵖ) AddCommGrpCat.{u}).mapCocone
    (colimit.cocone (T ⋙ Stacks.DifferentialGradedModule.forgetRightModule B))) :=
  isColimitOfPreserves _ (colimit.isColimit _)

/-- **An additive map out of the colimit** attached to a compatible family of additive maps out
of the terms. -/
def _root_.Stacks.DifferentialGradedModule.FilteredColimit.descAdd {G : Type u} [AddCommGroup G] (φ : ∀ j, (T.obj j).M →+ G)
    (hφ : ∀ ⦃j k : J⦄ (f : j ⟶ k) (x : (T.obj j).M), φ k ((T.map f).toFun x) = φ j x) :
    Stacks.DifferentialGradedModule.FilteredColimit.carrier T →+ G :=
  ((Stacks.DifferentialGradedModule.FilteredColimit.isColimitAdd T).desc
    { pt := AddCommGrpCat.of G
      ι := { app := fun j => AddCommGrpCat.ofHom (φ j)
             naturality := fun j k f => by
               ext x
               exact hφ f x } }).hom

omit [IsFiltered J] in
/-- The map `descAdd T φ hφ` sends the germ of `x` at `j` to `φ j x`. -/
@[simp] theorem _root_.Stacks.DifferentialGradedModule.FilteredColimit.descAdd_germ {G : Type u} [AddCommGroup G] (φ : ∀ j, (T.obj j).M →+ G)
    (hφ : ∀ ⦃j k : J⦄ (f : j ⟶ k) (x : (T.obj j).M), φ k ((T.map f).toFun x) = φ j x)
    (j : J) (x : (T.obj j).M) : Stacks.DifferentialGradedModule.FilteredColimit.descAdd T φ hφ (Stacks.DifferentialGradedModule.FilteredColimit.germ T j x) = φ j x :=
  ConcreteCategory.congr_hom ((Stacks.DifferentialGradedModule.FilteredColimit.isColimitAdd T).fac _ j) x

/-- Two additive maps out of the colimit agreeing on germs are equal. -/
theorem _root_.Stacks.DifferentialGradedModule.FilteredColimit.addHom_ext {G : Type u} [AddCommGroup G] {φ ψ : Stacks.DifferentialGradedModule.FilteredColimit.carrier T →+ G}
    (h : ∀ (j : J) (x : (T.obj j).M), φ (Stacks.DifferentialGradedModule.FilteredColimit.germ T j x) = ψ (Stacks.DifferentialGradedModule.FilteredColimit.germ T j x)) : φ = ψ := by
  ext z
  obtain ⟨j, x, rfl⟩ := Stacks.DifferentialGradedModule.FilteredColimit.exists_germ T z
  exact h j x

/-! ### The decomposition into homogeneous parts -/

/-- The homogeneous part of degree `n` of a term maps into that of the colimit. -/
def _root_.Stacks.DifferentialGradedModule.FilteredColimit.germGrading (j : J) (n : ℤ) : (T.obj j).grading n →+ Stacks.DifferentialGradedModule.FilteredColimit.grading T n where
  toFun x := ⟨Stacks.DifferentialGradedModule.FilteredColimit.germ T j x, Stacks.DifferentialGradedModule.FilteredColimit.germ_mem_grading T x.property⟩
  map_zero' := Subtype.ext (Stacks.DifferentialGradedModule.FilteredColimit.germ_zero T j)
  map_add' x y := Subtype.ext (Stacks.DifferentialGradedModule.FilteredColimit.germ_add T j x y)

/-- The decomposition of a term, carried into the homogeneous parts of the colimit. -/
def _root_.Stacks.DifferentialGradedModule.FilteredColimit.decompAt (j : J) : (T.obj j).M →+ ⨁ n, Stacks.DifferentialGradedModule.FilteredColimit.grading T n :=
  (DirectSum.map (Stacks.DifferentialGradedModule.FilteredColimit.germGrading T j)).comp
    (DirectSum.decomposeAddEquiv (T.obj j).grading).toAddMonoidHom

omit [IsFiltered J] in
/-- On a homogeneous element of degree `n`, `decompAt` is its germ placed in degree `n`. -/
theorem _root_.Stacks.DifferentialGradedModule.FilteredColimit.decompAt_of_mem (j : J) {n : ℤ} {x : (T.obj j).M} (hx : x ∈ (T.obj j).grading n) :
    Stacks.DifferentialGradedModule.FilteredColimit.decompAt T j x = DirectSum.of (fun n => Stacks.DifferentialGradedModule.FilteredColimit.grading T n) n ⟨Stacks.DifferentialGradedModule.FilteredColimit.germ T j x, Stacks.DifferentialGradedModule.FilteredColimit.germ_mem_grading T hx⟩ := by
  change DirectSum.map (Stacks.DifferentialGradedModule.FilteredColimit.germGrading T j) (DirectSum.decompose (T.obj j).grading x) = _
  rw [DirectSum.decompose_of_mem _ hx, DirectSum.map_of]
  rfl

omit [IsFiltered J] in
/-- The maps `decompAt` are compatible with the transition maps. -/
theorem _root_.Stacks.DifferentialGradedModule.FilteredColimit.decompAt_map {j k : J} (f : j ⟶ k) (x : (T.obj j).M) :
    Stacks.DifferentialGradedModule.FilteredColimit.decompAt T k ((T.map f).toFun x) = Stacks.DifferentialGradedModule.FilteredColimit.decompAt T j x := by
  induction x using DirectSum.Decomposition.inductionOn (T.obj j).grading with
  | zero => rw [map_zero, map_zero, map_zero]
  | @homogeneous n x =>
      obtain ⟨x, hx⟩ := x
      rw [Stacks.DifferentialGradedModule.FilteredColimit.decompAt_of_mem T k ((T.map f).map_grading _ x hx), Stacks.DifferentialGradedModule.FilteredColimit.decompAt_of_mem T j hx]
      congr 2
      exact Stacks.DifferentialGradedModule.FilteredColimit.germ_map T f x
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- The decomposition of the colimit into its homogeneous parts. -/
def _root_.Stacks.DifferentialGradedModule.FilteredColimit.decompose : Stacks.DifferentialGradedModule.FilteredColimit.carrier T →+ ⨁ n, Stacks.DifferentialGradedModule.FilteredColimit.grading T n :=
  Stacks.DifferentialGradedModule.FilteredColimit.descAdd T (Stacks.DifferentialGradedModule.FilteredColimit.decompAt T) fun _ _ f x => Stacks.DifferentialGradedModule.FilteredColimit.decompAt_map T f x

/-- The colimit is the internal direct sum of its homogeneous parts `grading T n`. -/
instance _root_.Stacks.DifferentialGradedModule.FilteredColimit.decomposition : DirectSum.Decomposition (Stacks.DifferentialGradedModule.FilteredColimit.grading T) where
  decompose' := Stacks.DifferentialGradedModule.FilteredColimit.decompose T
  left_inv z := by
    obtain ⟨j, x, rfl⟩ := Stacks.DifferentialGradedModule.FilteredColimit.exists_germ T z
    change DirectSum.coeAddMonoidHom (Stacks.DifferentialGradedModule.FilteredColimit.grading T) (Stacks.DifferentialGradedModule.FilteredColimit.decompose T (Stacks.DifferentialGradedModule.FilteredColimit.germ T j x)) = Stacks.DifferentialGradedModule.FilteredColimit.germ T j x
    rw [Stacks.DifferentialGradedModule.FilteredColimit.decompose, Stacks.DifferentialGradedModule.FilteredColimit.descAdd_germ]
    induction x using DirectSum.Decomposition.inductionOn (T.obj j).grading with
    | zero => rw [map_zero, map_zero, Stacks.DifferentialGradedModule.FilteredColimit.germ_zero]
    | @homogeneous n x =>
        obtain ⟨x, hx⟩ := x
        rw [Stacks.DifferentialGradedModule.FilteredColimit.decompAt_of_mem T j hx, DirectSum.coeAddMonoidHom_of]
    | add x y hx hy => rw [map_add, map_add, hx, hy, Stacks.DifferentialGradedModule.FilteredColimit.germ_add]
  right_inv d := by
    induction d using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero]
    | of n z =>
        obtain ⟨z, hz⟩ := z
        obtain ⟨j, x, hx, rfl⟩ := (Stacks.DifferentialGradedModule.FilteredColimit.mem_grading_iff T n _).1 hz
        rw [DirectSum.coeAddMonoidHom_of]
        change Stacks.DifferentialGradedModule.FilteredColimit.decompose T (Stacks.DifferentialGradedModule.FilteredColimit.germ T j x) = _
        rw [Stacks.DifferentialGradedModule.FilteredColimit.decompose, Stacks.DifferentialGradedModule.FilteredColimit.descAdd_germ, Stacks.DifferentialGradedModule.FilteredColimit.decompAt_of_mem T j hx]
    | add d e hd he => rw [map_add, map_add, hd, he]

/-! ### The differential -/

/-- The differential of the colimit, as an additive map: the colimit of the differentials. -/
def _root_.Stacks.DifferentialGradedModule.FilteredColimit.dAdd : Stacks.DifferentialGradedModule.FilteredColimit.carrier T →+ Stacks.DifferentialGradedModule.FilteredColimit.carrier T :=
  Stacks.DifferentialGradedModule.FilteredColimit.descAdd T (fun j => (Stacks.DifferentialGradedModule.FilteredColimit.germₗ T j).toAddMonoidHom.comp (T.obj j).d.toAddMonoidHom)
    fun j k f x => by
      change Stacks.DifferentialGradedModule.FilteredColimit.germ T k ((T.obj k).d ((T.map f).toFun x)) = Stacks.DifferentialGradedModule.FilteredColimit.germ T j ((T.obj j).d x)
      rw [← LinearMap.comp_apply (T.obj k).d, ← (T.map f).map_d, LinearMap.comp_apply,
        Stacks.DifferentialGradedModule.FilteredColimit.germ_map]

omit [IsFiltered J] in
/-- The differential of a germ is the germ of the differential. -/
@[simp] theorem _root_.Stacks.DifferentialGradedModule.FilteredColimit.dAdd_germ (j : J) (x : (T.obj j).M) :
    Stacks.DifferentialGradedModule.FilteredColimit.dAdd T (Stacks.DifferentialGradedModule.FilteredColimit.germ T j x) = Stacks.DifferentialGradedModule.FilteredColimit.germ T j ((T.obj j).d x) :=
  Stacks.DifferentialGradedModule.FilteredColimit.descAdd_germ T _ _ j x

/-- The differential of the colimit. -/
def _root_.Stacks.DifferentialGradedModule.FilteredColimit.d : Stacks.DifferentialGradedModule.FilteredColimit.carrier T →ₗ[R] Stacks.DifferentialGradedModule.FilteredColimit.carrier T where
  toFun := Stacks.DifferentialGradedModule.FilteredColimit.dAdd T
  map_add' := map_add (Stacks.DifferentialGradedModule.FilteredColimit.dAdd T)
  map_smul' r z := by
    obtain ⟨j, x, rfl⟩ := Stacks.DifferentialGradedModule.FilteredColimit.exists_germ T z
    rw [RingHom.id_apply, ← Stacks.DifferentialGradedModule.FilteredColimit.germ_smulR, Stacks.DifferentialGradedModule.FilteredColimit.dAdd_germ, Stacks.DifferentialGradedModule.FilteredColimit.dAdd_germ, map_smul, Stacks.DifferentialGradedModule.FilteredColimit.germ_smulR]

/-- The differential of a germ is the germ of the differential. -/
@[simp] theorem _root_.Stacks.DifferentialGradedModule.FilteredColimit.d_germ (j : J) (x : (T.obj j).M) : Stacks.DifferentialGradedModule.FilteredColimit.d T (Stacks.DifferentialGradedModule.FilteredColimit.germ T j x) = Stacks.DifferentialGradedModule.FilteredColimit.germ T j ((T.obj j).d x) :=
  Stacks.DifferentialGradedModule.FilteredColimit.dAdd_germ T j x

/-! ### The colimit as a differential graded module -/

/-- **The colimit of a filtered diagram of differential graded modules.** -/
def _root_.Stacks.DifferentialGradedModule.FilteredColimit.colimitModule : Stacks.DifferentialGradedModule.{u, u, u} B where
  M := Stacks.DifferentialGradedModule.FilteredColimit.carrier T
  module := Stacks.DifferentialGradedModule.FilteredColimit.moduleR T
  rmodule := inferInstance
  isScalarTower := inferInstance
  grading := Stacks.DifferentialGradedModule.FilteredColimit.grading T
  decomposition := Stacks.DifferentialGradedModule.FilteredColimit.decomposition T
  smul_mem n m z b hz hb := by
    obtain ⟨j, x, hx, rfl⟩ := (Stacks.DifferentialGradedModule.FilteredColimit.mem_grading_iff T n z).1 hz
    rw [← Stacks.DifferentialGradedModule.FilteredColimit.germ_smul]
    exact Stacks.DifferentialGradedModule.FilteredColimit.germ_mem_grading T ((T.obj j).smul_mem n m x b hx hb)
  d := Stacks.DifferentialGradedModule.FilteredColimit.d T
  d_comp_d := by
    ext z
    obtain ⟨j, x, rfl⟩ := Stacks.DifferentialGradedModule.FilteredColimit.exists_germ T z
    change Stacks.DifferentialGradedModule.FilteredColimit.d T (Stacks.DifferentialGradedModule.FilteredColimit.d T (Stacks.DifferentialGradedModule.FilteredColimit.germ T j x)) = 0
    rw [Stacks.DifferentialGradedModule.FilteredColimit.d_germ, Stacks.DifferentialGradedModule.FilteredColimit.d_germ, ← LinearMap.comp_apply, (T.obj j).d_comp_d, LinearMap.zero_apply,
      Stacks.DifferentialGradedModule.FilteredColimit.germ_zero]
  d_mem n z hz := by
    obtain ⟨j, x, hx, rfl⟩ := (Stacks.DifferentialGradedModule.FilteredColimit.mem_grading_iff T n z).1 hz
    rw [Stacks.DifferentialGradedModule.FilteredColimit.d_germ]
    exact Stacks.DifferentialGradedModule.FilteredColimit.germ_mem_grading T ((T.obj j).d_mem n x hx)
  leibniz n m z b hz hb := by
    obtain ⟨j, x, hx, rfl⟩ := (Stacks.DifferentialGradedModule.FilteredColimit.mem_grading_iff T n z).1 hz
    change Stacks.DifferentialGradedModule.FilteredColimit.d T (MulOpposite.op b • Stacks.DifferentialGradedModule.FilteredColimit.germ T j x) =
      MulOpposite.op b • Stacks.DifferentialGradedModule.FilteredColimit.d T (Stacks.DifferentialGradedModule.FilteredColimit.germ T j x) +
        (n.negOnePow : ℤ) • (MulOpposite.op (B.d b) • Stacks.DifferentialGradedModule.FilteredColimit.germ T j x)
    rw [← Stacks.DifferentialGradedModule.FilteredColimit.germ_smul, Stacks.DifferentialGradedModule.FilteredColimit.d_germ, Stacks.DifferentialGradedModule.FilteredColimit.d_germ, ← Stacks.DifferentialGradedModule.FilteredColimit.germ_smul, ← Stacks.DifferentialGradedModule.FilteredColimit.germ_smul,
      (T.obj j).leibniz n m x b hx hb, Stacks.DifferentialGradedModule.FilteredColimit.germ_add]
    exact congrArg _ ((Stacks.DifferentialGradedModule.FilteredColimit.germₗ T j).toAddMonoidHom.map_zsmul _ _)

/-- The coprojection from a term into the colimit. -/
def _root_.Stacks.DifferentialGradedModule.FilteredColimit.ι (j : J) : T.obj j ⟶ Stacks.DifferentialGradedModule.FilteredColimit.colimitModule T where
  toFun := Stacks.DifferentialGradedModule.FilteredColimit.germₗ T j
  map_smul x b := Stacks.DifferentialGradedModule.FilteredColimit.germ_smul T j (MulOpposite.op b) x
  map_grading _ _ hx := Stacks.DifferentialGradedModule.FilteredColimit.germ_mem_grading T hx
  map_d := by
    ext x
    exact (Stacks.DifferentialGradedModule.FilteredColimit.d_germ T j x).symm

/-- The coprojection `ι T j` sends `x` to its germ. -/
@[simp] theorem _root_.Stacks.DifferentialGradedModule.FilteredColimit.ι_toFun (j : J) (x : (T.obj j).M) : (Stacks.DifferentialGradedModule.FilteredColimit.ι T j).toFun x = Stacks.DifferentialGradedModule.FilteredColimit.germ T j x := rfl

/-- The coprojections are compatible with the transition maps. -/
@[reassoc (attr := simp)]
theorem _root_.Stacks.DifferentialGradedModule.FilteredColimit.map_ι {j k : J} (f : j ⟶ k) : T.map f ≫ Stacks.DifferentialGradedModule.FilteredColimit.ι T k = Stacks.DifferentialGradedModule.FilteredColimit.ι T j :=
  Stacks.DifferentialGradedModule.Hom.ext (LinearMap.ext fun x => Stacks.DifferentialGradedModule.FilteredColimit.germ_map T f x)

/-- The colimit cocone. -/
def _root_.Stacks.DifferentialGradedModule.FilteredColimit.cocone : Cocone T where
  pt := Stacks.DifferentialGradedModule.FilteredColimit.colimitModule T
  ι := { app := Stacks.DifferentialGradedModule.FilteredColimit.ι T, naturality := fun _ _ f => by rw [Stacks.DifferentialGradedModule.FilteredColimit.map_ι]; exact (Category.comp_id _).symm }

/-- The map of right modules out of the colimit attached to a cocone. -/
def _root_.Stacks.DifferentialGradedModule.FilteredColimit.descRight (s : Cocone T) : Stacks.DifferentialGradedModule.FilteredColimit.carrier T →ₗ[(B.A)ᵐᵒᵖ] s.pt.M :=
  (colimit.desc (T ⋙ Stacks.DifferentialGradedModule.forgetRightModule B) ((Stacks.DifferentialGradedModule.forgetRightModule B).mapCocone s)).hom

omit [IsFiltered J] in
/-- The map `descRight T s` sends the germ of `x` at `j` to `s.ι.app j x`. -/
theorem _root_.Stacks.DifferentialGradedModule.FilteredColimit.descRight_germ (s : Cocone T) (j : J) (x : (T.obj j).M) :
    Stacks.DifferentialGradedModule.FilteredColimit.descRight T s (Stacks.DifferentialGradedModule.FilteredColimit.germ T j x) = (s.ι.app j).toFun x :=
  ConcreteCategory.congr_hom
    (colimit.ι_desc ((Stacks.DifferentialGradedModule.forgetRightModule B).mapCocone s) j) x

/-- The underlying map out of the colimit attached to a cocone. -/
def _root_.Stacks.DifferentialGradedModule.FilteredColimit.descLinear (s : Cocone T) : Stacks.DifferentialGradedModule.FilteredColimit.carrier T →ₗ[R] s.pt.M where
  toFun := Stacks.DifferentialGradedModule.FilteredColimit.descRight T s
  map_add' := map_add _
  map_smul' r z := by
    rw [RingHom.id_apply, Stacks.DifferentialGradedModule.FilteredColimit.smul_def, Stacks.DifferentialGradedModule.FilteredColimit.smul_eq_scalarHom s.pt]
    exact map_smul (Stacks.DifferentialGradedModule.FilteredColimit.descRight T s) _ z

omit [IsFiltered J] in
/-- The map `descLinear T s` sends the germ of `x` at `j` to `s.ι.app j x`. -/
theorem _root_.Stacks.DifferentialGradedModule.FilteredColimit.descLinear_germ (s : Cocone T) (j : J) (x : (T.obj j).M) :
    Stacks.DifferentialGradedModule.FilteredColimit.descLinear T s (Stacks.DifferentialGradedModule.FilteredColimit.germ T j x) = (s.ι.app j).toFun x :=
  Stacks.DifferentialGradedModule.FilteredColimit.descRight_germ T s j x

/-- **The homomorphism out of the colimit attached to a cocone.** -/
def _root_.Stacks.DifferentialGradedModule.FilteredColimit.desc (s : Cocone T) : Stacks.DifferentialGradedModule.FilteredColimit.colimitModule T ⟶ s.pt where
  toFun := Stacks.DifferentialGradedModule.FilteredColimit.descLinear T s
  map_smul z b := map_smul (Stacks.DifferentialGradedModule.FilteredColimit.descRight T s) (MulOpposite.op b) z
  map_grading n z hz := by
    obtain ⟨j, x, hx, rfl⟩ := (Stacks.DifferentialGradedModule.FilteredColimit.mem_grading_iff T n z).1 hz
    change Stacks.DifferentialGradedModule.FilteredColimit.descLinear T s (Stacks.DifferentialGradedModule.FilteredColimit.germ T j x) ∈ _
    rw [Stacks.DifferentialGradedModule.FilteredColimit.descLinear_germ]
    exact (s.ι.app j).map_grading n x hx
  map_d := by
    ext z
    obtain ⟨j, x, rfl⟩ := Stacks.DifferentialGradedModule.FilteredColimit.exists_germ T z
    change Stacks.DifferentialGradedModule.FilteredColimit.descLinear T s (Stacks.DifferentialGradedModule.FilteredColimit.d T (Stacks.DifferentialGradedModule.FilteredColimit.germ T j x)) = s.pt.d (Stacks.DifferentialGradedModule.FilteredColimit.descLinear T s (Stacks.DifferentialGradedModule.FilteredColimit.germ T j x))
    rw [Stacks.DifferentialGradedModule.FilteredColimit.d_germ, Stacks.DifferentialGradedModule.FilteredColimit.descLinear_germ, Stacks.DifferentialGradedModule.FilteredColimit.descLinear_germ]
    exact LinearMap.congr_fun (s.ι.app j).map_d x

/-- The homomorphism `desc T s` sends the germ of `x` at `j` to `s.ι.app j x`. -/
@[simp] theorem _root_.Stacks.DifferentialGradedModule.FilteredColimit.desc_germ (s : Cocone T) (j : J) (x : (T.obj j).M) :
    (Stacks.DifferentialGradedModule.FilteredColimit.desc T s).toFun (Stacks.DifferentialGradedModule.FilteredColimit.germ T j x) = (s.ι.app j).toFun x :=
  Stacks.DifferentialGradedModule.FilteredColimit.descLinear_germ T s j x

/-- Two homomorphisms out of the colimit agreeing on germs are equal. -/
theorem _root_.Stacks.DifferentialGradedModule.FilteredColimit.hom_ext {Y : Stacks.DifferentialGradedModule.{u, u, u} B} {φ ψ : Stacks.DifferentialGradedModule.FilteredColimit.colimitModule T ⟶ Y}
    (h : ∀ (j : J) (x : (T.obj j).M), φ.toFun (Stacks.DifferentialGradedModule.FilteredColimit.germ T j x) = ψ.toFun (Stacks.DifferentialGradedModule.FilteredColimit.germ T j x)) : φ = ψ := by
  refine Stacks.DifferentialGradedModule.Hom.ext (LinearMap.ext fun z => ?_)
  obtain ⟨j, x, rfl⟩ := Stacks.DifferentialGradedModule.FilteredColimit.exists_germ T z
  exact h j x

/-- **The colimit cocone is a colimit.** -/
def _root_.Stacks.DifferentialGradedModule.FilteredColimit.isColimit : IsColimit (Stacks.DifferentialGradedModule.FilteredColimit.cocone T) where
  desc := Stacks.DifferentialGradedModule.FilteredColimit.desc T
  fac s j := Stacks.DifferentialGradedModule.Hom.ext (LinearMap.ext fun x => Stacks.DifferentialGradedModule.FilteredColimit.desc_germ T s j x)
  uniq s m hm := Stacks.DifferentialGradedModule.FilteredColimit.hom_ext T fun j x => by
    rw [Stacks.DifferentialGradedModule.FilteredColimit.desc_germ]
    exact LinearMap.congr_fun (congrArg Stacks.DifferentialGradedModule.Hom.toFun (hm j)) x

/-! ### The underlying cochain complexes -/

/-- In each degree the homogeneous parts of the coprojections form a colimit cocone of
`R`-modules. -/
def _root_.Stacks.DifferentialGradedModule.FilteredColimit.isColimitGrading (n : ℤ) :
    IsColimit ((HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.up ℤ) n).mapCocone
      ((Stacks.DifferentialGradedModule.forgetToCochainComplex B).mapCocone (Stacks.DifferentialGradedModule.FilteredColimit.cocone T))) := by
  refine isColimitOfReflects (forget (ModuleCat.{u} R))
    (Types.FilteredColimit.isColimitOf _ _ ?_ ?_)
  · rintro ⟨z, hz⟩
    obtain ⟨j, x, hx, rfl⟩ := (Stacks.DifferentialGradedModule.FilteredColimit.mem_grading_iff T n z).1 hz
    exact ⟨j, ⟨x, hx⟩, rfl⟩
  · rintro i j ⟨x, hx⟩ ⟨y, hy⟩ h
    obtain ⟨k, f, g, hfg⟩ := (Stacks.DifferentialGradedModule.FilteredColimit.germ_eq_iff T x y).1 (congrArg Subtype.val h)
    exact ⟨k, f, g, Subtype.ext hfg⟩

/-- **The cochain complexes underlying the coprojections form a colimit cocone of cochain
complexes**: the cochain complex underlying the colimit is the colimit of the underlying cochain
complexes. -/
def _root_.Stacks.DifferentialGradedModule.FilteredColimit.isColimitToCochainComplex :
    IsColimit ((Stacks.DifferentialGradedModule.forgetToCochainComplex B).mapCocone (Stacks.DifferentialGradedModule.FilteredColimit.cocone T)) :=
  HomologicalComplex.isColimitOfEval _ _ (Stacks.DifferentialGradedModule.FilteredColimit.isColimitGrading T)

/-- **A filtered colimit of differential graded modules whose transition maps are
quasi-isomorphisms is quasi-isomorphic to each of its terms.** -/
theorem _root_.Stacks.DifferentialGradedModule.FilteredColimit.quasiIso_ι
    (hT : ∀ ⦃i j : J⦄ (f : i ⟶ j), QuasiIso ((Stacks.DifferentialGradedModule.forgetToCochainComplex B).map (T.map f)))
    (j : J) : QuasiIso ((Stacks.DifferentialGradedModule.forgetToCochainComplex B).map (Stacks.DifferentialGradedModule.FilteredColimit.ι T j)) :=
  Stacks.FilteredColimit.quasiIso_ι_of_isColimit (T ⋙ Stacks.DifferentialGradedModule.forgetToCochainComplex B) hT
    (Stacks.DifferentialGradedModule.FilteredColimit.isColimitToCochainComplex T) j

/-! ### Maps of diagrams -/

variable {T} {T' T'' : J ⥤ Stacks.DifferentialGradedModule.{u, u, u} B}

/-- **The homomorphism of colimits induced by a natural transformation of diagrams.** -/
def _root_.Stacks.DifferentialGradedModule.FilteredColimit.map (τ : T ⟶ T') : Stacks.DifferentialGradedModule.FilteredColimit.colimitModule T ⟶ Stacks.DifferentialGradedModule.FilteredColimit.colimitModule T' :=
  Stacks.DifferentialGradedModule.FilteredColimit.desc T ⟨Stacks.DifferentialGradedModule.FilteredColimit.colimitModule T', τ ≫ (Stacks.DifferentialGradedModule.FilteredColimit.cocone T').ι⟩

/-- The map `map τ` sends the germ of `x` at `j` to the germ of `τ.app j x`. -/
@[simp] theorem _root_.Stacks.DifferentialGradedModule.FilteredColimit.map_germ (τ : T ⟶ T') (j : J) (x : (T.obj j).M) :
    (Stacks.DifferentialGradedModule.FilteredColimit.map τ).toFun (Stacks.DifferentialGradedModule.FilteredColimit.germ T j x) = Stacks.DifferentialGradedModule.FilteredColimit.germ T' j ((τ.app j).toFun x) :=
  Stacks.DifferentialGradedModule.FilteredColimit.desc_germ T _ j x

/-- The map `map τ` commutes with the coprojections. -/
theorem _root_.Stacks.DifferentialGradedModule.FilteredColimit.ι_map (τ : T ⟶ T') (j : J) : Stacks.DifferentialGradedModule.FilteredColimit.ι T j ≫ Stacks.DifferentialGradedModule.FilteredColimit.map τ = τ.app j ≫ Stacks.DifferentialGradedModule.FilteredColimit.ι T' j :=
  Stacks.DifferentialGradedModule.Hom.ext (LinearMap.ext fun x => Stacks.DifferentialGradedModule.FilteredColimit.map_germ τ j x)

/-- The identity transformation induces the identity of the colimit. -/
theorem _root_.Stacks.DifferentialGradedModule.FilteredColimit.map_id : Stacks.DifferentialGradedModule.FilteredColimit.map (𝟙 T) = 𝟙 (Stacks.DifferentialGradedModule.FilteredColimit.colimitModule T) :=
  Stacks.DifferentialGradedModule.FilteredColimit.hom_ext T fun j x => Stacks.DifferentialGradedModule.FilteredColimit.map_germ (𝟙 T) j x

/-- A composite of natural transformations induces the composite of the induced maps. -/
theorem _root_.Stacks.DifferentialGradedModule.FilteredColimit.map_comp (τ : T ⟶ T') (τ' : T' ⟶ T'') : Stacks.DifferentialGradedModule.FilteredColimit.map (τ ≫ τ') = Stacks.DifferentialGradedModule.FilteredColimit.map τ ≫ Stacks.DifferentialGradedModule.FilteredColimit.map τ' :=
  Stacks.DifferentialGradedModule.FilteredColimit.hom_ext T fun j x => by
    refine (Stacks.DifferentialGradedModule.FilteredColimit.map_germ (τ ≫ τ') j x).trans ?_
    change _ = (Stacks.DifferentialGradedModule.FilteredColimit.map τ').toFun ((Stacks.DifferentialGradedModule.FilteredColimit.map τ).toFun (Stacks.DifferentialGradedModule.FilteredColimit.germ T j x))
    rw [Stacks.DifferentialGradedModule.FilteredColimit.map_germ, Stacks.DifferentialGradedModule.FilteredColimit.map_germ]
    rfl

/-- **A natural transformation of filtered diagrams whose components are quasi-isomorphisms
induces a quasi-isomorphism of colimits.** -/
theorem _root_.Stacks.DifferentialGradedModule.FilteredColimit.quasiIso_map (τ : T ⟶ T')
    (hτ : ∀ j, QuasiIso ((Stacks.DifferentialGradedModule.forgetToCochainComplex B).map (τ.app j))) :
    QuasiIso ((Stacks.DifferentialGradedModule.forgetToCochainComplex B).map (Stacks.DifferentialGradedModule.FilteredColimit.map τ)) :=
  Stacks.FilteredColimit.quasiIso_of_isColimit (Functor.whiskerRight τ (Stacks.DifferentialGradedModule.forgetToCochainComplex B))
    hτ (Stacks.DifferentialGradedModule.FilteredColimit.isColimitToCochainComplex T) (Stacks.DifferentialGradedModule.FilteredColimit.isColimitToCochainComplex T') _ fun j => by
      change (Stacks.DifferentialGradedModule.forgetToCochainComplex B).map (Stacks.DifferentialGradedModule.FilteredColimit.ι T j) ≫ (Stacks.DifferentialGradedModule.forgetToCochainComplex B).map (Stacks.DifferentialGradedModule.FilteredColimit.map τ) =
        (Stacks.DifferentialGradedModule.forgetToCochainComplex B).map (τ.app j) ≫ (Stacks.DifferentialGradedModule.forgetToCochainComplex B).map (Stacks.DifferentialGradedModule.FilteredColimit.ι T' j)
      rw [← Functor.map_comp, ← Functor.map_comp, Stacks.DifferentialGradedModule.FilteredColimit.ι_map]

/-- **A colimit over a category with a terminal object is attained there**: the coprojection at
the terminal object is bijective. -/
theorem _root_.Stacks.DifferentialGradedModule.FilteredColimit.bijective_ι_of_isTerminal {j : J} (hj : IsTerminal j) :
    Function.Bijective (Stacks.DifferentialGradedModule.FilteredColimit.ι T j).toFun := by
  refine ⟨fun x y hxy => ?_, fun z => ?_⟩
  · obtain ⟨k, f, g, hfg⟩ := (Stacks.DifferentialGradedModule.FilteredColimit.germ_eq_iff T x y).1 hxy
    have h := congrArg (T.map (hj.from k)).toFun hfg
    change (T.map f ≫ T.map (hj.from k)).toFun x = (T.map g ≫ T.map (hj.from k)).toFun y at h
    rwa [← T.map_comp, ← T.map_comp, hj.hom_ext (f ≫ hj.from k) (𝟙 j),
      hj.hom_ext (g ≫ hj.from k) (𝟙 j), T.map_id] at h
  · obtain ⟨k, x, rfl⟩ := Stacks.DifferentialGradedModule.FilteredColimit.exists_germ T z
    exact ⟨(T.map (hj.from k)).toFun x, Stacks.DifferentialGradedModule.FilteredColimit.germ_map T (hj.from k) x⟩

/-! ### Homotopies -/

/-- **The map of right modules out of the colimit attached to a compatible family of maps of
right modules out of the terms.** -/
def _root_.Stacks.DifferentialGradedModule.FilteredColimit.descRightOf {P : Type u} [AddCommGroup P] [Module (B.A)ᵐᵒᵖ P]
    (φ : ∀ j, (T.obj j).M →ₗ[(B.A)ᵐᵒᵖ] P)
    (hφ : ∀ ⦃j k : J⦄ (f : j ⟶ k) (x : (T.obj j).M), φ k ((T.map f).toFun x) = φ j x) :
    Stacks.DifferentialGradedModule.FilteredColimit.carrier T →ₗ[(B.A)ᵐᵒᵖ] P :=
  (colimit.desc (T ⋙ Stacks.DifferentialGradedModule.forgetRightModule B)
    { pt := ModuleCat.of _ P
      ι := { app := fun j => ModuleCat.ofHom (φ j)
             naturality := fun j k f => by
               ext x
               exact hφ f x } }).hom

omit [IsFiltered J] in
/-- The map `descRightOf φ hφ` sends the germ of `x` at `j` to `φ j x`. -/
theorem _root_.Stacks.DifferentialGradedModule.FilteredColimit.descRightOf_germ {P : Type u} [AddCommGroup P] [Module (B.A)ᵐᵒᵖ P]
    (φ : ∀ j, (T.obj j).M →ₗ[(B.A)ᵐᵒᵖ] P)
    (hφ : ∀ ⦃j k : J⦄ (f : j ⟶ k) (x : (T.obj j).M), φ k ((T.map f).toFun x) = φ j x)
    (j : J) (x : (T.obj j).M) : Stacks.DifferentialGradedModule.FilteredColimit.descRightOf φ hφ (Stacks.DifferentialGradedModule.FilteredColimit.germ T j x) = φ j x :=
  ConcreteCategory.congr_hom (colimit.ι_desc (F := T ⋙ Stacks.DifferentialGradedModule.forgetRightModule B) _ j) x

/-- The germ of a homotopy, as a map of right modules into the colimit. -/
def _root_.Stacks.DifferentialGradedModule.FilteredColimit.homotopyGerm {τ τ' : T ⟶ T'} (h : ∀ j, Stacks.DifferentialGradedModule.Homotopy (τ.app j) (τ'.app j)) (j : J) :
    (T.obj j).M →ₗ[(B.A)ᵐᵒᵖ] Stacks.DifferentialGradedModule.FilteredColimit.carrier T' :=
  (colimit.ι (T' ⋙ Stacks.DifferentialGradedModule.forgetRightModule B) j).hom ∘ₗ (h j).toLinearMap

omit [IsFiltered J] in
/-- The map `homotopyGerm h j` sends `x` to the germ of `h j x`. -/
theorem _root_.Stacks.DifferentialGradedModule.FilteredColimit.homotopyGerm_apply {τ τ' : T ⟶ T'} (h : ∀ j, Stacks.DifferentialGradedModule.Homotopy (τ.app j) (τ'.app j)) (j : J)
    (x : (T.obj j).M) : Stacks.DifferentialGradedModule.FilteredColimit.homotopyGerm h j x = Stacks.DifferentialGradedModule.FilteredColimit.germ T' j ((h j).toLinearMap x) := rfl

/-- The map of right modules out of the colimit induced by a compatible family of homotopies,
sending the germ of `x` at `j` to the germ of `h j x`. -/
def _root_.Stacks.DifferentialGradedModule.FilteredColimit.homotopyLinear {τ τ' : T ⟶ T'} (h : ∀ j, Stacks.DifferentialGradedModule.Homotopy (τ.app j) (τ'.app j))
    (hh : ∀ ⦃j k : J⦄ (f : j ⟶ k) (x : (T.obj j).M),
      (h k).toLinearMap ((T.map f).toFun x) = (T'.map f).toFun ((h j).toLinearMap x)) :
    Stacks.DifferentialGradedModule.FilteredColimit.carrier T →ₗ[(B.A)ᵐᵒᵖ] Stacks.DifferentialGradedModule.FilteredColimit.carrier T' :=
  Stacks.DifferentialGradedModule.FilteredColimit.descRightOf (Stacks.DifferentialGradedModule.FilteredColimit.homotopyGerm h) fun j k f x => by
    rw [Stacks.DifferentialGradedModule.FilteredColimit.homotopyGerm_apply, Stacks.DifferentialGradedModule.FilteredColimit.homotopyGerm_apply, hh, Stacks.DifferentialGradedModule.FilteredColimit.germ_map]

omit [IsFiltered J] in
/-- The map `homotopyLinear h hh` sends the germ of `x` at `j` to the germ of `h j x`. -/
theorem _root_.Stacks.DifferentialGradedModule.FilteredColimit.homotopyLinear_germ {τ τ' : T ⟶ T'} (h : ∀ j, Stacks.DifferentialGradedModule.Homotopy (τ.app j) (τ'.app j))
    (hh : ∀ ⦃j k : J⦄ (f : j ⟶ k) (x : (T.obj j).M),
      (h k).toLinearMap ((T.map f).toFun x) = (T'.map f).toFun ((h j).toLinearMap x))
    (j : J) (x : (T.obj j).M) :
    Stacks.DifferentialGradedModule.FilteredColimit.homotopyLinear h hh (Stacks.DifferentialGradedModule.FilteredColimit.germ T j x) = Stacks.DifferentialGradedModule.FilteredColimit.germ T' j ((h j).toLinearMap x) :=
  Stacks.DifferentialGradedModule.FilteredColimit.descRightOf_germ _ _ j x

/-- **A compatible family of homotopies between the components of two natural transformations
induces a homotopy between the induced maps of colimits.** -/
def _root_.Stacks.DifferentialGradedModule.FilteredColimit.mapHomotopy {τ τ' : T ⟶ T'} (h : ∀ j, Stacks.DifferentialGradedModule.Homotopy (τ.app j) (τ'.app j))
    (hh : ∀ ⦃j k : J⦄ (f : j ⟶ k) (x : (T.obj j).M),
      (h k).toLinearMap ((T.map f).toFun x) = (T'.map f).toFun ((h j).toLinearMap x)) :
    Stacks.DifferentialGradedModule.Homotopy (Stacks.DifferentialGradedModule.FilteredColimit.map τ) (Stacks.DifferentialGradedModule.FilteredColimit.map τ') where
  toLinearMap := Stacks.DifferentialGradedModule.FilteredColimit.homotopyLinear h hh
  map_grading n z hz := by
    obtain ⟨j, x, hx, rfl⟩ := (Stacks.DifferentialGradedModule.FilteredColimit.mem_grading_iff T n z).1 hz
    change Stacks.DifferentialGradedModule.FilteredColimit.homotopyLinear h hh (Stacks.DifferentialGradedModule.FilteredColimit.germ T j x) ∈ _
    rw [Stacks.DifferentialGradedModule.FilteredColimit.homotopyLinear_germ]
    exact Stacks.DifferentialGradedModule.FilteredColimit.germ_mem_grading T' ((h j).map_grading n x hx)
  homotopy_eq z := by
    obtain ⟨j, x, rfl⟩ := Stacks.DifferentialGradedModule.FilteredColimit.exists_germ T z
    change (Stacks.DifferentialGradedModule.FilteredColimit.map τ).toFun (Stacks.DifferentialGradedModule.FilteredColimit.germ T j x) - (Stacks.DifferentialGradedModule.FilteredColimit.map τ').toFun (Stacks.DifferentialGradedModule.FilteredColimit.germ T j x) =
      Stacks.DifferentialGradedModule.FilteredColimit.d T' (Stacks.DifferentialGradedModule.FilteredColimit.homotopyLinear h hh (Stacks.DifferentialGradedModule.FilteredColimit.germ T j x)) + Stacks.DifferentialGradedModule.FilteredColimit.homotopyLinear h hh (Stacks.DifferentialGradedModule.FilteredColimit.d T (Stacks.DifferentialGradedModule.FilteredColimit.germ T j x))
    rw [Stacks.DifferentialGradedModule.FilteredColimit.map_germ, Stacks.DifferentialGradedModule.FilteredColimit.map_germ, Stacks.DifferentialGradedModule.FilteredColimit.homotopyLinear_germ, Stacks.DifferentialGradedModule.FilteredColimit.d_germ, Stacks.DifferentialGradedModule.FilteredColimit.d_germ, Stacks.DifferentialGradedModule.FilteredColimit.homotopyLinear_germ,
      ← Stacks.DifferentialGradedModule.FilteredColimit.germ_add, ← (h j).homotopy_eq x]
    exact (map_sub (Stacks.DifferentialGradedModule.FilteredColimit.germₗ T' j) _ _).symm

end FilteredColimit

end DifferentialGradedModule
