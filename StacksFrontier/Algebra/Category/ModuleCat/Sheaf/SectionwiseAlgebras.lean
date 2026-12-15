module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorAlgebraConstruction
public import StacksFrontier.LinearAlgebra.ExteriorPower.Wedge
public import StacksFrontier.LinearAlgebra.TensorAlgebra.SemilinearMap

/-!
# The sectionwise tensor and exterior algebras of a presheaf of modules

Let `O` be a presheaf of commutative rings on a site `(C, J)` and `F` a presheaf of `O`-modules.
This file builds the presheaves

`U ↦ Tⁿ_{O(U)}(F(U))` and `U ↦ ⋀ⁿ_{O(U)}(F(U))`

of sectionwise tensor and exterior powers, makes each family into an `ℕ`-graded algebra of
presheaves of modules (`Stacks.GradedAlgebra`) with its degree-one generator, extends an
`ℕ`-graded such algebra by zero to a `ℤ`-graded one, and sheafifies. This gives the tensor and
the exterior algebra of a sheaf of modules as sheaves of graded algebras concentrated in
nonnegative degrees, as in Stacks Section 17.21.

## Main definitions

* `PresheafOfModules.zeroPresheaf`: the zero presheaf of modules, the constant presheaf at the
  trivial module, and `Stacks.BilinearMap.zero`: the zero bilinear map.
* `Stacks.GradedAlgebra.extendFamily` and `Stacks.GradedAlgebra.extend`: an `ℕ`-graded algebra
  of presheaves of modules, extended to `ℤ` by zero in negative degrees.
* `PresheafOfModules.tensorPow` and `PresheafOfModules.extPow`: the presheaves of sectionwise
  tensor and exterior powers, with `tensorPowSections` and `extPowSections` the sectionwise
  identifications of their sections.
* `PresheafOfModules.tensorPowGradedAlgebra` and `extPowGradedAlgebra`: those families as
  `ℕ`-graded algebras of presheaves of modules, with `tensorPowGen` and `extPowGen` their
  degree-one generators.
* `SheafOfModules.sectionwiseTensorAlgebra` and `sectionwiseExteriorAlgebra`: the tensor and
  exterior algebras of a sheaf of modules, as sheaves of graded algebras, with
  `sectionwiseTensorAlgebraGen` and `sectionwiseExteriorAlgebraGen` their degree-one generators.

## Main results

* `PresheafOfModules.zeroPresheaf_section_eq_zero` and
  `Stacks.GradedAlgebra.extendFamily_section_eq_zero`: the zero presheaf, and the extended
  family in a negative degree, have no nonzero sections.
* `Stacks.GradedAlgebra.extendMul_app_eq_zero_of_neg_left` and
  `Stacks.GradedAlgebra.extendMul_app_eq_zero_of_neg_right`: the extended multiplication
  vanishes as soon as one of its two degrees is negative.
* `PresheafOfModules.extPowGen_sq_eq_zero`: the degree-one generator of the sectionwise exterior
  algebra squares to zero, and `SheafOfModules.squareZero_sectionwiseExteriorAlgebraGen`: the
  same after sheafification.
* `SheafOfModules.sectionwiseTensorAlgebra_piece_eq_zero_of_neg` and
  `sectionwiseExteriorAlgebra_piece_eq_zero_of_neg`: both algebras are concentrated in
  nonnegative degrees.

## References

* [Stacks Project, Section 17.21](https://stacks.math.columbia.edu/tag/01CF)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
-/

@[expose] public section

open CategoryTheory Opposite PresheafOfModules

universe v u t a w

/-! ### The zero presheaf of modules -/

namespace PresheafOfModules

section Zero

variable {C : Type u} [Category.{v} C] (R : Cᵒᵖ ⥤ RingCat.{t})

/-- The presheaf of abelian groups underlying `PresheafOfModules.zeroPresheaf`: the constant
presheaf at the trivial group. -/
noncomputable def _root_.Stacks.PresheafOfModules.zeroAb : Cᵒᵖ ⥤ AddCommGrpCat.{a} :=
  (Functor.const Cᵒᵖ).obj (AddCommGrpCat.of PUnit.{a + 1})

/-- The trivial `R.obj X`-module structure on the sections of `PresheafOfModules.zeroAb`. -/
noncomputable instance _root_.Stacks.PresheafOfModules.zeroAbModule (X : Cᵒᵖ) : Module (R.obj X) ((Stacks.PresheafOfModules.zeroAb.{v, u, a}).obj X) :=
  inferInstanceAs (Module (R.obj X) PUnit.{a + 1})

/-- The zero presheaf of modules: the constant presheaf at the trivial module. -/
noncomputable def _root_.Stacks.PresheafOfModules.zeroPresheaf : PresheafOfModules.{a} R :=
  PresheafOfModules.ofPresheaf Stacks.PresheafOfModules.zeroAb.{v, u, a} fun {_ _} _ _ _ =>
    Subsingleton.elim (α := PUnit.{a + 1}) _ _

/-- The sections of the zero presheaf of modules form a subsingleton. -/
noncomputable instance _root_.Stacks.PresheafOfModules.zeroPresheafSubsingleton (X : Cᵒᵖ) :
    Subsingleton ((Stacks.PresheafOfModules.zeroPresheaf.{v, u, t, a} R).obj X) :=
  inferInstanceAs (Subsingleton PUnit.{a + 1})

/-- The zero presheaf of modules has no nonzero sections. -/
theorem _root_.Stacks.PresheafOfModules.zeroPresheaf_section_eq_zero (X : Cᵒᵖ) (m : (Stacks.PresheafOfModules.zeroPresheaf.{v, u, t, a} R).obj X) :
    m = 0 := Subsingleton.elim _ _

end Zero

end PresheafOfModules

/-! ### The zero bilinear map -/

namespace Stacks.BilinearMap

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Cᵒᵖ ⥤ RingCat.{t}}

/-- The zero bilinear map of presheaves of modules. -/
def zero {M N P : PresheafOfModules.{a} R} : BilinearMap M N P where
  app _ := 0
  map_smul_left _ _ _ _ := (smul_zero _).symm
  map_smul_right _ _ _ _ := (smul_zero _).symm
  naturality _ _ _ := map_zero _

/-- The zero bilinear map vanishes on every pair of sections. -/
@[simp]
theorem zero_app {M N P : PresheafOfModules.{a} R} (X : Cᵒᵖ) (x : M.obj X) (y : N.obj X) :
    (zero : BilinearMap M N P).app X x y = 0 := rfl

end Stacks.BilinearMap

/-! ### Extending an `ℕ`-graded algebra of presheaves of modules to `ℤ` -/

namespace Stacks.GradedAlgebra

section Extend

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{t}}
  {Q : ℕ → PresheafOfModules.{a} R}

/-- The `ℤ`-indexed family extending an `ℕ`-indexed family of presheaves of modules by the zero
presheaf in negative degrees. -/
noncomputable def extendFamily (Q : ℕ → PresheafOfModules.{a} R) :
    ℤ → PresheafOfModules.{a} R
  | Int.ofNat k => Q k
  | Int.negSucc _ => PresheafOfModules.zeroPresheaf R

/-- In a nonnegative degree `k` the extended family is `Q k`. -/
theorem extendFamily_natCast (k : ℕ) : extendFamily Q (k : ℤ) = Q k := rfl

/-- In a negative degree the extended family has no nonzero sections. -/
theorem extendFamily_section_eq_zero {n : ℤ} (hn : n < 0) (X : Cᵒᵖ)
    (m : (extendFamily Q n).obj X) : m = 0 := by
  match n, hn with
  | Int.negSucc _, _ => exact PresheafOfModules.zeroPresheaf_section_eq_zero R X m

/-- Two sections of propositionally equal presheaves of modules which both vanish are
heterogeneously equal. -/
theorem heq_of_eq_of_subsingleton {M N : PresheafOfModules.{a} R} (h : M = N) {X : Cᵒᵖ}
    {x : M.obj X} {y : N.obj X} (hx : x = 0) (hy : y = 0) : HEq x y := by
  subst h hx hy
  rfl

/-- The multiplication of the extended graded algebra: the given multiplication in nonnegative
degrees, and zero as soon as one of the two degrees is negative. -/
noncomputable def extendMul (A : GradedAlgebra Q) :
    (i j : ℤ) → BilinearMap (extendFamily Q i) (extendFamily Q j) (extendFamily Q (i + j))
  | Int.ofNat a, Int.ofNat b => A.mul a b
  | Int.ofNat _, Int.negSucc _ => BilinearMap.zero
  | Int.negSucc _, _ => BilinearMap.zero

/-- In nonnegative degrees the extended multiplication is the given one. -/
theorem extendMul_app_natCast (A : GradedAlgebra Q) (i j : ℕ) (X : Cᵒᵖ) (x : (Q i).obj X)
    (y : (Q j).obj X) :
    (A.extendMul (i : ℤ) (j : ℤ)).app X x y = (A.mul i j).app X x y := rfl

/-- The extended multiplication vanishes when the first degree is negative. -/
theorem extendMul_app_eq_zero_of_neg_left (A : GradedAlgebra Q) {i : ℤ} (hi : i < 0) (j : ℤ)
    (X : Cᵒᵖ) (x : (extendFamily Q i).obj X) (y : (extendFamily Q j).obj X) :
    (A.extendMul i j).app X x y = 0 := by
  rw [extendFamily_section_eq_zero hi X x, map_zero]
  rfl

/-- The extended multiplication vanishes when the second degree is negative. -/
theorem extendMul_app_eq_zero_of_neg_right (A : GradedAlgebra Q) (i : ℤ) {j : ℤ} (hj : j < 0)
    (X : Cᵒᵖ) (x : (extendFamily Q i).obj X) (y : (extendFamily Q j).obj X) :
    (A.extendMul i j).app X x y = 0 := by
  rw [extendFamily_section_eq_zero hj X y, map_zero]

/-- An `ℕ`-graded algebra of presheaves of modules, extended by zero in negative degrees to a
`ℤ`-graded one. -/
noncomputable def extend (A : GradedAlgebra Q) : GradedAlgebra (extendFamily Q) where
  mul := A.extendMul
  one := A.one
  mul_assoc i j k X x y z := by
    rcases lt_or_ge i 0 with hi | hi
    · exact heq_of_eq_of_subsingleton (congrArg (extendFamily Q) (add_assoc i j k))
        (by rw [A.extendMul_app_eq_zero_of_neg_left hi j X x y, map_zero]; rfl)
        (A.extendMul_app_eq_zero_of_neg_left hi (j + k) X x _)
    rcases lt_or_ge j 0 with hj | hj
    · exact heq_of_eq_of_subsingleton (congrArg (extendFamily Q) (add_assoc i j k))
        (by rw [A.extendMul_app_eq_zero_of_neg_right i hj X x y, map_zero]; rfl)
        (by rw [A.extendMul_app_eq_zero_of_neg_left hj k X y z, map_zero])
    rcases lt_or_ge k 0 with hk | hk
    · exact heq_of_eq_of_subsingleton (congrArg (extendFamily Q) (add_assoc i j k))
        (A.extendMul_app_eq_zero_of_neg_right (i + j) hk X _ z)
        (by rw [A.extendMul_app_eq_zero_of_neg_right j hk X y z, map_zero])
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    obtain ⟨c, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    exact A.mul_assoc a b c X x y z
  one_mul i X x := by
    rcases lt_or_ge i 0 with hi | hi
    · exact heq_of_eq_of_subsingleton (congrArg (extendFamily Q) (zero_add i))
        (A.extendMul_app_eq_zero_of_neg_right 0 hi X _ x)
        (extendFamily_section_eq_zero hi X x)
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    exact A.one_mul a X x
  mul_one i X x := by
    rcases lt_or_ge i 0 with hi | hi
    · exact heq_of_eq_of_subsingleton (congrArg (extendFamily Q) (add_zero i))
        (A.extendMul_app_eq_zero_of_neg_left hi 0 X x _)
        (extendFamily_section_eq_zero hi X x)
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    exact A.mul_one a X x

/-- In nonnegative degrees the multiplication of `Stacks.GradedAlgebra.extend A` is that of
`A`. -/
theorem extend_mul_app_natCast (A : GradedAlgebra Q) (i j : ℕ) (X : Cᵒᵖ) (x : (Q i).obj X)
    (y : (Q j).obj X) :
    ((A.extend).mul (i : ℤ) (j : ℤ)).app X x y = (A.mul i j).app X x y := rfl

/-- The unit of `Stacks.GradedAlgebra.extend A` is that of `A`. -/
theorem extend_one (A : GradedAlgebra Q) : (A.extend).one = A.one := rfl

end Extend

end Stacks.GradedAlgebra

/-! ### The presheaf of sectionwise tensor powers -/

namespace PresheafOfModules

section TensorPow

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}}

/-- The restriction map of the presheaf of sectionwise tensor powers, as an additive map whose
target type is written as a graded piece rather than as a restriction of scalars. -/
noncomputable def _root_.Stacks.PresheafOfModules.tensorPowRestrict (n : ℕ)
    (F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat)) {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    Stacks.TensorAlgebra.gradedPiece ((O ⋙ forget₂ _ RingCat).obj X) n (F.obj X) →+
      Stacks.TensorAlgebra.gradedPiece ((O ⋙ forget₂ _ RingCat).obj Y) n (F.obj Y) :=
  (Stacks.TensorAlgebra.powMapₛₗ n ((O ⋙ forget₂ _ RingCat).map f).hom (F.restrictₛₗ f)).toAddMonoidHom

/-- As an element of the tensor algebra, the restriction of a homogeneous section is its image
under `TensorAlgebra.mapₛₗ` of the restriction map of `F`. -/
@[simp]
theorem _root_.Stacks.PresheafOfModules.tensorPowRestrict_coe (n : ℕ)
    (F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat)) {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (x : Stacks.TensorAlgebra.gradedPiece ((O ⋙ forget₂ _ RingCat).obj X) n (F.obj X)) :
    (Stacks.PresheafOfModules.tensorPowRestrict n F f x : TensorAlgebra ((O ⋙ forget₂ _ RingCat).obj Y) (F.obj Y)) =
      Stacks.TensorAlgebra.mapₛₗ ((O ⋙ forget₂ _ RingCat).map f).hom (F.restrictₛₗ f) x := rfl

/-- The presheaf of abelian groups underlying the presheaf of sectionwise tensor powers. -/
noncomputable def _root_.Stacks.PresheafOfModules.tensorPowAb (n : ℕ)
    (F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat)) : Cᵒᵖ ⥤ AddCommGrpCat.{max w a} where
  obj X := AddCommGrpCat.of
    (Stacks.TensorAlgebra.gradedPiece ((O ⋙ forget₂ _ RingCat).obj X) n (F.obj X))
  map f := AddCommGrpCat.ofHom (Stacks.PresheafOfModules.tensorPowRestrict n F f)
  map_id X := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => Subtype.ext ?_)
    exact Stacks.TensorAlgebra.mapₛₗ_eq_self (F.restrictₛₗ (𝟙 X))
      (fun r => congrArg (fun φ : (O ⋙ forget₂ _ RingCat).obj X ⟶
        (O ⋙ forget₂ _ RingCat).obj X => (ConcreteCategory.hom φ) r)
        ((O ⋙ forget₂ _ RingCat).map_id X))
      (fun m => (Stacks.PresheafOfModules.map_id_apply_ungraded F X m)) x
  map_comp {X _ Z} f g := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => Subtype.ext ?_)
    exact Stacks.TensorAlgebra.mapₛₗ_eq_comp (F.restrictₛₗ f) (F.restrictₛₗ g) (F.restrictₛₗ (f ≫ g))
      (fun r => congrArg (fun φ : (O ⋙ forget₂ _ RingCat).obj X ⟶
        (O ⋙ forget₂ _ RingCat).obj Z => (ConcreteCategory.hom φ) r)
        ((O ⋙ forget₂ _ RingCat).map_comp f g))
      (fun m => F.map_comp_apply f g m) x

/-- The `O(X)`-module structure on the degree-`n` piece of `TensorAlgebra (O X) (F X)`. -/
noncomputable instance _root_.Stacks.PresheafOfModules.tensorPowAbModule (n : ℕ)
    (F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat)) (X : Cᵒᵖ) :
    Module ((O ⋙ forget₂ _ RingCat).obj X) ((Stacks.PresheafOfModules.tensorPowAb n F).obj X) :=
  inferInstanceAs
    (Module ((O ⋙ forget₂ _ RingCat).obj X)
      (Stacks.TensorAlgebra.gradedPiece ((O ⋙ forget₂ _ RingCat).obj X) n (F.obj X)))

/-- The presheaf of sectionwise tensor powers: its sections over `X` are the degree-`n`
homogeneous piece of `TensorAlgebra (O X) (F X)`, and its restriction maps are the degree-`n`
pieces of the base changes of the restriction maps of `F`, in the semilinear sense of
`TensorAlgebra.powMapₛₗ`. -/
noncomputable def _root_.Stacks.PresheafOfModules.tensorPow (n : ℕ)
    (F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat)) :
    PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat) :=
  PresheafOfModules.ofPresheaf (Stacks.PresheafOfModules.tensorPowAb n F) fun {_ _} _ r _ => Subtype.ext
    (Stacks.TensorAlgebra.mapₛₗ_smul _ _ r _)

/-- The sections of `tensorPow n F` over `X` are the degree-`n` piece of the tensor algebra of the
sections of `F` over `X`. -/
noncomputable def _root_.Stacks.PresheafOfModules.tensorPowSections (n : ℕ)
    (F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat)) (X : Cᵒᵖ) :
    (Stacks.PresheafOfModules.tensorPow n F).obj X ≃ₗ[(O ⋙ forget₂ _ RingCat).obj X]
      Stacks.TensorAlgebra.gradedPiece ((O ⋙ forget₂ _ RingCat).obj X) n (F.obj X) :=
  LinearEquiv.refl _ _

/-- The restriction maps of `tensorPow n F` are the base changes of the restriction maps of `F`,
read through the sectionwise identification. -/
theorem _root_.Stacks.PresheafOfModules.tensorPowSections_map (n : ℕ)
    (F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat)) {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (x : (Stacks.PresheafOfModules.tensorPow n F).obj X) :
    (Stacks.PresheafOfModules.tensorPowSections n F Y ((Stacks.PresheafOfModules.tensorPow n F).map f x) :
        TensorAlgebra ((O ⋙ forget₂ _ RingCat).obj Y) (F.obj Y)) =
      Stacks.TensorAlgebra.mapₛₗ ((O ⋙ forget₂ _ RingCat).map f).hom (F.restrictₛₗ f)
        (Stacks.PresheafOfModules.tensorPowSections n F X x) := rfl

end TensorPow

end PresheafOfModules

/-! ### The presheaf of sectionwise exterior powers -/

namespace PresheafOfModules

section ExtPow

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}}

/-- The restriction map of the presheaf of sectionwise exterior powers, as an additive map whose
target type is written as an exterior power rather than as a restriction of scalars. -/
noncomputable def _root_.Stacks.PresheafOfModules.extPowRestrict (n : ℕ)
    (F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat)) {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (⋀[(O ⋙ forget₂ _ RingCat).obj X]^n (F.obj X)) →+
      ⋀[(O ⋙ forget₂ _ RingCat).obj Y]^n (F.obj Y) :=
  (Stacks.ExteriorAlgebra.powMapₛₗ n ((O ⋙ forget₂ _ RingCat).map f).hom
    (F.restrictₛₗ f)).toAddMonoidHom

/-- As an element of the exterior algebra, the restriction of a section of an exterior power is
its image under `ExteriorAlgebra.mapₛₗ` of the restriction map of `F`. -/
@[simp]
theorem _root_.Stacks.PresheafOfModules.extPowRestrict_coe (n : ℕ)
    (F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat)) {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (x : ⋀[(O ⋙ forget₂ _ RingCat).obj X]^n (F.obj X)) :
    (Stacks.PresheafOfModules.extPowRestrict n F f x : ExteriorAlgebra ((O ⋙ forget₂ _ RingCat).obj Y) (F.obj Y)) =
      Stacks.ExteriorAlgebra.mapₛₗ ((O ⋙ forget₂ _ RingCat).map f).hom (F.restrictₛₗ f) x := rfl

/-- The presheaf of abelian groups underlying the presheaf of sectionwise exterior powers. -/
noncomputable def _root_.Stacks.PresheafOfModules.extPowAb (n : ℕ)
    (F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat)) : Cᵒᵖ ⥤ AddCommGrpCat.{max w a} where
  obj X := AddCommGrpCat.of (⋀[(O ⋙ forget₂ _ RingCat).obj X]^n (F.obj X))
  map f := AddCommGrpCat.ofHom (Stacks.PresheafOfModules.extPowRestrict n F f)
  map_id X := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => Subtype.ext ?_)
    exact Stacks.ExteriorAlgebra.mapₛₗ_eq_self (F.restrictₛₗ (𝟙 X))
      (fun r => congrArg (fun φ : (O ⋙ forget₂ _ RingCat).obj X ⟶
        (O ⋙ forget₂ _ RingCat).obj X => (ConcreteCategory.hom φ) r)
        ((O ⋙ forget₂ _ RingCat).map_id X))
      (fun m => (Stacks.PresheafOfModules.map_id_apply_ungraded F X m)) x
  map_comp {X _ Z} f g := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => Subtype.ext ?_)
    exact Stacks.ExteriorAlgebra.mapₛₗ_eq_comp (F.restrictₛₗ f) (F.restrictₛₗ g) (F.restrictₛₗ (f ≫ g))
      (fun r => congrArg (fun φ : (O ⋙ forget₂ _ RingCat).obj X ⟶
        (O ⋙ forget₂ _ RingCat).obj Z => (ConcreteCategory.hom φ) r)
        ((O ⋙ forget₂ _ RingCat).map_comp f g))
      (fun m => F.map_comp_apply f g m) x

/-- The `O(X)`-module structure on `⋀ⁿ_{O(X)}(F(X))`. -/
noncomputable instance _root_.Stacks.PresheafOfModules.extPowAbModule (n : ℕ)
    (F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat)) (X : Cᵒᵖ) :
    Module ((O ⋙ forget₂ _ RingCat).obj X) ((Stacks.PresheafOfModules.extPowAb n F).obj X) :=
  inferInstanceAs
    (Module ((O ⋙ forget₂ _ RingCat).obj X)
      (⋀[(O ⋙ forget₂ _ RingCat).obj X]^n (F.obj X)))

/-- The presheaf of sectionwise exterior powers: its sections over `X` are
`⋀ⁿ_{O(X)}(F(X))`, and its restriction maps are the exterior powers of the restriction maps of
`F`, in the semilinear sense of `ExteriorAlgebra.powMapₛₗ`. -/
noncomputable def _root_.Stacks.PresheafOfModules.extPow (n : ℕ)
    (F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat)) :
    PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat) :=
  PresheafOfModules.ofPresheaf (Stacks.PresheafOfModules.extPowAb n F) fun {_ _} _ r _ => Subtype.ext
    (Stacks.ExteriorAlgebra.mapₛₗ_smul _ _ r _)

/-- The sections of `extPow n F` over `X` are the `n`-th
exterior power of the sections of `F` over `X`. -/
noncomputable def _root_.Stacks.PresheafOfModules.extPowSections (n : ℕ)
    (F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat)) (X : Cᵒᵖ) :
    (Stacks.PresheafOfModules.extPow n F).obj X ≃ₗ[(O ⋙ forget₂ _ RingCat).obj X]
      ⋀[(O ⋙ forget₂ _ RingCat).obj X]^n (F.obj X) :=
  LinearEquiv.refl _ _

/-- The restriction maps of `extPow n F` are the base changes of the restriction maps of `F`,
read through the sectionwise identification. -/
theorem _root_.Stacks.PresheafOfModules.extPowSections_map (n : ℕ)
    (F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat)) {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (x : (Stacks.PresheafOfModules.extPow n F).obj X) :
    (Stacks.PresheafOfModules.extPowSections n F Y ((Stacks.PresheafOfModules.extPow n F).map f x) :
        ExteriorAlgebra ((O ⋙ forget₂ _ RingCat).obj Y) (F.obj Y)) =
      Stacks.ExteriorAlgebra.mapₛₗ ((O ⋙ forget₂ _ RingCat).map f).hom (F.restrictₛₗ f)
        (Stacks.PresheafOfModules.extPowSections n F X x) := rfl

end ExtPow

end PresheafOfModules

/-! ### The sectionwise tensor algebra as a graded algebra of presheaves of modules -/

namespace PresheafOfModules

section TensorPowAlgebra

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}}
  (F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat))

/-- The multiplication of the sectionwise tensor algebra on sections over `X`: the product in
`TensorAlgebra (O X) (F X)` of homogeneous elements of degrees `i` and `j`. -/
noncomputable def _root_.Stacks.PresheafOfModules.tensorPowMulSections (i j : ℕ) (X : Cᵒᵖ) :
    Stacks.TensorAlgebra.gradedPiece ((O ⋙ forget₂ _ RingCat).obj X) i (F.obj X) →+
      Stacks.TensorAlgebra.gradedPiece ((O ⋙ forget₂ _ RingCat).obj X) j (F.obj X) →+
        Stacks.TensorAlgebra.gradedPiece ((O ⋙ forget₂ _ RingCat).obj X) (i + j) (F.obj X) where
  toFun x :=
    { toFun := fun y => ⟨(x : TensorAlgebra _ _) * (y : TensorAlgebra _ _),
        Stacks.TensorAlgebra.mul_mem_gradedPiece x.property y.property⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun y y' => Subtype.ext (by simp [mul_add]) }
  map_zero' := AddMonoidHom.ext fun y => Subtype.ext (by simp)
  map_add' x x' := AddMonoidHom.ext fun y => Subtype.ext (by simp [add_mul])

/-- As an element of the tensor algebra, the product of two homogeneous sections is their product
in `TensorAlgebra (O X) (F X)`. -/
@[simp]
theorem _root_.Stacks.PresheafOfModules.tensorPowMulSections_coe (i j : ℕ) (X : Cᵒᵖ)
    (x : Stacks.TensorAlgebra.gradedPiece ((O ⋙ forget₂ _ RingCat).obj X) i (F.obj X))
    (y : Stacks.TensorAlgebra.gradedPiece ((O ⋙ forget₂ _ RingCat).obj X) j (F.obj X)) :
    (Stacks.PresheafOfModules.tensorPowMulSections F i j X x y :
      TensorAlgebra ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X)) = x * y := rfl

/-- The multiplication of the sectionwise tensor algebra. -/
noncomputable def _root_.Stacks.PresheafOfModules.tensorPowMul (i j : ℕ) :
    Stacks.BilinearMap (Stacks.PresheafOfModules.tensorPow i F) (Stacks.PresheafOfModules.tensorPow j F) (Stacks.PresheafOfModules.tensorPow (i + j) F) where
  app X := Stacks.PresheafOfModules.tensorPowMulSections F i j X
  map_smul_left _ _ _ _ := Subtype.ext (smul_mul_assoc _ _ _)
  map_smul_right _ _ _ _ := Subtype.ext (mul_smul_comm _ _ _)
  naturality _ _ _ := Subtype.ext (map_mul _ _ _)

/-- The unit of the sectionwise tensor algebra: the global section given by the unit of
`TensorAlgebra (O X) (F X)` over every `X`. -/
noncomputable def _root_.Stacks.PresheafOfModules.tensorPowOne : (Stacks.PresheafOfModules.tensorPow 0 F).sections :=
  PresheafOfModules.sectionsMk
    (fun X => (⟨1, Stacks.TensorAlgebra.one_mem_gradedPiece⟩ :
      Stacks.TensorAlgebra.gradedPiece ((O ⋙ forget₂ _ RingCat).obj X) 0 (F.obj X)))
    fun {_ _} _ => Subtype.ext (map_one _)

/-- Two homogeneous sections of the sectionwise tensor algebra whose degrees are propositionally
equal and which are the same element of the tensor algebra are heterogeneously equal. -/
theorem _root_.Stacks.PresheafOfModules.heq_tensorPow {m n : ℕ} (hmn : m = n) {X : Cᵒᵖ}
    {x : (Stacks.PresheafOfModules.tensorPow m F).obj X} {y : (Stacks.PresheafOfModules.tensorPow n F).obj X}
    (h : (Stacks.PresheafOfModules.tensorPowSections m F X x : TensorAlgebra ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X)) =
      (Stacks.PresheafOfModules.tensorPowSections n F X y : TensorAlgebra ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X))) :
    HEq x y := by
  subst hmn
  exact heq_of_eq (Subtype.ext h)

/-- The sectionwise tensor algebra of a presheaf of modules, as an `ℕ`-graded algebra of
presheaves of modules on the family of sectionwise tensor powers. -/
noncomputable def _root_.Stacks.PresheafOfModules.tensorPowGradedAlgebra :
    Stacks.GradedAlgebra (fun n : ℕ => Stacks.PresheafOfModules.tensorPow n F) where
  mul := Stacks.PresheafOfModules.tensorPowMul F
  one := Stacks.PresheafOfModules.tensorPowOne F
  mul_assoc i j k _ _ _ _ := Stacks.PresheafOfModules.heq_tensorPow F (Nat.add_assoc i j k) (mul_assoc _ _ _)
  one_mul i _ _ := Stacks.PresheafOfModules.heq_tensorPow F (Nat.zero_add i) (one_mul _)
  mul_one i _ _ := Stacks.PresheafOfModules.heq_tensorPow F (Nat.add_zero i) (mul_one _)

/-- The degree-one generator of the sectionwise tensor algebra: `m ↦ TensorAlgebra.ι m`. -/
noncomputable def _root_.Stacks.PresheafOfModules.tensorPowGen : F ⟶ Stacks.PresheafOfModules.tensorPow 1 F where
  app X := ModuleCat.ofHom
    { toFun := fun m => (⟨TensorAlgebra.ι _ m, Stacks.TensorAlgebra.ι_mem_gradedPiece m⟩ :
        Stacks.TensorAlgebra.gradedPiece ((O ⋙ forget₂ _ RingCat).obj X) 1 (F.obj X))
      map_add' := fun m m' => Subtype.ext (map_add _ m m')
      map_smul' := fun r m => Subtype.ext (map_smul _ r m) }
  naturality f := ModuleCat.hom_ext (LinearMap.ext fun m => Subtype.ext
    (Stacks.TensorAlgebra.mapₛₗ_ι ((O ⋙ forget₂ _ RingCat).map f).hom (F.restrictₛₗ f) m).symm)

/-- The degree-one generator of the sectionwise tensor algebra sends a section `m` to
`TensorAlgebra.ι m`. -/
@[simp]
theorem _root_.Stacks.PresheafOfModules.tensorPowGen_coe (X : Cᵒᵖ) (m : F.obj X) :
    (Stacks.PresheafOfModules.tensorPowSections 1 F X (PresheafOfModules.Hom.app (Stacks.PresheafOfModules.tensorPowGen F) X m) :
      TensorAlgebra ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X)) = TensorAlgebra.ι _ m := rfl

end TensorPowAlgebra

end PresheafOfModules

/-! ### The sectionwise exterior algebra as a graded algebra of presheaves of modules -/

namespace PresheafOfModules

section ExtPowAlgebra

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}}
  (F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat))

/-- The multiplication of the sectionwise exterior algebra on sections over `X`: the wedge product
`exteriorPower.wedgeMul` of `ExteriorAlgebra (O X) (F X)`, as a biadditive map. -/
noncomputable def _root_.Stacks.PresheafOfModules.extPowMulSections (i j : ℕ) (X : Cᵒᵖ) :
    (⋀[(O ⋙ forget₂ _ RingCat).obj X]^i (F.obj X)) →+
      (⋀[(O ⋙ forget₂ _ RingCat).obj X]^j (F.obj X)) →+
        ⋀[(O ⋙ forget₂ _ RingCat).obj X]^(i + j) (F.obj X) :=
  AddMonoidHom.mk' (fun x => (Stacks.exteriorPower.wedgeMul i j x).toAddMonoidHom)
    (fun x x' => AddMonoidHom.ext fun y => Subtype.ext (by simp))

/-- As an element of the exterior algebra, the product of two sections of exterior powers is their
product in `ExteriorAlgebra (O X) (F X)`. -/
@[simp]
theorem _root_.Stacks.PresheafOfModules.extPowMulSections_coe (i j : ℕ) (X : Cᵒᵖ)
    (x : ⋀[(O ⋙ forget₂ _ RingCat).obj X]^i (F.obj X))
    (y : ⋀[(O ⋙ forget₂ _ RingCat).obj X]^j (F.obj X)) :
    (Stacks.PresheafOfModules.extPowMulSections F i j X x y :
      ExteriorAlgebra ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X)) = x * y := rfl

/-- `PresheafOfModules.extPowMulSections` with its type spelled at the sections of `extPow`. -/
noncomputable def _root_.Stacks.PresheafOfModules.extPowMulApp (i j : ℕ) (X : Cᵒᵖ) :
    (Stacks.PresheafOfModules.extPow i F).obj X →+ (Stacks.PresheafOfModules.extPow j F).obj X →+ (Stacks.PresheafOfModules.extPow (i + j) F).obj X :=
  Stacks.PresheafOfModules.extPowMulSections F i j X

/-- The multiplication of the sectionwise exterior algebra. -/
noncomputable def _root_.Stacks.PresheafOfModules.extPowMul (i j : ℕ) :
    Stacks.BilinearMap (Stacks.PresheafOfModules.extPow i F) (Stacks.PresheafOfModules.extPow j F) (Stacks.PresheafOfModules.extPow (i + j) F) :=
  { app := Stacks.PresheafOfModules.extPowMulApp F i j
    map_smul_left := fun _ _ _ _ => Subtype.ext (smul_mul_assoc _ _ _)
    map_smul_right := fun _ _ _ _ => Subtype.ext (mul_smul_comm _ _ _)
    naturality := fun _ _ _ => Subtype.ext (map_mul _ _ _) }

/-- The unit of `ExteriorAlgebra (O X) (F X)`, as a section of `extPow 0 F` over `X`. -/
noncomputable def _root_.Stacks.PresheafOfModules.extPowOneSection (X : Cᵒᵖ) : (Stacks.PresheafOfModules.extPow 0 F).obj X :=
  (⟨1, Stacks.ExteriorAlgebra.one_mem_exteriorPower⟩ :
    ⋀[(O ⋙ forget₂ _ RingCat).obj X]^0 (F.obj X))

/-- The unit of the sectionwise exterior algebra: the global section given by the unit of
`ExteriorAlgebra (O X) (F X)` over every `X`. -/
noncomputable def _root_.Stacks.PresheafOfModules.extPowOne : (Stacks.PresheafOfModules.extPow 0 F).sections :=
  PresheafOfModules.sectionsMk (Stacks.PresheafOfModules.extPowOneSection F) fun {_ _} _ => Subtype.ext (map_one _)

/-- Two sections of the sectionwise exterior powers whose degrees are propositionally equal and
which are the same element of the exterior algebra are heterogeneously equal. -/
theorem _root_.Stacks.PresheafOfModules.heq_extPow {m n : ℕ} (hmn : m = n) {X : Cᵒᵖ}
    {x : (Stacks.PresheafOfModules.extPow m F).obj X} {y : (Stacks.PresheafOfModules.extPow n F).obj X}
    (h : (Stacks.PresheafOfModules.extPowSections m F X x : ExteriorAlgebra ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X)) =
      (Stacks.PresheafOfModules.extPowSections n F X y : ExteriorAlgebra ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X))) :
    HEq x y := by
  subst hmn
  exact heq_of_eq (Subtype.ext h)

/-- The sectionwise exterior algebra of a presheaf of modules, as an `ℕ`-graded algebra of
presheaves of modules on the family of sectionwise exterior powers. -/
noncomputable def _root_.Stacks.PresheafOfModules.extPowGradedAlgebra : Stacks.GradedAlgebra (fun n : ℕ => Stacks.PresheafOfModules.extPow n F) :=
  { mul := Stacks.PresheafOfModules.extPowMul F
    one := Stacks.PresheafOfModules.extPowOne F
    mul_assoc := fun i j k _ _ _ _ => Stacks.PresheafOfModules.heq_extPow F (Nat.add_assoc i j k) (mul_assoc _ _ _)
    one_mul := fun i _ _ => Stacks.PresheafOfModules.heq_extPow F (Nat.zero_add i) (one_mul _)
    mul_one := fun i _ _ => Stacks.PresheafOfModules.heq_extPow F (Nat.add_zero i) (mul_one _) }

/-- `ExteriorAlgebra.ι` with its codomain spelled at the sections of `extPow 1 F`. -/
noncomputable def _root_.Stacks.PresheafOfModules.extPowGenApp (X : Cᵒᵖ) :
    F.obj X →ₗ[(O ⋙ forget₂ _ RingCat).obj X] (Stacks.PresheafOfModules.extPow 1 F).obj X :=
  (ExteriorAlgebra.ι ((O ⋙ forget₂ _ RingCat).obj X)).codRestrict
    (⋀[(O ⋙ forget₂ _ RingCat).obj X]^1 (F.obj X))
    (fun m => Stacks.ExteriorAlgebra.ι_mem_exteriorPower m)

/-- The degree-one generator of the sectionwise exterior algebra: `m ↦ ExteriorAlgebra.ι m`. -/
noncomputable def _root_.Stacks.PresheafOfModules.extPowGen : F ⟶ Stacks.PresheafOfModules.extPow 1 F where
  app X := ModuleCat.ofHom (Stacks.PresheafOfModules.extPowGenApp F X)
  naturality f := ModuleCat.hom_ext (LinearMap.ext fun m => Subtype.ext
    (Stacks.ExteriorAlgebra.mapₛₗ_ι ((O ⋙ forget₂ _ RingCat).map f).hom (F.restrictₛₗ f) m).symm)

/-- The degree-one generator of the sectionwise exterior algebra sends a section `m` to
`ExteriorAlgebra.ι m`. -/
@[simp]
theorem _root_.Stacks.PresheafOfModules.extPowGen_coe (X : Cᵒᵖ) (m : F.obj X) :
    (Stacks.PresheafOfModules.extPowSections 1 F X (PresheafOfModules.Hom.app (Stacks.PresheafOfModules.extPowGen F) X m) :
      ExteriorAlgebra ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X)) =
      ExteriorAlgebra.ι _ m := rfl

/-- The degree-one generator of the sectionwise exterior algebra squares to zero. -/
theorem _root_.Stacks.PresheafOfModules.extPowGen_sq_eq_zero (X : Cᵒᵖ) (x : F.obj X) :
    ((Stacks.PresheafOfModules.extPowGradedAlgebra F).mul 1 1).app X
        (PresheafOfModules.Hom.app (Stacks.PresheafOfModules.extPowGen F) X x)
        (PresheafOfModules.Hom.app (Stacks.PresheafOfModules.extPowGen F) X x) = 0 :=
  Subtype.ext (ExteriorAlgebra.ι_sq_zero (R := (O ⋙ forget₂ _ RingCat).obj X) x)

end ExtPowAlgebra

end PresheafOfModules

/-! ### The sheafified sectionwise tensor and exterior algebras -/

namespace SheafOfModules

section Sheafify

open CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {O : Cᵒᵖ ⥤ CommRingCat.{w}} {Osharp : Sheaf J CommRingCat.{w}} (a : O ⟶ Osharp.obj)
  [Presheaf.IsLocallyInjective J (Stacks.CategoryTheory.Sheaf.toRingCatMap J a)]
  [Presheaf.IsLocallySurjective J (Stacks.CategoryTheory.Sheaf.toRingCatMap J a)]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  (F : PresheafOfModules.{w} (O ⋙ forget₂ CommRingCat RingCat))

/-- The tensor algebra of a sheaf of modules, as a sheaf of graded algebras: the degreewise
sheafification of the sectionwise tensor algebra of `F`, extended by zero into negative
degrees. -/
noncomputable def _root_.Stacks.SheafOfModules.sectionwiseTensorAlgebra : Stacks.SheafOfModules.GradedAlgebra.{w, w} (Stacks.CategoryTheory.Sheaf.toRingCat J Osharp) :=
  (Stacks.PresheafOfModules.tensorPowGradedAlgebra F).extend.sheafify (Stacks.CategoryTheory.Sheaf.toRingCatMap J a)

/-- The degree-one generator of `SheafOfModules.sectionwiseTensorAlgebra`: the sheafification of
`PresheafOfModules.tensorPowGen`. -/
noncomputable def _root_.Stacks.SheafOfModules.sectionwiseTensorAlgebraGen :
    (Stacks.PresheafOfModules.moduleSheafification J a).obj F ⟶
      (Stacks.SheafOfModules.sectionwiseTensorAlgebra J a F).piece 1 :=
  (Stacks.PresheafOfModules.tensorPowGradedAlgebra F).extend.sheafifyGen (Stacks.CategoryTheory.Sheaf.toRingCatMap J a)
    (Stacks.PresheafOfModules.tensorPowGen F)

/-- `SheafOfModules.sectionwiseTensorAlgebra` is concentrated in nonnegative degrees. -/
theorem _root_.Stacks.SheafOfModules.sectionwiseTensorAlgebra_piece_eq_zero_of_neg {n : ℤ} (hn : n < 0) (X : Cᵒᵖ)
    (x : ((Stacks.SheafOfModules.sectionwiseTensorAlgebra J a F).piece n).val.obj X) : x = 0 :=
  (Stacks.PresheafOfModules.tensorPowGradedAlgebra F).extend.sheafify_piece_eq_zero
    (Stacks.CategoryTheory.Sheaf.toRingCatMap J a) n (fun Y m => Stacks.GradedAlgebra.extendFamily_section_eq_zero hn Y m) X x

/-- The exterior algebra of a sheaf of modules, as a sheaf of graded algebras: the degreewise
sheafification of the sectionwise exterior algebra of `F`, extended by zero into negative
degrees. -/
noncomputable def _root_.Stacks.SheafOfModules.sectionwiseExteriorAlgebra : Stacks.SheafOfModules.GradedAlgebra.{w, w} (Stacks.CategoryTheory.Sheaf.toRingCat J Osharp) :=
  (Stacks.PresheafOfModules.extPowGradedAlgebra F).extend.sheafify (Stacks.CategoryTheory.Sheaf.toRingCatMap J a)

/-- The degree-one generator of `SheafOfModules.sectionwiseExteriorAlgebra`. -/
noncomputable def _root_.Stacks.SheafOfModules.sectionwiseExteriorAlgebraGen :
    (Stacks.PresheafOfModules.moduleSheafification J a).obj F ⟶
      (Stacks.SheafOfModules.sectionwiseExteriorAlgebra J a F).piece 1 :=
  (Stacks.PresheafOfModules.extPowGradedAlgebra F).extend.sheafifyGen (Stacks.CategoryTheory.Sheaf.toRingCatMap J a)
    (Stacks.PresheafOfModules.extPowGen F)

/-- The degree-one generator of `SheafOfModules.sectionwiseExteriorAlgebra` squares to zero. -/
theorem _root_.Stacks.SheafOfModules.squareZero_sectionwiseExteriorAlgebraGen :
    Stacks.SheafOfModules.GradedAlgebra.SquareZero (Stacks.SheafOfModules.sectionwiseExteriorAlgebraGen J a F) :=
  (Stacks.PresheafOfModules.extPowGradedAlgebra F).extend.squareZero_sheafifyGen (Stacks.CategoryTheory.Sheaf.toRingCatMap J a)
    (Stacks.PresheafOfModules.extPowGen F) (fun X x => Stacks.PresheafOfModules.extPowGen_sq_eq_zero F X x)

/-- `SheafOfModules.sectionwiseExteriorAlgebra` is concentrated in nonnegative degrees. -/
theorem _root_.Stacks.SheafOfModules.sectionwiseExteriorAlgebra_piece_eq_zero_of_neg {n : ℤ} (hn : n < 0) (X : Cᵒᵖ)
    (x : ((Stacks.SheafOfModules.sectionwiseExteriorAlgebra J a F).piece n).val.obj X) : x = 0 :=
  (Stacks.PresheafOfModules.extPowGradedAlgebra F).extend.sheafify_piece_eq_zero
    (Stacks.CategoryTheory.Sheaf.toRingCatMap J a) n (fun Y m => Stacks.GradedAlgebra.extendFamily_section_eq_zero hn Y m) X x

end Sheafify

end SheafOfModules
