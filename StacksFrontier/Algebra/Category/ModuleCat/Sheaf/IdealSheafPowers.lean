module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.RingTheory.Ideal.Operations
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GradedDegreeColimits
public import StacksCore.Tactic.StacksAttribute

/-!
# Powers of a sheaf of ideals and the associated graded algebra

Let `R` be a sheaf of rings on a site and let `𝓘 ⊆ R` be a sheaf submodule of the free rank-one
module, that is, a sheaf of ideals.  Its `n`-th power `𝓘ⁿ` is the sheaf of ideals whose sections
over an object are the sections lying, locally on a covering sieve, in the `n`-th power of the
ideal of sections.  The powers decrease, the zeroth is everything, the first is `𝓘`, and they
multiply: `𝓘ⁿ · 𝓘ᵐ ⊆ 𝓘ⁿ⁺ᵐ`.

Extending the family by the zero sheaf of ideals in negative degrees makes `⨁_n 𝓘ⁿ` a sheaf of
`ℤ`-graded `R`-algebras, concentrated in nonnegative degrees, whose multiplication is the
multiplication of sections of `R`.

## Main definitions

* `SheafOfModules.zeroIdealSheaf`: the zero sheaf of ideals.
* `SheafOfModules.idealSheafPow`: the `n`-th power of a sheaf of ideals, for `n : ℕ`.
* `SheafOfModules.idealSheafZPow`: the same family extended by zero in negative degrees.
* `SheafOfModules.reesGradedAlgebra`: the sheaf of graded algebras `⨁_{n ≥ 0} 𝓘ⁿ`.

## Main results

* `SheafOfModules.mem_idealSheafPow_of_mem_pow`: a section of the `n`-th power of the ideal of
  sections is a section of the `n`-th power of the sheaf of ideals.
* `SheafOfModules.mem_idealSheafPow_zero`, `SheafOfModules.idealSheafPow_one` and
  `SheafOfModules.idealSheafPow_antitone`: the zeroth power is everything, the first power is
  `𝓘` itself, and the powers decrease.
* `SheafOfModules.mul_mem_idealSheafPow_add` and
  `SheafOfModules.mul_mem_idealSheafZPow_add`: products of local sections add degrees.
* `SheafOfModules.idealSheafZPow_of_neg`: in negative degrees the extended family is the zero
  sheaf of ideals, so the graded algebra is concentrated in nonnegative degrees.

## Implementation notes

The power is defined by its membership sieve rather than as an infimum of sheaf submodules.
Membership of `x` in `𝓘ⁿ` over `X` is covering of the sieve of all `f : W ⟶ X` whose restriction
of `x` lies in `𝓘(W)ⁿ`; that this is a sieve is the fact that a restriction map is a ring
homomorphism and therefore carries `𝓘(W)ⁿ` into `𝓘(W')ⁿ`.  Defining the power this way makes all
four properties above local statements about the ideals of sections, which the infimum
description does not: with the infimum, multiplicativity of the family is a statement about an
arbitrary sheaf submodule containing the sectionwise powers and has no sectionwise proof.

Every statement below is phrased with the sections of the structure sheaf in the ring
`ToType (R.obj.obj X)` and with the ideals of sections as `Ideal (ToType (R.obj.obj X))`,
through `SheafOfModules.idealAt`, rather than with the sections of the free rank-one module;
the two agree, but only the first carries the ring structure that the powers and their products
are stated in.  The fields of the sheaf submodules built below are therefore always filled by a
previously stated lemma rather than proved in place.

Commutativity of the sections of `R` is carried as the hypothesis `hcomm` rather than by taking
`R` to be a sheaf of commutative rings, because `SheafOfModules` is indexed by a `RingCat`-valued
sheaf.  It is used exactly twice: for the right-hand scalar law of the multiplication, and for
the degree-zero case of `mul_mem_idealAt_pow_add`, where the second factor is an arbitrary
section of `R` and the first has to be absorbed by a left ideal.  Both are instances of the
observation recorded in the implementation notes of
`StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GradedDegreeColimits`: the two scalar laws of
a bilinear map of sheaves of modules already force the commutators of `R` to act trivially, so
the notion is faithful exactly in the commutative case.

The zero sheaf of ideals is constructed explicitly rather than taken to be the bottom element of
the lattice of sheaf submodules: that element is an infimum, and identifying its sections with
`0` is the same separatedness argument with the construction in the way.

## References

* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
-/

@[expose] public section

open CategoryTheory Opposite

universe t v u

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}

/-! ### Sheaves of ideals through their ideals of sections -/

section Generalities

/-- The ideal of sections of a sheaf of ideals over an object of the site. -/
abbrev _root_.Stacks.SheafOfModules.idealAt (I : (unit R).Submodule) (X : Cᵒᵖ) : Ideal (ToType (R.obj.obj X)) := I.obj X

/-- Two sheaf submodules of the structure sheaf with the same ideals of sections agree. -/
theorem _root_.Stacks.SheafOfModules.idealSheaf_ext {I K : (unit R).Submodule} (h : ∀ X : Cᵒᵖ, Stacks.SheafOfModules.idealAt I X = Stacks.SheafOfModules.idealAt K X) :
    I = K :=
  SheafOfModules.Submodule.ext (PresheafOfModules.Submodule.ext h)

/-- A sheaf submodule of the structure sheaf is contained in another as soon as this holds on
the ideals of sections. -/
theorem _root_.Stacks.SheafOfModules.idealSheaf_le {I K : (unit R).Submodule} (h : ∀ X : Cᵒᵖ, Stacks.SheafOfModules.idealAt I X ≤ Stacks.SheafOfModules.idealAt K X) :
    I ≤ K := h

/-- Restriction of sections along a composite is the composite of the restrictions. -/
theorem _root_.Stacks.SheafOfModules.structureMap_comp_apply {X Y Z : Cᵒᵖ} (g : X ⟶ Y) (h : Y ⟶ Z)
    (x : ToType (R.obj.obj X)) :
    (R.obj.map (g ≫ h)).hom x = (R.obj.map h).hom ((R.obj.map g).hom x) := by
  rw [R.obj.map_comp]
  rfl

/-- Restriction of sections carries the ideal of sections of a sheaf of ideals into the ideal of
sections over the smaller object. -/
theorem _root_.Stacks.SheafOfModules.map_mem_idealAt {I : (unit R).Submodule} {X Y : Cᵒᵖ} (g : X ⟶ Y)
    {x : ToType (R.obj.obj X)} (hx : x ∈ Stacks.SheafOfModules.idealAt I X) :
    (R.obj.map g).hom x ∈ Stacks.SheafOfModules.idealAt I Y :=
  I.map_mem g hx

/-- **Membership in a sheaf of ideals is local.** -/
theorem _root_.Stacks.SheafOfModules.mem_idealAt_of_sieve (I : (unit R).Submodule) {X : Cᵒᵖ} (s : ToType (R.obj.obj X))
    (T : Sieve X.unop) (hT : T ∈ J X.unop)
    (h : ∀ ⦃W : C⦄ (f : W ⟶ X.unop), T f → (R.obj.map f.op).hom s ∈ Stacks.SheafOfModules.idealAt I (op W)) :
    s ∈ Stacks.SheafOfModules.idealAt I X :=
  I.isSheaf s (J.superset_covering (fun _ f hf => h f hf) hT)

/-- **A section of the structure sheaf which vanishes locally vanishes.** -/
theorem _root_.Stacks.Root.SheafOfModules.eq_zero_of_locally_zero {X : Cᵒᵖ} (s : ToType (R.obj.obj X))
    (T : Sieve X.unop) (hT : T ∈ J X.unop)
    (h : ∀ ⦃W : C⦄ (f : W ⟶ X.unop), T f → (R.obj.map f.op).hom s = 0) : s = 0 :=
  (unit R).isSheaf.isSeparated X.unop T hT s 0 (fun _ f hf => by
    rw [show ((unit R).val.presheaf.map f.op) s = (R.obj.map f.op).hom s from rfl, h f hf,
      show ((unit R).val.presheaf.map f.op) 0 = (R.obj.map f.op).hom 0 from rfl, map_zero])

/-- A section of the zero ideal of sections is zero. -/
theorem _root_.Stacks.SheafOfModules.eq_zero_of_mem_bot {X : Cᵒᵖ} {s : ToType (R.obj.obj X)}
    (hs : s ∈ (⊥ : Ideal (ToType (R.obj.obj X)))) : s = 0 :=
  Submodule.mem_bot _ |>.mp hs

/-- The zero ideal of sections is stable under restriction. -/
theorem _root_.Stacks.SheafOfModules.map_mem_bot {X Y : Cᵒᵖ} (g : X ⟶ Y) {x : ToType (R.obj.obj X)}
    (hx : x ∈ (⊥ : Ideal (ToType (R.obj.obj X)))) :
    (R.obj.map g).hom x ∈ (⊥ : Ideal (ToType (R.obj.obj Y))) := by
  rw [Stacks.SheafOfModules.eq_zero_of_mem_bot hx, map_zero]
  exact zero_mem _

/-- Membership in the zero ideal of sections is local. -/
theorem _root_.Stacks.SheafOfModules.mem_bot_of_sieve {X : Cᵒᵖ} (s : ToType (R.obj.obj X)) (T : Sieve X.unop)
    (hT : T ∈ J X.unop)
    (h : ∀ ⦃W : C⦄ (f : W ⟶ X.unop), T f →
      (R.obj.map f.op).hom s ∈ (⊥ : Ideal (ToType (R.obj.obj (op W))))) :
    s ∈ (⊥ : Ideal (ToType (R.obj.obj X))) :=
  (Submodule.mem_bot _).2 (Stacks.Root.SheafOfModules.eq_zero_of_locally_zero s T hT fun _ f hf => Stacks.SheafOfModules.eq_zero_of_mem_bot (h f hf))

/-- **The zero sheaf of ideals.**  Its ideal of sections over every object is zero. -/
def _root_.Stacks.SheafOfModules.zeroIdealSheaf : (unit R).Submodule where
  obj X := (⊥ : Ideal (ToType (R.obj.obj X)))
  map {_ _} g {_} hx := Stacks.SheafOfModules.map_mem_bot g hx
  isSheaf {_} s hs := Stacks.SheafOfModules.mem_bot_of_sieve s _ hs (fun _ _f hf => hf)

/-- The ideal of sections of the zero sheaf of ideals over every object is zero. -/
theorem _root_.Stacks.SheafOfModules.idealAt_zeroIdealSheaf (X : Cᵒᵖ) :
    Stacks.SheafOfModules.idealAt (Stacks.SheafOfModules.zeroIdealSheaf (R := R)) X = ⊥ :=
  rfl

end Generalities

/-! ### Powers of the ideals of sections -/

section Sections

variable {I : (unit R).Submodule}

/-- Every section lies in the zeroth power of the ideal of sections. -/
private theorem _root_.Stacks.SheafOfModules.mem_idealAt_pow_zero {I : (unit R).Submodule} {X : Cᵒᵖ}
    (x : ToType (R.obj.obj X)) : x ∈ Stacks.SheafOfModules.idealAt I X ^ 0 := by
  rw [Submodule.pow_zero, Ideal.one_eq_top]
  exact Submodule.mem_top

/-- **Restriction of sections respects the powers of the ideal of sections**: it carries
`𝓘(X)ⁿ` into `𝓘(Y)ⁿ`. -/
theorem _root_.Stacks.SheafOfModules.map_mem_idealAt_pow {X Y : Cᵒᵖ} (g : X ⟶ Y) (n : ℕ) {x : ToType (R.obj.obj X)}
    (hx : x ∈ Stacks.SheafOfModules.idealAt I X ^ n) : (R.obj.map g).hom x ∈ Stacks.SheafOfModules.idealAt I Y ^ n := by
  induction n generalizing x with
  | zero => exact Stacks.SheafOfModules.mem_idealAt_pow_zero _
  | succ n ih =>
    rw [Submodule.pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun y z hy hz => ?_)
    · rw [map_mul, Submodule.pow_succ]
      exact Submodule.mul_mem_mul (ih ha) (Stacks.SheafOfModules.map_mem_idealAt g hb)
    · rw [map_add]
      exact add_mem hy hz

/-- **The product of a section of `𝓘ⁿ` and a section of `𝓘ᵐ` lies in `𝓘ⁿ⁺ᵐ`**, at the level of
the ideals of sections, provided the sections of `R` commute. -/
theorem _root_.Stacks.SheafOfModules.mul_mem_idealAt_pow_add
    (hcomm : ∀ (X : Cᵒᵖ) (a b : ToType (R.obj.obj X)), a * b = b * a)
    {X : Cᵒᵖ} (n m : ℕ) {x y : ToType (R.obj.obj X)}
    (hx : x ∈ Stacks.SheafOfModules.idealAt I X ^ n) (hy : y ∈ Stacks.SheafOfModules.idealAt I X ^ m) :
    x * y ∈ Stacks.SheafOfModules.idealAt I X ^ (n + m) := by
  obtain rfl | hm := Nat.eq_zero_or_pos m
  · rw [Nat.add_zero, hcomm X x y, ← smul_eq_mul]
    exact Submodule.smul_mem _ y hx
  · rw [Submodule.pow_add _ (Nat.pos_iff_ne_zero.mp hm)]
    exact Submodule.mul_mem_mul hx hy

end Sections

/-! ### Powers of a sheaf of ideals -/

section Powers

variable (I : (unit R).Submodule)

/-- The sieve of objects over which a local section of the structure sheaf restricts into the
`n`-th power of the ideal of sections of a sheaf of ideals. -/
def _root_.Stacks.SheafOfModules.powSieve (n : ℕ) {X : Cᵒᵖ} (x : ToType (R.obj.obj X)) : Sieve X.unop where
  arrows W f := (R.obj.map f.op).hom x ∈ Stacks.SheafOfModules.idealAt I (op W) ^ n
  downward_closed := by
    intro W W' f hf g
    have h : ((g ≫ f).op : X ⟶ op W') = f.op ≫ g.op := rfl
    change (R.obj.map ((g ≫ f).op)).hom x ∈ _
    rw [h, Stacks.SheafOfModules.structureMap_comp_apply]
    exact Stacks.SheafOfModules.map_mem_idealAt_pow g.op n hf

/-- An arrow `f : W ⟶ X` lies in the membership sieve of `x` for the `n`-th power exactly when the
restriction of `x` along `f` lies in `𝓘(W)ⁿ`. -/
theorem _root_.Stacks.SheafOfModules.mem_powSieve_iff (n : ℕ) {X : Cᵒᵖ} (x : ToType (R.obj.obj X)) {W : C} (f : W ⟶ X.unop) :
    Stacks.SheafOfModules.powSieve I n x f ↔ (R.obj.map f.op).hom x ∈ Stacks.SheafOfModules.idealAt I (op W) ^ n :=
  Iff.rfl

/-- Restricting a section pulls back its membership sieve. -/
theorem _root_.Stacks.SheafOfModules.powSieve_map (n : ℕ) {X Y : Cᵒᵖ} (g : X ⟶ Y) (x : ToType (R.obj.obj X)) :
    Stacks.SheafOfModules.powSieve I n ((R.obj.map g).hom x) = (Stacks.SheafOfModules.powSieve I n x).pullback g.unop := by
  refine Sieve.ext (fun W f => ?_)
  have h : ((f ≫ g.unop).op : X ⟶ op W) = g ≫ f.op := rfl
  change (R.obj.map f.op).hom ((R.obj.map g).hom x) ∈ _ ↔
    (R.obj.map ((f ≫ g.unop).op)).hom x ∈ _
  rw [h, Stacks.SheafOfModules.structureMap_comp_apply]

/-- The membership condition of the `n`-th power is stable under addition. -/
theorem _root_.Stacks.SheafOfModules.powSieve_add_mem (n : ℕ) {X : Cᵒᵖ} {x y : ToType (R.obj.obj X)}
    (hx : Stacks.SheafOfModules.powSieve I n x ∈ J X.unop) (hy : Stacks.SheafOfModules.powSieve I n y ∈ J X.unop) :
    Stacks.SheafOfModules.powSieve I n (x + y) ∈ J X.unop :=
  J.superset_covering (fun W f hf => by
    change (R.obj.map f.op).hom (x + y) ∈ _
    rw [map_add]
    exact add_mem hf.1 hf.2) (J.intersection_covering hx hy)

/-- The zero section satisfies the membership condition of the `n`-th power. -/
theorem _root_.Stacks.SheafOfModules.powSieve_zero_mem (n : ℕ) (X : Cᵒᵖ) :
    Stacks.SheafOfModules.powSieve I n (0 : ToType (R.obj.obj X)) ∈ J X.unop :=
  J.superset_covering (fun W f _ => by
    change (R.obj.map f.op).hom 0 ∈ _
    rw [map_zero]
    exact zero_mem _) (J.top_mem X.unop)

/-- The membership condition of the `n`-th power is stable under multiplication by a section of
the structure sheaf. -/
theorem _root_.Stacks.SheafOfModules.powSieve_mul_mem (n : ℕ) {X : Cᵒᵖ} (r : ToType (R.obj.obj X))
    {x : ToType (R.obj.obj X)} (hx : Stacks.SheafOfModules.powSieve I n x ∈ J X.unop) :
    Stacks.SheafOfModules.powSieve I n (r * x) ∈ J X.unop :=
  J.superset_covering (fun W f hf => by
    change (R.obj.map f.op).hom (r * x) ∈ _
    rw [map_mul, ← smul_eq_mul]
    exact Submodule.smul_mem _ _ hf) hx

/-- The membership condition of the `n`-th power is stable under restriction. -/
theorem _root_.Stacks.SheafOfModules.powSieve_map_mem (n : ℕ) {X Y : Cᵒᵖ} (g : X ⟶ Y) {x : ToType (R.obj.obj X)}
    (hx : Stacks.SheafOfModules.powSieve I n x ∈ J X.unop) :
    Stacks.SheafOfModules.powSieve I n ((R.obj.map g).hom x) ∈ J Y.unop := by
  rw [Stacks.SheafOfModules.powSieve_map]
  exact J.pullback_stable g.unop hx

/-- The membership condition of the `n`-th power is local. -/
theorem _root_.Stacks.SheafOfModules.powSieve_local (n : ℕ) {X : Cᵒᵖ} (s : ToType (R.obj.obj X)) (T : Sieve X.unop)
    (hT : T ∈ J X.unop)
    (h : ∀ ⦃W : C⦄ (f : W ⟶ X.unop), T f → Stacks.SheafOfModules.powSieve I n ((R.obj.map f.op).hom s) ∈ J W) :
    Stacks.SheafOfModules.powSieve I n s ∈ J X.unop :=
  J.transitive hT (Stacks.SheafOfModules.powSieve I n s) (fun {W} {f} hf => by
    have h' := h f hf
    rwa [Stacks.SheafOfModules.powSieve_map] at h')

/-- **The `n`-th power of a sheaf of ideals.**  Its sections over an object are the sections of
the structure sheaf which, locally on a covering sieve, lie in the `n`-th power of the ideal of
sections. -/
def _root_.Stacks.SheafOfModules.idealSheafPow (n : ℕ) : (unit R).Submodule where
  obj X :=
    { carrier := {x | Stacks.SheafOfModules.powSieve I n x ∈ J X.unop}
      add_mem' := fun {_ _} hx hy => Stacks.SheafOfModules.powSieve_add_mem I n hx hy
      zero_mem' := Stacks.SheafOfModules.powSieve_zero_mem I n X
      smul_mem' := fun r {_} hx => Stacks.SheafOfModules.powSieve_mul_mem I n r hx }
  map {_ _} g {_} hx := Stacks.SheafOfModules.powSieve_map_mem I n g hx
  isSheaf {_} s hs := Stacks.SheafOfModules.powSieve_local I n s _ hs (fun _ _f hf => hf)

/-- A section lies in the `n`-th power of a sheaf of ideals exactly when its membership sieve for
the `n`-th power is covering. -/
theorem _root_.Stacks.SheafOfModules.mem_idealSheafPow_iff (n : ℕ) {X : Cᵒᵖ} (x : ToType (R.obj.obj X)) :
    x ∈ Stacks.SheafOfModules.idealAt (Stacks.SheafOfModules.idealSheafPow I n) X ↔ Stacks.SheafOfModules.powSieve I n x ∈ J X.unop :=
  Iff.rfl

/-- A section lying in the `n`-th power of the ideal of sections lies in the `n`-th power of the
sheaf of ideals. -/
theorem _root_.Stacks.SheafOfModules.mem_idealSheafPow_of_mem_pow (n : ℕ) {X : Cᵒᵖ} {x : ToType (R.obj.obj X)}
    (hx : x ∈ Stacks.SheafOfModules.idealAt I X ^ n) : x ∈ Stacks.SheafOfModules.idealAt (Stacks.SheafOfModules.idealSheafPow I n) X :=
  J.superset_covering (fun _ f _ => Stacks.SheafOfModules.map_mem_idealAt_pow f.op n hx) (J.top_mem X.unop)

/-- **The zeroth power of a sheaf of ideals is the whole structure sheaf.** -/
theorem _root_.Stacks.SheafOfModules.mem_idealSheafPow_zero {X : Cᵒᵖ} (x : ToType (R.obj.obj X)) :
    x ∈ Stacks.SheafOfModules.idealAt (Stacks.SheafOfModules.idealSheafPow I 0) X := by
  exact Stacks.SheafOfModules.mem_idealSheafPow_of_mem_pow I 0 (Stacks.SheafOfModules.mem_idealAt_pow_zero x)

/-- **The powers of a sheaf of ideals decrease with the exponent.** -/
theorem _root_.Stacks.SheafOfModules.idealSheafPow_antitone : Antitone (Stacks.SheafOfModules.idealSheafPow I) :=
  fun _ _ h => Stacks.SheafOfModules.idealSheaf_le (fun _ _ hx =>
    J.superset_covering (fun _ _ hf => Ideal.pow_le_pow_right h hf) hx)

/-- **The first power of a sheaf of ideals is the sheaf of ideals itself.** -/
theorem _root_.Stacks.SheafOfModules.idealSheafPow_one : Stacks.SheafOfModules.idealSheafPow I 1 = I := by
  refine Stacks.SheafOfModules.idealSheaf_ext (fun X => le_antisymm (fun x hx => ?_) (fun x hx => ?_))
  · refine Stacks.SheafOfModules.mem_idealAt_of_sieve I x _ hx (fun W f hf => ?_)
    rwa [← Submodule.pow_one (Stacks.SheafOfModules.idealAt I (op W))]
  · refine Stacks.SheafOfModules.mem_idealSheafPow_of_mem_pow I 1 ?_
    rwa [Submodule.pow_one]

/-- **The product of a section of `𝓘ⁿ` and a section of `𝓘ᵐ` is a section of `𝓘ⁿ⁺ᵐ`.** -/
theorem _root_.Stacks.SheafOfModules.mul_mem_idealSheafPow_add
    (hcomm : ∀ (X : Cᵒᵖ) (a b : ToType (R.obj.obj X)), a * b = b * a)
    (n m : ℕ) {X : Cᵒᵖ} {x y : ToType (R.obj.obj X)}
    (hx : x ∈ Stacks.SheafOfModules.idealAt (Stacks.SheafOfModules.idealSheafPow I n) X) (hy : y ∈ Stacks.SheafOfModules.idealAt (Stacks.SheafOfModules.idealSheafPow I m) X) :
    x * y ∈ Stacks.SheafOfModules.idealAt (Stacks.SheafOfModules.idealSheafPow I (n + m)) X :=
  J.superset_covering (fun W f hf => by
      change (R.obj.map f.op).hom (x * y) ∈ _
      rw [map_mul]
      exact Stacks.SheafOfModules.mul_mem_idealAt_pow_add hcomm n m hf.1 hf.2)
    (J.intersection_covering hx hy)

end Powers

/-! ### The family of powers indexed by the integers -/

section ZPow

variable (I : (unit R).Submodule)

/-- The powers of a sheaf of ideals, indexed by the integers: the `n`-th power in degree
`n ≥ 0`, and the zero sheaf of ideals in negative degrees. -/
def _root_.Stacks.SheafOfModules.idealSheafZPow (n : ℤ) : (unit R).Submodule :=
  if 0 ≤ n then Stacks.SheafOfModules.idealSheafPow I n.toNat else Stacks.SheafOfModules.zeroIdealSheaf

/-- In a nonnegative degree `n` the integer-indexed family of powers is the power of exponent
`n.toNat`. -/
theorem _root_.Stacks.SheafOfModules.idealSheafZPow_of_nonneg {n : ℤ} (hn : 0 ≤ n) :
    Stacks.SheafOfModules.idealSheafZPow I n = Stacks.SheafOfModules.idealSheafPow I n.toNat :=
  ite_eq_left_of_eq_true _ _ (eq_true hn)

/-- **In negative degrees the integer-indexed family of powers is the zero sheaf of ideals.** -/
theorem _root_.Stacks.SheafOfModules.idealSheafZPow_of_neg {n : ℤ} (hn : n < 0) : Stacks.SheafOfModules.idealSheafZPow I n = Stacks.SheafOfModules.zeroIdealSheaf :=
  ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr hn))

/-- At a natural number `n` the integer-indexed family of powers is the `n`-th power. -/
theorem _root_.Stacks.SheafOfModules.idealSheafZPow_natCast (n : ℕ) : Stacks.SheafOfModules.idealSheafZPow I (n : ℤ) = Stacks.SheafOfModules.idealSheafPow I n := by
  rw [Stacks.SheafOfModules.idealSheafZPow_of_nonneg I (Int.natCast_nonneg n), Int.toNat_natCast]

/-- In degree one the integer-indexed family of powers is the sheaf of ideals itself. -/
theorem _root_.Stacks.SheafOfModules.idealSheafZPow_one : Stacks.SheafOfModules.idealSheafZPow I 1 = I := by
  rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, Stacks.SheafOfModules.idealSheafZPow_natCast, Stacks.SheafOfModules.idealSheafPow_one]

/-- A section of a negative degree of the family is zero. -/
theorem _root_.Stacks.SheafOfModules.eq_zero_of_mem_idealSheafZPow_neg {n : ℤ} (hn : n < 0) {X : Cᵒᵖ}
    {x : ToType (R.obj.obj X)} (hx : x ∈ Stacks.SheafOfModules.idealAt (Stacks.SheafOfModules.idealSheafZPow I n) X) : x = 0 := by
  rw [Stacks.SheafOfModules.idealSheafZPow_of_neg I hn, Stacks.SheafOfModules.idealAt_zeroIdealSheaf] at hx
  exact Stacks.SheafOfModules.eq_zero_of_mem_bot hx

/-- The section `1` of the structure sheaf lies in the degree-zero part. -/
theorem _root_.Stacks.SheafOfModules.one_mem_idealSheafZPow_zero (X : Cᵒᵖ) :
    (1 : ToType (R.obj.obj X)) ∈ Stacks.SheafOfModules.idealAt (Stacks.SheafOfModules.idealSheafZPow I 0) X := by
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, Stacks.SheafOfModules.idealSheafZPow_natCast]
  exact Stacks.SheafOfModules.mem_idealSheafPow_zero I 1

/-- **The product of a section of `𝓘ⁱ` and a section of `𝓘ʲ` is a section of `𝓘ⁱ⁺ʲ`**, for
integer exponents, provided the sections of `R` commute. -/
theorem _root_.Stacks.SheafOfModules.mul_mem_idealSheafZPow_add
    (hcomm : ∀ (X : Cᵒᵖ) (a b : ToType (R.obj.obj X)), a * b = b * a)
    (i j : ℤ) {X : Cᵒᵖ} {x y : ToType (R.obj.obj X)}
    (hx : x ∈ Stacks.SheafOfModules.idealAt (Stacks.SheafOfModules.idealSheafZPow I i) X) (hy : y ∈ Stacks.SheafOfModules.idealAt (Stacks.SheafOfModules.idealSheafZPow I j) X) :
    x * y ∈ Stacks.SheafOfModules.idealAt (Stacks.SheafOfModules.idealSheafZPow I (i + j)) X := by
  rcases lt_or_ge i 0 with hi | hi
  · simp [Stacks.SheafOfModules.eq_zero_of_mem_idealSheafZPow_neg I hi hx]
  rcases lt_or_ge j 0 with hj | hj
  · simp [Stacks.SheafOfModules.eq_zero_of_mem_idealSheafZPow_neg I hj hy]
  rw [Stacks.SheafOfModules.idealSheafZPow_of_nonneg I hi] at hx
  rw [Stacks.SheafOfModules.idealSheafZPow_of_nonneg I hj] at hy
  rw [Stacks.SheafOfModules.idealSheafZPow_of_nonneg I (add_nonneg hi hj), Int.toNat_add hi hj]
  exact Stacks.SheafOfModules.mul_mem_idealSheafPow_add I hcomm _ _ hx hy

end ZPow

/-! ### The graded algebra of the powers of a sheaf of ideals -/

section Rees

variable (I : (unit R).Submodule)
  (hcomm : ∀ (X : Cᵒᵖ) (a b : ToType (R.obj.obj X)), a * b = b * a)

/-- The degree-`n` homogeneous piece of the graded algebra of the powers of a sheaf of
ideals. -/
noncomputable abbrev _root_.Stacks.SheafOfModules.reesPiece (n : ℤ) : SheafOfModules.{t} R :=
  (Stacks.SheafOfModules.idealSheafZPow I n).toSheafOfModules

/-- The underlying section of the structure sheaf of a homogeneous local section. -/
abbrev _root_.Stacks.SheafOfModules.reesVal {n : ℤ} {X : Cᵒᵖ} (x : (Stacks.SheafOfModules.reesPiece I n).val.obj X) : ToType (R.obj.obj X) := x.val

/-- A homogeneous local section of degree `n` from a section of `𝓘ⁿ`. -/
def _root_.Stacks.SheafOfModules.reesMk {n : ℤ} {X : Cᵒᵖ} (a : ToType (R.obj.obj X))
    (ha : a ∈ Stacks.SheafOfModules.idealAt (Stacks.SheafOfModules.idealSheafZPow I n) X) : (Stacks.SheafOfModules.reesPiece I n).val.obj X :=
  ⟨a, ha⟩

/-- The underlying section of a homogeneous local section of degree `n` lies in `𝓘ⁿ`. -/
theorem _root_.Stacks.SheafOfModules.reesVal_mem {n : ℤ} {X : Cᵒᵖ} (x : (Stacks.SheafOfModules.reesPiece I n).val.obj X) :
    Stacks.SheafOfModules.reesVal I x ∈ Stacks.SheafOfModules.idealAt (Stacks.SheafOfModules.idealSheafZPow I n) X :=
  x.property

/-- A homogeneous local section is determined by its underlying section of the structure
sheaf. -/
theorem _root_.Stacks.SheafOfModules.reesPiece_ext {n : ℤ} {X : Cᵒᵖ} {x y : (Stacks.SheafOfModules.reesPiece I n).val.obj X}
    (h : Stacks.SheafOfModules.reesVal I x = Stacks.SheafOfModules.reesVal I y) : x = y :=
  Subtype.ext h

/-- The underlying section of `reesMk I a ha` is `a`. -/
@[simp]
theorem _root_.Stacks.SheafOfModules.reesVal_reesMk {n : ℤ} {X : Cᵒᵖ} (a : ToType (R.obj.obj X))
    (ha : a ∈ Stacks.SheafOfModules.idealAt (Stacks.SheafOfModules.idealSheafZPow I n) X) : Stacks.SheafOfModules.reesVal I (Stacks.SheafOfModules.reesMk I (n := n) a ha) = a :=
  rfl

/-- The underlying section of a sum of homogeneous local sections is the sum of their underlying
sections. -/
@[simp]
theorem _root_.Stacks.SheafOfModules.reesVal_add {n : ℤ} {X : Cᵒᵖ} (x y : (Stacks.SheafOfModules.reesPiece I n).val.obj X) :
    Stacks.SheafOfModules.reesVal I (x + y) = Stacks.SheafOfModules.reesVal I x + Stacks.SheafOfModules.reesVal I y :=
  rfl

/-- Scalar multiplication of a homogeneous local section by `r` multiplies its underlying section
by `r` on the left. -/
@[simp]
theorem _root_.Stacks.SheafOfModules.reesVal_smul {n : ℤ} {X : Cᵒᵖ} (r : ToType (R.obj.obj X))
    (x : (Stacks.SheafOfModules.reesPiece I n).val.obj X) : Stacks.SheafOfModules.reesVal I (r • x) = r * Stacks.SheafOfModules.reesVal I x :=
  rfl

/-- Restricting a homogeneous local section restricts its underlying section. -/
@[simp]
theorem _root_.Stacks.SheafOfModules.reesVal_map {n : ℤ} {X Y : Cᵒᵖ} (g : X ⟶ Y) (x : (Stacks.SheafOfModules.reesPiece I n).val.obj X) :
    Stacks.SheafOfModules.reesVal I ((Stacks.SheafOfModules.reesPiece I n).val.map g x) = (R.obj.map g).hom (Stacks.SheafOfModules.reesVal I x) :=
  rfl

/-- Multiplication of homogeneous local sections, in the second variable. -/
noncomputable def _root_.Stacks.SheafOfModules.reesMulApp (i j : ℤ) (X : Cᵒᵖ) (x : (Stacks.SheafOfModules.reesPiece I i).val.obj X) :
    (Stacks.SheafOfModules.reesPiece I j).val.obj X →+ (Stacks.SheafOfModules.reesPiece I (i + j)).val.obj X :=
  AddMonoidHom.mk'
    (fun y => Stacks.SheafOfModules.reesMk I (Stacks.SheafOfModules.reesVal I x * Stacks.SheafOfModules.reesVal I y)
      (Stacks.SheafOfModules.mul_mem_idealSheafZPow_add I hcomm i j (Stacks.SheafOfModules.reesVal_mem I x) (Stacks.SheafOfModules.reesVal_mem I y)))
    (fun y z => Stacks.SheafOfModules.reesPiece_ext I (mul_add (Stacks.SheafOfModules.reesVal I x) (Stacks.SheafOfModules.reesVal I y) (Stacks.SheafOfModules.reesVal I z)))

/-- The underlying section of `reesMulApp I hcomm i j X x y` is the product of the underlying
sections of `x` and `y`. -/
@[simp]
theorem _root_.Stacks.SheafOfModules.reesVal_reesMulApp (i j : ℤ) (X : Cᵒᵖ) (x : (Stacks.SheafOfModules.reesPiece I i).val.obj X)
    (y : (Stacks.SheafOfModules.reesPiece I j).val.obj X) :
    Stacks.SheafOfModules.reesVal I (Stacks.SheafOfModules.reesMulApp I hcomm i j X x y) = Stacks.SheafOfModules.reesVal I x * Stacks.SheafOfModules.reesVal I y :=
  rfl

/-- **Multiplication on the graded algebra of the powers of a sheaf of ideals**: the
multiplication of sections of the structure sheaf, which adds the degrees. -/
noncomputable def _root_.Stacks.SheafOfModules.reesMul (i j : ℤ) :
    Stacks.SheafOfModules.BilinearMap (Stacks.SheafOfModules.reesPiece I i) (Stacks.SheafOfModules.reesPiece I j) (Stacks.SheafOfModules.reesPiece I (i + j)) where
  app X := AddMonoidHom.mk' (Stacks.SheafOfModules.reesMulApp I hcomm i j X)
    (fun x y => by
      ext z
      exact Stacks.SheafOfModules.reesPiece_ext I (add_mul (Stacks.SheafOfModules.reesVal I x) (Stacks.SheafOfModules.reesVal I y) (Stacks.SheafOfModules.reesVal I z)))
  map_smul_left X r x y :=
    Stacks.SheafOfModules.reesPiece_ext I (mul_assoc r (Stacks.SheafOfModules.reesVal I x) (Stacks.SheafOfModules.reesVal I y))
  map_smul_right X r x y :=
    Stacks.SheafOfModules.reesPiece_ext I (show Stacks.SheafOfModules.reesVal I x * (r * Stacks.SheafOfModules.reesVal I y) = r * (Stacks.SheafOfModules.reesVal I x * Stacks.SheafOfModules.reesVal I y) by
      rw [← mul_assoc, hcomm X (Stacks.SheafOfModules.reesVal I x) r, mul_assoc])
  naturality {_X _Y} g x y :=
    Stacks.SheafOfModules.reesPiece_ext I (map_mul (R.obj.map g).hom (Stacks.SheafOfModules.reesVal I x) (Stacks.SheafOfModules.reesVal I y))

/-- The underlying section of a product in the graded algebra of the powers is the product of the
underlying sections of the factors. -/
@[simp]
theorem _root_.Stacks.SheafOfModules.reesVal_reesMul_app (i j : ℤ) (X : Cᵒᵖ) (x : (Stacks.SheafOfModules.reesPiece I i).val.obj X)
    (y : (Stacks.SheafOfModules.reesPiece I j).val.obj X) :
    Stacks.SheafOfModules.reesVal I ((Stacks.SheafOfModules.reesMul I hcomm i j).app X x y) = Stacks.SheafOfModules.reesVal I x * Stacks.SheafOfModules.reesVal I y :=
  rfl

/-- The degree-zero unit of the graded algebra of the powers of a sheaf of ideals: the section
`1` of the structure sheaf. -/
noncomputable def _root_.Stacks.SheafOfModules.reesOne : (Stacks.SheafOfModules.reesPiece I 0).sections :=
  PresheafOfModules.sectionsMk (fun X => Stacks.SheafOfModules.reesMk I (n := 0) 1 (Stacks.SheafOfModules.one_mem_idealSheafZPow_zero I X))
    (fun {_X _Y} g => Stacks.SheafOfModules.reesPiece_ext I (map_one (R.obj.map g).hom))

/-- The underlying section of the degree-zero unit over every object is `1`. -/
@[simp]
theorem _root_.Stacks.SheafOfModules.reesVal_reesOne (X : Cᵒᵖ) : Stacks.SheafOfModules.reesVal I ((Stacks.SheafOfModules.reesOne I).eval X) = 1 := rfl

/-- Two homogeneous local sections with the same underlying section of the structure sheaf and
propositionally equal degrees are heterogeneously equal. -/
theorem _root_.Stacks.SheafOfModules.reesPiece_heq {i j : ℤ} (hij : i = j) {X : Cᵒᵖ} (x : (Stacks.SheafOfModules.reesPiece I i).val.obj X)
    (y : (Stacks.SheafOfModules.reesPiece I j).val.obj X) (hxy : Stacks.SheafOfModules.reesVal I x = Stacks.SheafOfModules.reesVal I y) : HEq x y :=
  (Subtype.heq_iff_coe_eq (fun _ => by rw [hij])).2 hxy

/-- **The sheaf of graded algebras `⨁_{n ≥ 0} 𝓘ⁿ` of a sheaf of ideals.**  Its degree-`n`
homogeneous piece is the `n`-th power of `𝓘` for `n ≥ 0` and the zero sheaf of ideals otherwise,
and its multiplication is the multiplication of sections of the structure sheaf. -/
@[stacks 0FQW "the graded algebra of the powers of a sheaf of ideals", sga "2 XII 4.2" "partial"]
noncomputable def _root_.Stacks.SheafOfModules.reesGradedAlgebra : Stacks.SheafOfModules.GradedAlgebra.{t, t} R where
  piece n := Stacks.SheafOfModules.reesPiece I n
  mul i j := Stacks.SheafOfModules.reesMul I hcomm i j
  one := Stacks.SheafOfModules.reesOne I
  mul_assoc i j k _X x y z :=
    Stacks.SheafOfModules.reesPiece_heq I (add_assoc i j k) _ _
      (mul_assoc (Stacks.SheafOfModules.reesVal I x) (Stacks.SheafOfModules.reesVal I y) (Stacks.SheafOfModules.reesVal I z))
  one_mul i _X x := Stacks.SheafOfModules.reesPiece_heq I (zero_add i) _ _ (one_mul (Stacks.SheafOfModules.reesVal I x))
  mul_one i _X x := Stacks.SheafOfModules.reesPiece_heq I (add_zero i) _ _ (mul_one (Stacks.SheafOfModules.reesVal I x))

/-- The degree-`n` homogeneous piece of `reesGradedAlgebra I hcomm` is the degree-`n` member of
the integer-indexed family of powers. -/
theorem _root_.Stacks.SheafOfModules.reesGradedAlgebra_piece (n : ℤ) :
    (Stacks.SheafOfModules.reesGradedAlgebra I hcomm).piece n = (Stacks.SheafOfModules.idealSheafZPow I n).toSheafOfModules :=
  rfl

end Rees

end SheafOfModules

end
