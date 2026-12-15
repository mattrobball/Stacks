module

public import Mathlib.Algebra.Category.Ring.Limits
public import StacksCore.Tactic.StacksAttribute
public import StacksFrontier.CategoryTheory.Sites.Modules.LocallyRingedSites.Morphisms
public import StacksFrontier.CategoryTheory.Sites.Modules.InverseImage.RingedTopos

/-!
# The units subsheaf of an inverse-image ringed topos

Let `f : Sh(C, J) ⟶ Sh(D, K)` be a morphism of topoi and `Y = (Sh(D, K), O_Y)` a ringed topos.
The source topos carries the inverse-image structure sheaf `f⁻¹O_Y`, and
`AlgebraicGeometry.inverseImageRingedToposHom` is the resulting canonical morphism of ringed
topoi. Stacks 04KR asserts that this morphism is a morphism of *locally* ringed topoi, which by
Stacks 04HA means that its square of units subsheaves is cartesian.

The units subsheaf of a ringed topos is defined sectionwise, as the sheaf of units of the
structure sheaf, and the sections of an inverse image are not describable; so the assertion
cannot be proved from that description. What this file supplies instead is the *categorical*
description: the units subsheaf, paired with the inverse, is the fibre product of the
multiplication of the structure sheaf over its unit section
(`AlgebraicGeometry.RingedSite.unitsPair_isPullback`). An inverse image is left exact, so it
carries that cartesian square to a cartesian square, which the comparison of products and of
terminal objects identifies with the corresponding square of the inverse-image structure sheaf.
Two cartesian squares over one cospan have canonically isomorphic apexes, and that isomorphism
is the comparison of units subsheaves.

## Main definitions

* `AlgebraicGeometry.RingedSite.unitsIncl`, `.unitsInv` and `.unitsPair`: the inclusion of the
  units subsheaf into the underlying sheaf of sets of the structure sheaf, the inversion of
  units, and the pairing of a unit with its inverse.
* `AlgebraicGeometry.inverseImageUnitsIso`: the comparison of the inverse image of the units
  subsheaf with the units subsheaf of the inverse-image ringed topos.

## Main results

* `AlgebraicGeometry.RingedSite.unitsPair_isPullback`: the units subsheaf is the fibre product
  of multiplication over the unit section.
* `Stacks.Sheaves.LocalRingedness.pullbackRingSqIso_hom_comp_ringMulHom` and
  `.terminalFrom_comp_ringOneHom_pullback`: the multiplication and the unit section of an
  inverse-image sheaf of rings are the inverse images of the multiplication and the unit
  section.
* `AlgebraicGeometry.inverseImage_units_iso`: **Stacks 04KR**, the inverse image of the units
  subsheaf is the units subsheaf of the inverse image, by a unique isomorphism compatible with
  the inclusions.
* `AlgebraicGeometry.inverseImageRingedToposHom_isLocallyRinged`: **Stacks 04KR**, the canonical
  morphism is a morphism of locally ringed topoi.

## Implementation notes

The underlying sheaf of sets of the structure sheaf has two definitionally equal spellings —
`CategoryTheory.Sheaf.ringSheaf (Stacks.SheafOfModules.Tensor.ringSheaf O)`, in which the ring
operations are
stated, and `AlgebraicGeometry.RingedSite.forgetRing.obj O`, in which the units subsheaf is
stated — and likewise the underlying sheaf of sets of an inverse-image structure sheaf is the
inverse image of the underlying sheaf of sets on the nose. Rewriting across such a spelling
makes the target ill-typed at the `implicit` transparency level that `rw` uses, after which no
further rewrite fires, so each statement here names its endpoints: `unitsIncl`,
`inverseImageForgetIso` and `inverseImageUnitsInclComparison` are morphisms carrying the
identification in their result type, and the remaining identifications are discharged by
`exact`, which works at the default transparency level.

`CategoryTheory.IsPullback.compIso` is the transport of a cartesian square along isomorphisms of
the two objects over the base corner; it is what identifies the inverse image of the units
square of `Y` with the units square of the inverse-image structure sheaf.

## References

* [Stacks Project, Tag 04KR](https://stacks.math.columbia.edu/tag/04KR)
* [Stacks Project, Tag 04HA](https://stacks.math.columbia.edu/tag/04HA)
* [Stacks Project, Tag 0409](https://stacks.math.columbia.edu/tag/0409)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open Stacks.Sheaves.ToposPullback Stacks.Sheaves.ToposPushforward
open Stacks.Sheaves.LocalRingedness

attribute [-instance]
  CategoryTheory.Limits.instHasBinaryProductObjOfPreservesLimitDiscreteWalkingPairPair

namespace AlgebraicGeometry.RingedSite

universe w v u

variable (X : Stacks.AlgebraicGeometry.RingedSite.{u, v, w}) [X.J.HasSheafCompose (forget RingCat.{w})]

/-- Binary products of sheaves of sets, created by the inclusion into presheaves. Stated
directly: instance search for them otherwise wanders into limits of presheaves of rings and
times out. -/
noncomputable local instance (priority := high) _root_.Stacks.AlgebraicGeometry.RingedSite.hasBinaryProduct_sheaf_type
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (A B : Sheaf J (Type w)) :
    HasBinaryProduct A B :=
  haveI : HasLimitsOfShape (Discrete WalkingPair) (Sheaf J (Type w)) :=
    hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (sheafToPresheaf J (Type w))
  HasLimitsOfShape.has_limit _

/-- The underlying sheaf of rings of the structure sheaf. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.RingedSite.ringStructureSheaf : Sheaf X.J RingCat.{w} :=
  (Stacks.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O

/-- The inclusion of the units subsheaf, with its codomain spelled as the underlying sheaf of
sets of the underlying sheaf of rings of the structure sheaf. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.RingedSite.unitsIncl : Stacks.AlgebraicGeometry.RingedSite.units X ⟶ Stacks.CategoryTheory.Sheaf.ringSheaf (Stacks.AlgebraicGeometry.RingedSite.ringStructureSheaf X) := Stacks.AlgebraicGeometry.RingedSite.unitsι X

/-- Inversion on the units subsheaf. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.RingedSite.unitsInv : Stacks.AlgebraicGeometry.RingedSite.units X ⟶ Stacks.AlgebraicGeometry.RingedSite.units X :=
  Stacks.CategoryTheory.Sheaf.unaryOpHom (A := Stacks.AlgebraicGeometry.RingedSite.units X) (E := Stacks.AlgebraicGeometry.RingedSite.units X)
    (fun Z x ↦ (((x : (X.O.obj.obj Z)ˣ)⁻¹ : (X.O.obj.obj Z)ˣ))) (fun _ _ ↦ rfl)

/-- A section of the units subsheaf and its inverse multiply to one. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSite.unitsIncl_mul_unitsInv (Z : X.Cᵒᵖ)
    (s : (Stacks.CategoryTheory.Sheaf.sectionsFunctor X.J Z).obj (Stacks.AlgebraicGeometry.RingedSite.units X)) :
    (Stacks.CategoryTheory.Sheaf.sectionsFunctor X.J Z).map (Stacks.AlgebraicGeometry.RingedSite.unitsIncl X) s *
        (Stacks.CategoryTheory.Sheaf.sectionsFunctor X.J Z).map (Stacks.AlgebraicGeometry.RingedSite.unitsIncl X)
          ((Stacks.CategoryTheory.Sheaf.sectionsFunctor X.J Z).map (Stacks.AlgebraicGeometry.RingedSite.unitsInv X) s) = 1 :=
  Units.mul_inv _

/-- Two sections of the units subsheaf agreeing in the structure sheaf are equal. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSite.units_section_ext {Z : X.Cᵒᵖ} {u v : (Stacks.CategoryTheory.Sheaf.sectionsFunctor X.J Z).obj (Stacks.AlgebraicGeometry.RingedSite.units X)}
    (h : (Stacks.CategoryTheory.Sheaf.sectionsFunctor X.J Z).map (Stacks.AlgebraicGeometry.RingedSite.unitsIncl X) u =
      (Stacks.CategoryTheory.Sheaf.sectionsFunctor X.J Z).map (Stacks.AlgebraicGeometry.RingedSite.unitsIncl X) v) : u = v :=
  Units.ext h

/-- Restriction of a section of the units subsheaf is the restriction of its value. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSite.sectionsFunctor_map_unitsIncl_obj_map {Z W : X.Cᵒᵖ} (g : Z ⟶ W)
    (u : (Stacks.CategoryTheory.Sheaf.sectionsFunctor X.J Z).obj (Stacks.AlgebraicGeometry.RingedSite.units X)) :
    (Stacks.CategoryTheory.Sheaf.sectionsFunctor X.J W).map (Stacks.AlgebraicGeometry.RingedSite.unitsIncl X) ((Stacks.AlgebraicGeometry.RingedSite.units X).obj.map g u) =
      (Stacks.CategoryTheory.Sheaf.ringSheaf (Stacks.AlgebraicGeometry.RingedSite.ringStructureSheaf X)).obj.map g
        ((Stacks.CategoryTheory.Sheaf.sectionsFunctor X.J Z).map (Stacks.AlgebraicGeometry.RingedSite.unitsIncl X) u) := rfl

/-- A pair of sections multiplying to one is a section of the units subsheaf. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.RingedSite.unitsMk (Z : X.Cᵒᵖ)
    (a b : (Stacks.CategoryTheory.Sheaf.sectionsFunctor X.J Z).obj (Stacks.CategoryTheory.Sheaf.ringSheaf (Stacks.AlgebraicGeometry.RingedSite.ringStructureSheaf X)))
    (h : a * b = 1) : (Stacks.CategoryTheory.Sheaf.sectionsFunctor X.J Z).obj (Stacks.AlgebraicGeometry.RingedSite.units X) :=
  Units.mkOfMulEqOne a b h

/-- The section of the structure sheaf underlying such a unit is the first of the pair. -/
@[simp]
theorem _root_.Stacks.AlgebraicGeometry.RingedSite.sectionsFunctor_map_unitsIncl_unitsMk (Z : X.Cᵒᵖ)
    (a b : (Stacks.CategoryTheory.Sheaf.sectionsFunctor X.J Z).obj (Stacks.CategoryTheory.Sheaf.ringSheaf (Stacks.AlgebraicGeometry.RingedSite.ringStructureSheaf X)))
    (h : a * b = 1) :
    (Stacks.CategoryTheory.Sheaf.sectionsFunctor X.J Z).map (Stacks.AlgebraicGeometry.RingedSite.unitsIncl X) (Stacks.AlgebraicGeometry.RingedSite.unitsMk X Z a b h) = a := rfl

/-- A section of the units subsheaf, paired with its inverse. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.RingedSite.unitsPair :
    Stacks.AlgebraicGeometry.RingedSite.units X ⟶ Stacks.CategoryTheory.Sheaf.ringSheaf (Stacks.AlgebraicGeometry.RingedSite.ringStructureSheaf X) ⨯ Stacks.CategoryTheory.Sheaf.ringSheaf (Stacks.AlgebraicGeometry.RingedSite.ringStructureSheaf X) :=
  prod.lift (Stacks.AlgebraicGeometry.RingedSite.unitsIncl X) (Stacks.AlgebraicGeometry.RingedSite.unitsInv X ≫ Stacks.AlgebraicGeometry.RingedSite.unitsIncl X)

/-- The first component of the pair is the inclusion. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSite.unitsPair_comp_fst : Stacks.AlgebraicGeometry.RingedSite.unitsPair X ≫ prod.fst = Stacks.AlgebraicGeometry.RingedSite.unitsIncl X := by
  rw [Stacks.AlgebraicGeometry.RingedSite.unitsPair, prod.lift_fst]

/-- The square of the units subsheaf over multiplication and the unit section commutes. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSite.unitsPair_comp_ringMulHom :
    Stacks.AlgebraicGeometry.RingedSite.unitsPair X ≫ Stacks.CategoryTheory.Sheaf.ringMulHom (Stacks.AlgebraicGeometry.RingedSite.ringStructureSheaf X) =
      terminal.from (Stacks.AlgebraicGeometry.RingedSite.units X) ≫ Stacks.CategoryTheory.Sheaf.ringOneHom (Stacks.AlgebraicGeometry.RingedSite.ringStructureSheaf X) := by
  refine Stacks.CategoryTheory.Sheaf.hom_ext_sections (fun Z s ↦ ?_)
  rw [Functor.map_comp, types_comp_apply, Functor.map_comp, types_comp_apply, Stacks.AlgebraicGeometry.RingedSite.unitsPair,
    Stacks.CategoryTheory.Functor.map_lift_apply, Stacks.CategoryTheory.Sheaf.sectionsFunctor_map_ringMulHom,
    Stacks.CategoryTheory.Sheaf.sectionsFunctor_map_ringOneHom, Functor.map_comp, types_comp_apply]
  exact Stacks.AlgebraicGeometry.RingedSite.unitsIncl_mul_unitsInv X Z s


section Pullback

variable (s : PullbackCone (Stacks.CategoryTheory.Sheaf.ringMulHom (Stacks.AlgebraicGeometry.RingedSite.ringStructureSheaf X))
  (Stacks.CategoryTheory.Sheaf.ringOneHom (Stacks.AlgebraicGeometry.RingedSite.ringStructureSheaf X)))

/-- The first component of the pair of sections given by a cone. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.RingedSite.coneFst : s.pt ⟶ Stacks.CategoryTheory.Sheaf.ringSheaf (Stacks.AlgebraicGeometry.RingedSite.ringStructureSheaf X) := s.fst ≫ prod.fst

/-- The second component of the pair of sections given by a cone. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.RingedSite.coneSnd : s.pt ⟶ Stacks.CategoryTheory.Sheaf.ringSheaf (Stacks.AlgebraicGeometry.RingedSite.ringStructureSheaf X) := s.fst ≫ prod.snd

/-- The two components of a cone over multiplication and the unit section multiply to one. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSite.coneFst_mul_coneSnd (Z : X.Cᵒᵖ) (z : (Stacks.CategoryTheory.Sheaf.sectionsFunctor X.J Z).obj s.pt) :
    (Stacks.CategoryTheory.Sheaf.sectionsFunctor X.J Z).map (Stacks.AlgebraicGeometry.RingedSite.coneFst X s) z *
        (Stacks.CategoryTheory.Sheaf.sectionsFunctor X.J Z).map (Stacks.AlgebraicGeometry.RingedSite.coneSnd X s) z = 1 := by
  have h := congrArg (fun m ↦ (Stacks.CategoryTheory.Sheaf.sectionsFunctor X.J Z).map m z) s.condition
  simp only [Functor.map_comp, types_comp_apply] at h
  rw [Stacks.AlgebraicGeometry.RingedSite.coneFst, Stacks.AlgebraicGeometry.RingedSite.coneSnd, Functor.map_comp, types_comp_apply, Functor.map_comp, types_comp_apply,
    ← Stacks.CategoryTheory.Sheaf.sectionsFunctor_map_ringMulHom, Stacks.CategoryTheory.Functor.prodObjMk_map_fst_map_snd, h,
    Stacks.CategoryTheory.Sheaf.sectionsFunctor_map_ringOneHom]

/-- The lift of a cone through the units subsheaf: a pair of sections multiplying to one is a
unit. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.RingedSite.coneLift : s.pt ⟶ Stacks.AlgebraicGeometry.RingedSite.units X :=
  Stacks.CategoryTheory.Sheaf.unaryOpHom (A := s.pt) (E := Stacks.AlgebraicGeometry.RingedSite.units X)
    (fun Z z ↦ Stacks.AlgebraicGeometry.RingedSite.unitsMk X Z _ _ (Stacks.AlgebraicGeometry.RingedSite.coneFst_mul_coneSnd X s Z z))
    (fun g z ↦ by
      refine Stacks.AlgebraicGeometry.RingedSite.units_section_ext X ?_
      rw [Stacks.AlgebraicGeometry.RingedSite.sectionsFunctor_map_unitsIncl_obj_map, Stacks.AlgebraicGeometry.RingedSite.sectionsFunctor_map_unitsIncl_unitsMk,
        Stacks.AlgebraicGeometry.RingedSite.sectionsFunctor_map_unitsIncl_unitsMk]
      exact (NatTrans.naturality_apply (Stacks.AlgebraicGeometry.RingedSite.coneFst X s).hom g z).symm)

/-- The lift followed by the inclusion is the first component of the cone. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSite.coneLift_comp_unitsIncl : Stacks.AlgebraicGeometry.RingedSite.coneLift X s ≫ Stacks.AlgebraicGeometry.RingedSite.unitsIncl X = Stacks.AlgebraicGeometry.RingedSite.coneFst X s :=
  Stacks.CategoryTheory.Sheaf.hom_ext_sections (fun _ _ ↦ rfl)

/-- The lift followed by inversion and the inclusion is the second component of the cone. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSite.coneLift_comp_unitsInv_comp_unitsIncl :
    Stacks.AlgebraicGeometry.RingedSite.coneLift X s ≫ Stacks.AlgebraicGeometry.RingedSite.unitsInv X ≫ Stacks.AlgebraicGeometry.RingedSite.unitsIncl X = Stacks.AlgebraicGeometry.RingedSite.coneSnd X s :=
  Stacks.CategoryTheory.Sheaf.hom_ext_sections (fun _ _ ↦ rfl)

/-- The lift factors the cone through the units subsheaf. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSite.coneLift_comp_unitsPair : Stacks.AlgebraicGeometry.RingedSite.coneLift X s ≫ Stacks.AlgebraicGeometry.RingedSite.unitsPair X = s.fst := by
  refine prod.hom_ext ?_ ?_
  · rw [Stacks.AlgebraicGeometry.RingedSite.unitsPair, Category.assoc, prod.lift_fst, Stacks.AlgebraicGeometry.RingedSite.coneLift_comp_unitsIncl, Stacks.AlgebraicGeometry.RingedSite.coneFst]
  · rw [Stacks.AlgebraicGeometry.RingedSite.unitsPair, Category.assoc, prod.lift_snd,
      Stacks.AlgebraicGeometry.RingedSite.coneLift_comp_unitsInv_comp_unitsIncl, Stacks.AlgebraicGeometry.RingedSite.coneSnd]

end Pullback

/-- **The units subsheaf is the fibre product of multiplication over the unit section.** A
section of the structure sheaf is a unit exactly when it admits a right inverse, and the pair
`(a, a⁻¹)` determines the unit; so the units subsheaf, paired with the inverse, is the fibre
product of the multiplication of the structure sheaf over its unit section. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSite.unitsPair_isPullback :
    IsPullback (Stacks.AlgebraicGeometry.RingedSite.unitsPair X) (terminal.from (Stacks.AlgebraicGeometry.RingedSite.units X))
      (Stacks.CategoryTheory.Sheaf.ringMulHom (Stacks.AlgebraicGeometry.RingedSite.ringStructureSheaf X)) (Stacks.CategoryTheory.Sheaf.ringOneHom (Stacks.AlgebraicGeometry.RingedSite.ringStructureSheaf X)) := by
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (Stacks.AlgebraicGeometry.RingedSite.unitsPair_comp_ringMulHom X)
    (fun s ↦ Stacks.AlgebraicGeometry.RingedSite.coneLift X s) (fun s ↦ Stacks.AlgebraicGeometry.RingedSite.coneLift_comp_unitsPair X s)
    (fun s ↦ terminal.hom_ext _ _) (fun s m h₁ _ ↦ ?_))
  have : Mono (Stacks.AlgebraicGeometry.RingedSite.unitsIncl X) := Stacks.AlgebraicGeometry.RingedSite.unitsSheafι_mono X
  refine (cancel_mono (Stacks.AlgebraicGeometry.RingedSite.unitsIncl X)).1 ?_
  rw [Stacks.AlgebraicGeometry.RingedSite.coneLift_comp_unitsIncl, Stacks.AlgebraicGeometry.RingedSite.coneFst, ← h₁, Stacks.AlgebraicGeometry.RingedSite.unitsPair, Category.assoc, prod.lift_fst]

end AlgebraicGeometry.RingedSite

/-! ### Transport of a cartesian square along isomorphisms of the two upper corners -/

namespace CategoryTheory.IsPullback

universe v u

variable {C : Type u} [Category.{v} C]

/-- A cartesian square stays cartesian when the two objects over the base corner are replaced by
isomorphic ones. -/
theorem _root_.Stacks.CategoryTheory.IsPullback.compIso {P A B Z A' B' : C} {fst : P ⟶ A} {snd : P ⟶ B} {g : A ⟶ Z} {i : B ⟶ Z}
    (h : IsPullback fst snd g i) (α : A ≅ A') (β : B ≅ B') {g' : A' ⟶ Z} {i' : B' ⟶ Z}
    (hg : α.hom ≫ g' = g) (hi : β.hom ≫ i' = i) :
    IsPullback (fst ≫ α.hom) (snd ≫ β.hom) g' i' := by
  have hcone : ∀ s : PullbackCone g' i', (s.fst ≫ α.inv) ≫ g = (s.snd ≫ β.inv) ≫ i := by
    intro s
    rw [← hg, ← hi, Category.assoc, Iso.inv_hom_id_assoc, Category.assoc,
      Iso.inv_hom_id_assoc]
    exact s.condition
  refine of_isLimit (Limits.PullbackCone.IsLimit.mk ?_
    (fun s ↦ h.lift (s.fst ≫ α.inv) (s.snd ≫ β.inv) (hcone s)) (fun s ↦ ?_) (fun s ↦ ?_)
    (fun s m hm₁ hm₂ ↦ ?_))
  · rw [Category.assoc, hg, Category.assoc, hi]; exact h.w
  · simp
  · simp
  · refine h.hom_ext ?_ ?_
    · simp [h.lift_fst, ← hm₁]
    · simp [h.lift_snd, ← hm₂]

end CategoryTheory.IsPullback

/-! ### The ring operations of an inverse-image sheaf of rings -/

namespace Stacks.Sheaves.LocalRingedness

universe w w' v u v' u'

section Pullback

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  (J : GrothendieckTopology C) {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{w})] [K.HasSheafCompose (forget RingCat.{w'})]
  (Φ : Sheaf K (Type w') ⥤ Sheaf J (Type w)) [PreservesFiniteProducts Φ]
  (R : Sheaf K RingCat.{w'})

/-- **The inverse image of multiplication.** Under the product comparison of `Φ`, the
multiplication of an inverse-image sheaf of rings is the inverse image of the multiplication. -/
theorem pullbackRingSqIso_hom_comp_ringMulHom :
    (pullbackRingSqIso J Φ R).hom ≫ CategoryTheory.Sheaf.ringMulHom (pullbackRingSheaf J Φ R) =
      Φ.map (CategoryTheory.Sheaf.ringMulHom R) := by
  refine CategoryTheory.Sheaf.hom_ext_sections fun Z z ↦ ?_
  rw [Functor.map_comp_apply, sectionsFunctor_map_pullbackRingSqIso_hom]
  refine (ringMulObj_pullback J Φ R Z _ _).trans ?_
  exact congrArg ((Φ ⋙ CategoryTheory.Sheaf.sectionsFunctor J Z).map (CategoryTheory.Sheaf.ringMulHom R))
    (CategoryTheory.Functor.prodObjMk_map_fst_map_snd (P := Φ ⋙ CategoryTheory.Sheaf.sectionsFunctor J Z) z)

/-- **The inverse image of the unit section.** The unit section of an inverse-image sheaf of
rings is the inverse image of the unit section, read through the comparison of terminal
objects. -/
theorem terminalFrom_comp_ringOneHom_pullback :
    terminal.from (Φ.obj (⊤_ (Sheaf K (Type w')))) ≫
        CategoryTheory.Sheaf.ringOneHom (pullbackRingSheaf J Φ R) =
      Φ.map (CategoryTheory.Sheaf.ringOneHom R) := by
  refine CategoryTheory.Sheaf.hom_ext_sections fun Z t ↦ ?_
  rw [Functor.map_comp_apply, CategoryTheory.Functor.map_terminalFrom_apply]
  refine (ringOneObj_pullback J Φ R Z).trans ?_
  exact congrArg ((Φ ⋙ CategoryTheory.Sheaf.sectionsFunctor J Z).map (CategoryTheory.Sheaf.ringOneHom R))
    (Subsingleton.elim (α := (Φ ⋙ CategoryTheory.Sheaf.sectionsFunctor J Z).obj
      (⊤_ (Sheaf K (Type w')))) default t)

end Pullback

end Stacks.Sheaves.LocalRingedness

/-! ### The units subsheaf of an inverse-image ringed topos -/

namespace AlgebraicGeometry

universe ww vv uu ww' vv' uu'

section InverseImage

variable {C : Type uu} [Category.{vv} C] (J : GrothendieckTopology C)
  (Y : Stacks.AlgebraicGeometry.RingedSite.{uu', vv', ww'})
  (f : Stacks.MorphismOfTopoi (Sheaf J (Type ww)) Y.Topos)
  [J.HasSheafCompose (forget RingCat.{ww})]
  [J.HasSheafCompose (forget₂ CommRingCat.{ww} RingCat.{ww})]
  [Y.J.HasSheafCompose (forget RingCat.{ww'})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{ww'} RingCat.{ww'})]

/-- The underlying sheaf of sets of an inverse-image structure sheaf is the inverse image of the
underlying sheaf of sets of the structure sheaf, on the nose; the identification is carried by
the result type. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.inverseImageForgetIso :
    f.inverseImage.obj (Y.forgetRing.obj Y.O) ≅
      (Stacks.AlgebraicGeometry.inverseImageRingedTopos C J Y f).forgetRing.obj (Stacks.AlgebraicGeometry.inverseImageRingedTopos C J Y f).O :=
  Iso.refl _

/-- The inverse image of the terminal sheaf of sets is terminal, the inverse image of a morphism
of topoi being left exact. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.inverseImageTerminalIso :
    f.inverseImage.obj (⊤_ Y.Topos) ≅ ⊤_ (Sheaf J (Type ww)) :=
  have := f.preservesFiniteLimits
  (IsTerminal.isTerminalObj f.inverseImage _ terminalIsTerminal).uniqueUpToIso terminalIsTerminal

omit [J.HasSheafCompose (forget RingCat.{ww})]
  [J.HasSheafCompose (forget₂ CommRingCat.{ww} RingCat.{ww})]
  [Y.J.HasSheafCompose (forget RingCat.{ww'})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{ww'} RingCat.{ww'})] in
/-- The comparison of terminal objects is the canonical map to the terminal object. -/
theorem _root_.Stacks.AlgebraicGeometry.inverseImageTerminalIso_hom :
    (Stacks.AlgebraicGeometry.inverseImageTerminalIso J Y f).hom = terminal.from _ :=
  terminal.hom_ext _ _

/-- **The units square of an inverse-image ringed topos is cartesian.** The inverse image is
left exact, so it carries the cartesian square of the units subsheaf of `Y` to a cartesian
square, which the comparison of products and of terminal objects identifies with the square of
multiplication and the unit section of the inverse-image structure sheaf. -/
theorem _root_.Stacks.AlgebraicGeometry.inverseImage_unitsPair_isPullback :
    IsPullback
      (f.inverseImage.map (Stacks.AlgebraicGeometry.RingedSite.unitsPair Y) ≫
        (pullbackRingSqIso J f.inverseImage
          ((Stacks.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O)).hom)
      (f.inverseImage.map (terminal.from (Stacks.AlgebraicGeometry.RingedSite.units Y)) ≫
        (Stacks.AlgebraicGeometry.inverseImageTerminalIso J Y f).hom)
      (Stacks.CategoryTheory.Sheaf.ringMulHom (Stacks.AlgebraicGeometry.RingedSite.ringStructureSheaf (Stacks.AlgebraicGeometry.inverseImageRingedTopos C J Y f)))
      (Stacks.CategoryTheory.Sheaf.ringOneHom (Stacks.AlgebraicGeometry.RingedSite.ringStructureSheaf (Stacks.AlgebraicGeometry.inverseImageRingedTopos C J Y f))) := by
  have := f.preservesFiniteLimits
  refine (Stacks.CategoryTheory.IsPullback.compIso ((Stacks.AlgebraicGeometry.RingedSite.unitsPair_isPullback Y).map f.inverseImage) _ _) ?_ ?_
  · exact pullbackRingSqIso_hom_comp_ringMulHom J f.inverseImage
      ((Stacks.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O)
  · rw [Stacks.AlgebraicGeometry.inverseImageTerminalIso_hom]
    exact terminalFrom_comp_ringOneHom_pullback J f.inverseImage
      ((Stacks.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O)

/-- **The inverse image of the units subsheaf is the units subsheaf of the inverse image.** -/
noncomputable def _root_.Stacks.AlgebraicGeometry.inverseImageUnitsIso :
    f.inverseImage.obj (Stacks.AlgebraicGeometry.RingedSite.units Y) ≅
      Stacks.AlgebraicGeometry.RingedSite.units (Stacks.AlgebraicGeometry.inverseImageRingedTopos C J Y f) :=
  (Stacks.AlgebraicGeometry.inverseImage_unitsPair_isPullback J Y f).isoIsPullback _ _
    (Stacks.AlgebraicGeometry.RingedSite.unitsPair_isPullback (Stacks.AlgebraicGeometry.inverseImageRingedTopos C J Y f))

omit [J.HasSheafCompose (forget₂ CommRingCat.{ww} RingCat.{ww})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{ww'} RingCat.{ww'})] in
/-- The product comparison, followed by the first projection, is the inverse image of the first
projection. -/
theorem _root_.Stacks.AlgebraicGeometry.pullbackRingSqIso_hom_comp_fst :
    (pullbackRingSqIso J f.inverseImage
        ((Stacks.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O)).hom ≫ prod.fst =
      f.inverseImage.map prod.fst := by
  have := f.preservesFiniteLimits
  rw [pullbackRingSqIso, PreservesLimitPair.iso_hom]
  exact prodComparison_fst f.inverseImage (Stacks.CategoryTheory.Sheaf.ringSheaf (Stacks.SheafOfModules.Tensor.ringSheaf Y.O))
    (Stacks.CategoryTheory.Sheaf.ringSheaf (Stacks.SheafOfModules.Tensor.ringSheaf Y.O))

/-- The inverse image of the inclusion of the units subsheaf, with its codomain spelled as the
underlying sheaf of sets of the structure sheaf of the inverse-image ringed topos. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.inverseImageUnitsInclComparison :
    f.inverseImage.obj (Stacks.AlgebraicGeometry.RingedSite.units Y) ⟶
      Stacks.CategoryTheory.Sheaf.ringSheaf (Stacks.AlgebraicGeometry.RingedSite.ringStructureSheaf (Stacks.AlgebraicGeometry.inverseImageRingedTopos C J Y f)) :=
  f.inverseImage.map (Stacks.AlgebraicGeometry.RingedSite.unitsIncl Y)

/-- The comparison of units subsheaves is compatible with their inclusions into the structure
sheaves. -/
theorem _root_.Stacks.AlgebraicGeometry.inverseImageUnitsIso_hom_comp_unitsIncl :
    (Stacks.AlgebraicGeometry.inverseImageUnitsIso J Y f).hom ≫
        Stacks.AlgebraicGeometry.RingedSite.unitsIncl (Stacks.AlgebraicGeometry.inverseImageRingedTopos C J Y f) =
      Stacks.AlgebraicGeometry.inverseImageUnitsInclComparison J Y f := by
  have h : (Stacks.AlgebraicGeometry.inverseImageUnitsIso J Y f).hom ≫
      Stacks.AlgebraicGeometry.RingedSite.unitsPair (Stacks.AlgebraicGeometry.inverseImageRingedTopos C J Y f) =
      f.inverseImage.map (Stacks.AlgebraicGeometry.RingedSite.unitsPair Y) ≫
        (pullbackRingSqIso J f.inverseImage
          ((Stacks.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O)).hom :=
    (Stacks.AlgebraicGeometry.inverseImage_unitsPair_isPullback J Y f).isoIsPullback_hom_fst _ _
      (Stacks.AlgebraicGeometry.RingedSite.unitsPair_isPullback (Stacks.AlgebraicGeometry.inverseImageRingedTopos C J Y f))
  rw [← Stacks.AlgebraicGeometry.RingedSite.unitsPair_comp_fst (Stacks.AlgebraicGeometry.inverseImageRingedTopos C J Y f), ← Category.assoc, h]
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (fun m ↦ f.inverseImage.map (Stacks.AlgebraicGeometry.RingedSite.unitsPair Y) ≫ m)
    (Stacks.AlgebraicGeometry.pullbackRingSqIso_hom_comp_fst J Y f)).trans ?_
  refine (f.inverseImage.map_comp _ _).symm.trans ?_
  exact congrArg f.inverseImage.map (Stacks.AlgebraicGeometry.RingedSite.unitsPair_comp_fst Y)

/-- **The comparison of units subsheaves is compatible with the inclusions into the structure
sheaves**, read through the identification of the underlying sheaves of sets. -/
theorem _root_.Stacks.AlgebraicGeometry.inverseImageUnitsIso_hom_comp_unitsι :
    (Stacks.AlgebraicGeometry.inverseImageUnitsIso J Y f).hom ≫
        Stacks.AlgebraicGeometry.RingedSite.unitsι (Stacks.AlgebraicGeometry.inverseImageRingedTopos C J Y f) =
      f.inverseImage.map (Stacks.AlgebraicGeometry.RingedSite.unitsι Y) ≫ (Stacks.AlgebraicGeometry.inverseImageForgetIso J Y f).hom :=
  (Stacks.AlgebraicGeometry.inverseImageUnitsIso_hom_comp_unitsIncl J Y f).trans (Category.comp_id _).symm


/-- **Stacks 04KR: the inverse image of the units subsheaf.** There is exactly one isomorphism
of the inverse image of the units subsheaf of `Y` with the units subsheaf of the inverse-image
ringed topos compatible with the inclusions into the structure sheaves; it is therefore the
canonical one. -/
@[stacks 04KR "inverse image of the units subsheaf"]
theorem _root_.Stacks.AlgebraicGeometry.inverseImage_units_iso :
    ∃! e : f.inverseImage.obj (Stacks.AlgebraicGeometry.RingedSite.units Y) ≅
        Stacks.AlgebraicGeometry.RingedSite.units (Stacks.AlgebraicGeometry.inverseImageRingedTopos C J Y f),
      e.hom ≫ Stacks.AlgebraicGeometry.RingedSite.unitsι (Stacks.AlgebraicGeometry.inverseImageRingedTopos C J Y f) =
        f.inverseImage.map (Stacks.AlgebraicGeometry.RingedSite.unitsι Y) ≫ (Stacks.AlgebraicGeometry.inverseImageForgetIso J Y f).hom := by
  refine ⟨Stacks.AlgebraicGeometry.inverseImageUnitsIso J Y f, Stacks.AlgebraicGeometry.inverseImageUnitsIso_hom_comp_unitsι J Y f, fun e' he' ↦ ?_⟩
  have : Mono (Stacks.AlgebraicGeometry.RingedSite.unitsι (Stacks.AlgebraicGeometry.inverseImageRingedTopos C J Y f)) :=
    Stacks.AlgebraicGeometry.RingedSite.unitsSheafι_mono _
  exact Iso.ext ((cancel_mono (Stacks.AlgebraicGeometry.RingedSite.unitsι (Stacks.AlgebraicGeometry.inverseImageRingedTopos C J Y f))).1
    (he'.trans (Stacks.AlgebraicGeometry.inverseImageUnitsIso_hom_comp_unitsι J Y f).symm))

/-- The structure map of the canonical morphism is, on underlying sheaves of sets, the
identification of the inverse image of the structure sheaf with the inverse-image structure
sheaf. -/
theorem _root_.Stacks.AlgebraicGeometry.inverseImageRingedToposHom_fSharpSet :
    Stacks.AlgebraicGeometry.RingedToposHom.fSharpSet (Stacks.AlgebraicGeometry.inverseImageRingedToposHom C J Y f) =
      (Stacks.AlgebraicGeometry.inverseImageForgetIso J Y f).hom := by
  refine (Stacks.AlgebraicGeometry.RingedToposHom.fSharpInverseImage_forget_homEquiv
    (Stacks.AlgebraicGeometry.inverseImageRingedToposHom C J Y f)).symm.trans ?_
  rw [Stacks.AlgebraicGeometry.inverseImageRingedToposHom_fSharpInverseImage]
  exact CategoryTheory.Functor.map_id _ _

/-- **Stacks 04KR: the canonical morphism is a morphism of locally ringed topoi.** Its structure
map on underlying sheaves of sets is an isomorphism, so its square of units subsheaves is
cartesian as soon as the comparison of units subsheaves exists. -/
@[stacks 04KR "canonical morphism of locally ringed topoi"]
theorem _root_.Stacks.AlgebraicGeometry.inverseImageRingedToposHom_isLocallyRinged :
    Stacks.AlgebraicGeometry.RingedToposHom.IsLocallyRinged (Stacks.AlgebraicGeometry.inverseImageRingedToposHom C J Y f) := by
  have hsharp := Stacks.AlgebraicGeometry.inverseImageRingedToposHom_fSharpSet J Y f
  refine ⟨(Stacks.AlgebraicGeometry.inverseImageUnitsIso J Y f).hom, ?_⟩
  have hcomm : CommSq ((Stacks.AlgebraicGeometry.inverseImageUnitsIso J Y f).hom)
      (f.inverseImage.map (Stacks.AlgebraicGeometry.RingedSite.unitsι Y))
      (Stacks.AlgebraicGeometry.RingedSite.unitsι (Stacks.AlgebraicGeometry.inverseImageRingedTopos C J Y f))
      (Stacks.AlgebraicGeometry.RingedToposHom.fSharpSet (Stacks.AlgebraicGeometry.inverseImageRingedToposHom C J Y f)) := by
    refine ⟨?_⟩
    rw [hsharp]
    exact Stacks.AlgebraicGeometry.inverseImageUnitsIso_hom_comp_unitsι J Y f
  have h₁ : IsIso ((Stacks.AlgebraicGeometry.inverseImageUnitsIso J Y f).hom) :=
    Iso.isIso_hom (Stacks.AlgebraicGeometry.inverseImageUnitsIso J Y f)
  have h₂ : IsIso (Stacks.AlgebraicGeometry.RingedToposHom.fSharpSet (Stacks.AlgebraicGeometry.inverseImageRingedToposHom C J Y f)) := by
    rw [hsharp]
    exact Iso.isIso_hom (Stacks.AlgebraicGeometry.inverseImageForgetIso J Y f)
  exact @IsPullback.of_horiz_isIso _ _ _ _ _ _ _ _ _ _ h₁ h₂ hcomm

end InverseImage

end AlgebraicGeometry

add_to_stacks 04KR "canonical ringed-topos morphism"
  Stacks.AlgebraicGeometry.inverseImageRingedToposHom

end
