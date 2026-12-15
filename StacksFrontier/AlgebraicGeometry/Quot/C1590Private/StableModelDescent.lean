module

public import StacksFrontier.AlgebraicGeometry.Quot.C1590Private.StabilizationMorphism
public import StacksFrontier.AlgebraicGeometry.Quot.C1590Private.StableModelExistsHom
public import StacksFrontier.AlgebraicGeometry.Quot.CurvesStack
public import StacksFrontier.CategoryTheory.Sites.InheritedTopology.Stack

/-!
# Étale descent of stable models

The existence half of the proof of Stacks 0E8A ends with a descent: a stable model of a prestable
family `X ⟶ S` exists étale locally on `S`, stable models are unique up to unique isomorphism, so
the local models carry a descent datum, which is effective because `Curves` is a stack (Stacks
0D52), and the local contractions glue. This file carries out that descent.

## Main definitions

* `AlgebraicGeometry.C1590Private.restrictX`: a chosen restriction of a family of curves along a
  morphism of the site to its base.
* `AlgebraicGeometry.C1590Private.restrictedModel`: the model induced on a restriction of the
  target of a model.
* `AlgebraicGeometry.C1590Private.modelDescentDatum`: the descent datum (Stacks 026C) of the
  targets of a family of local models, glued by the unique morphisms of models.

## Main results

* `AlgebraicGeometry.C1590Private.IsStableModel.hom_ext_of_baseMap`: a morphism of families out of
  the target of a stable model is determined by its base map and its composite with the
  contraction.
* `AlgebraicGeometry.C1590Private.compTo_eq_modelHom`: the canonical comparison of two restrictions
  is the morphism of the induced models.
* `AlgebraicGeometry.C1590Private.exists_glue_out`: morphisms out of the members of a covering of a
  family, compatible on overlaps, glue.
* `AlgebraicGeometry.C1590Private.exists_descent_of_models`: local models over a covering descend
  to a family `x` over the base with a contraction `X ⟶ x` and compatible morphisms from the
  local targets; the effectivity is Stacks 0D52.

The relation `R` is arbitrary here, subject to `AlgebraicGeometry.C1590Private.IsModelRelation`;
that the descended pair is again a stable model is local on the base and is proved separately.

## References

* [Stacks Project, Tag 0E8A](https://stacks.math.columbia.edu/tag/0E8A)
* [Stacks Project, Tag 0D52](https://stacks.math.columbia.edu/tag/0D52)
* [Stacks Project, Tag 026C](https://stacks.math.columbia.edu/tag/026C)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.C1590Private

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {hZ : B.Contains Stacks.AlgebraicGeometry.integerBase} {g : ℕ}

/-- **Morphisms out of a stable model are determined by the contraction.** Two morphisms of
families `ψ, ψ' : Y' ⟶ Y` out of the target of a stable model `c' : X' ⟶ Y'`, with the same base
map, which agree after composing with `c'`, are equal. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.IsStableModel.hom_ext_of_baseMap {X' Y' Y : Stacks.AlgebraicGeometry.CurveFamily B hZ} {b' : X'.base ⟶ Y'.base}
    {c' : X'.total ⟶ Y'.total} (h' : Stacks.AlgebraicGeometry.C1590Private.IsStableModel B hZ g b' c') {ψ ψ' : Y' ⟶ Y}
    (hb : ψ.baseMap = ψ'.baseMap) (hc : c' ≫ ψ.totalMap = c' ≫ ψ'.totalMap) : ψ = ψ' :=
  Stacks.AlgebraicGeometry.CurveFamily.Hom.ext hb (Stacks.AlgebraicGeometry.C1590Private.eq_of_comp_eq_of_isIso_structureSharp c' h'.isIso_structureSharp
    Y.toBase Y.proper.1 (by rw [ψ.cartesian.w, ψ'.cartesian.w, hb]) hc)

variable {R : ∀ X Y : Stacks.AlgebraicGeometry.CurveFamily B hZ, (X.base ⟶ Y.base) → (X.total ⟶ Y.total) → Prop}

/-- **A contraction onto a base change.** Given a model `c : X → Y` over `b`, a morphism of
families `φ : X' ⟶ X` and a morphism of families `ψ : Y' ⟶ Y` over `φ.baseMap ≫ b`, with `Y'` over
the base of `X'`, the base change of `c` is a contraction `X' → Y'` making `Y'` a model of `X'`. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.exists_contraction_of_hom (hR : Stacks.AlgebraicGeometry.C1590Private.IsModelRelation R) {X' X Y Y' : Stacks.AlgebraicGeometry.CurveFamily B hZ}
    (φ : X' ⟶ X) {b : X.base ⟶ Y.base} {c : X.total ⟶ Y.total} (hc : R X Y b c) (ψ : Y' ⟶ Y)
    (h : Y'.base = X'.base) (hψ : ψ.baseMap = eqToHom h ≫ φ.baseMap ≫ b) :
    ∃ c' : X'.total ⟶ Y'.total, c' ≫ ψ.totalMap = φ.totalMap ≫ c ∧
      R X' Y' (eqToHom h.symm) c' := by
  have hw : (φ.totalMap ≫ c) ≫ Y.toBase =
      (X'.toBase ≫ Stacks.AlgebraicGeometry.schemeSpaceMap (eqToHom h.symm)) ≫ Stacks.AlgebraicGeometry.schemeSpaceMap ψ.baseMap := by
    rw [Category.assoc, hR.w hc, ← Category.assoc, φ.cartesian.w, Category.assoc,
      Category.assoc, ← Stacks.AlgebraicGeometry.schemeSpaceMap_comp, ← Stacks.AlgebraicGeometry.schemeSpaceMap_comp, hψ, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp]
  refine ⟨ψ.cartesian.lift _ _ hw, ψ.cartesian.lift_fst _ _ hw, ?_⟩
  refine hR.baseChange φ ψ _ _ hc inferInstance ?_ (ψ.cartesian.lift_fst _ _ hw)
    (ψ.cartesian.lift_snd _ _ hw)
  rw [hψ, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-! ### Restrictions of a family and of its models -/

section Restrict

variable (X : Stacks.AlgebraicGeometry.CurveFamily B hZ)

/-- A chosen restriction of a family of curves `X` along a morphism `w : W ⟶ X.base`. -/
def _root_.Stacks.AlgebraicGeometry.C1590Private.restrictX {W : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ} (w : W ⟶ X.base) : Stacks.AlgebraicGeometry.CurveFamily B hZ :=
  (Stacks.AlgebraicGeometry.CurveFamily.exists_hom_baseMap_eq X w).choose

/-- The morphism from the chosen restriction. -/
def _root_.Stacks.AlgebraicGeometry.C1590Private.restrictXHom {W : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ} (w : W ⟶ X.base) : Stacks.AlgebraicGeometry.C1590Private.restrictX X w ⟶ X :=
  (Stacks.AlgebraicGeometry.CurveFamily.exists_hom_baseMap_eq X w).choose_spec.choose

/-- The base of the chosen restriction of `X` along `w : W ⟶ X.base` is `W`. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.restrictX_base {W : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ} (w : W ⟶ X.base) :
    (Stacks.AlgebraicGeometry.C1590Private.restrictX X w).base = W :=
  (Stacks.AlgebraicGeometry.CurveFamily.exists_hom_baseMap_eq X w).choose_spec.choose_spec.choose

/-- The base map of `restrictXHom X w` is `w`, up to the identification of bases. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.restrictXHom_baseMap {W : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ} (w : W ⟶ X.base) :
    (Stacks.AlgebraicGeometry.C1590Private.restrictXHom X w).baseMap = eqToHom (Stacks.AlgebraicGeometry.C1590Private.restrictX_base X w) ≫ w :=
  (Stacks.AlgebraicGeometry.CurveFamily.exists_hom_baseMap_eq X w).choose_spec.choose_spec.choose_spec

variable {X}

/-- The factorization of the chosen restriction of `X` along `w` through a morphism of families
`φ : Xi ⟶ X`, over a factorization `gi` of `w` through the base map of `φ`. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.existsUnique_factorX {Xi : Stacks.AlgebraicGeometry.CurveFamily B hZ} (φ : Xi ⟶ X) {W : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ}
    (w : W ⟶ X.base) (gi : W ⟶ Xi.base) (h : gi ≫ φ.baseMap = w) :
    ∃! κ : Stacks.AlgebraicGeometry.C1590Private.restrictX X w ⟶ Xi, κ.baseMap = eqToHom (Stacks.AlgebraicGeometry.C1590Private.restrictX_base X w) ≫ gi ∧
      κ ≫ φ = Stacks.AlgebraicGeometry.C1590Private.restrictXHom X w := by
  obtain ⟨κ, ⟨h₁, h₂⟩, h₃⟩ :=
    (Stacks.AlgebraicGeometry.CurveDeformation.curvesProjectionOver_isFiberedInGroupoids (B := B) (hZ := hZ)).unique_lift
      φ (Stacks.AlgebraicGeometry.C1590Private.restrictXHom X w) (eqToHom (Stacks.AlgebraicGeometry.C1590Private.restrictX_base X w) ≫ gi) (by
        change (eqToHom (Stacks.AlgebraicGeometry.C1590Private.restrictX_base X w) ≫ gi) ≫ φ.baseMap = (Stacks.AlgebraicGeometry.C1590Private.restrictXHom X w).baseMap
        rw [Stacks.AlgebraicGeometry.C1590Private.restrictXHom_baseMap, Category.assoc, h])
  exact ⟨κ, ⟨h₁, h₂⟩, fun κ' hκ' => h₃ κ' hκ'⟩

/-- The factorization of `existsUnique_factorX`. -/
def _root_.Stacks.AlgebraicGeometry.C1590Private.factorX {Xi : Stacks.AlgebraicGeometry.CurveFamily B hZ} (φ : Xi ⟶ X) {W : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ}
    (w : W ⟶ X.base) (gi : W ⟶ Xi.base) (h : gi ≫ φ.baseMap = w) : Stacks.AlgebraicGeometry.C1590Private.restrictX X w ⟶ Xi :=
  (Stacks.AlgebraicGeometry.C1590Private.existsUnique_factorX φ w gi h).exists.choose

/-- The base map of `factorX φ w gi h` is `gi`, up to the identification of bases. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.factorX_baseMap {Xi : Stacks.AlgebraicGeometry.CurveFamily B hZ} (φ : Xi ⟶ X) {W : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ}
    (w : W ⟶ X.base) (gi : W ⟶ Xi.base) (h : gi ≫ φ.baseMap = w) :
    (Stacks.AlgebraicGeometry.C1590Private.factorX φ w gi h).baseMap = eqToHom (Stacks.AlgebraicGeometry.C1590Private.restrictX_base X w) ≫ gi :=
  (Stacks.AlgebraicGeometry.C1590Private.existsUnique_factorX φ w gi h).exists.choose_spec.1

/-- The composite of `factorX φ w gi h` with `φ` is `restrictXHom X w`. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.factorX_comp {Xi : Stacks.AlgebraicGeometry.CurveFamily B hZ} (φ : Xi ⟶ X) {W : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ}
    (w : W ⟶ X.base) (gi : W ⟶ Xi.base) (h : gi ≫ φ.baseMap = w) :
    Stacks.AlgebraicGeometry.C1590Private.factorX φ w gi h ≫ φ = Stacks.AlgebraicGeometry.C1590Private.restrictXHom X w :=
  (Stacks.AlgebraicGeometry.C1590Private.existsUnique_factorX φ w gi h).exists.choose_spec.2

/-- A morphism with the base map and composite with `φ` of `factorX φ w gi h` is equal to it. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.factorX_unique {Xi : Stacks.AlgebraicGeometry.CurveFamily B hZ} (φ : Xi ⟶ X) {W : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ}
    (w : W ⟶ X.base) (gi : W ⟶ Xi.base) (h : gi ≫ φ.baseMap = w) (κ : Stacks.AlgebraicGeometry.C1590Private.restrictX X w ⟶ Xi)
    (h₁ : κ.baseMap = eqToHom (Stacks.AlgebraicGeometry.C1590Private.restrictX_base X w) ≫ gi) (h₂ : κ ≫ φ = Stacks.AlgebraicGeometry.C1590Private.restrictXHom X w) :
    κ = Stacks.AlgebraicGeometry.C1590Private.factorX φ w gi h :=
  (Stacks.AlgebraicGeometry.C1590Private.existsUnique_factorX φ w gi h).unique ⟨h₁, h₂⟩ (Stacks.AlgebraicGeometry.C1590Private.existsUnique_factorX φ w gi h).exists.choose_spec

end Restrict

/-! ### Models on restrictions -/

section RestrictModel

variable {X : Stacks.AlgebraicGeometry.CurveFamily B hZ}

/-- The base of a restriction, read as a family of curves. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.Restriction.hpt' {U V : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ} {f : V ⟶ U}
    {x : Stacks.AlgebraicGeometry.CurveFamily B hZ} {hx : (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ).obj x = U}
    (r : Stacks.CategoryTheory.Functor.Restriction (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ) f x hx) : r.pt.base = V :=
  r.hpt

/-- The base map of a restriction of an object over `U`. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.Restriction.baseMap_hom {U V : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ} {f : V ⟶ U}
    {x : Stacks.AlgebraicGeometry.CurveFamily B hZ} {hx : (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ).obj x = U}
    (r : Stacks.CategoryTheory.Functor.Restriction (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ) f x hx) (hx' : x.base = U) :
    r.hom.baseMap = eqToHom (Stacks.AlgebraicGeometry.C1590Private.Restriction.hpt' r) ≫ f ≫ eqToHom hx'.symm := by
  have := r.isHomLift
  have := IsHomLift.fac' (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ) (eqToHom r.hpt ≫ f ≫ eqToHom hx.symm) r.hom
  exact this.trans (by simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)

/-- The base of the target of a model, read through the projection to the site. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.Model.base_eq' {Xi : Stacks.AlgebraicGeometry.CurveFamily B hZ} (mi : Stacks.AlgebraicGeometry.C1590Private.Model R Xi) :
    (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ).obj mi.family = Xi.base :=
  mi.base_eq

/-- A restriction of the target of a model of `Xi`, along `gi : W ⟶ Xi.base`, is a model of the
chosen restriction of `X` along `w = gi ≫ φ.baseMap`. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.exists_restrictedContraction (hR : Stacks.AlgebraicGeometry.C1590Private.IsModelRelation R) {Xi : Stacks.AlgebraicGeometry.CurveFamily B hZ} (φ : Xi ⟶ X)
    (mi : Stacks.AlgebraicGeometry.C1590Private.Model R Xi)
    {W : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ} (w : W ⟶ X.base) (gi : W ⟶ Xi.base)
    (hgi : gi ≫ φ.baseMap = w)
    (r : Stacks.CategoryTheory.Functor.Restriction (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ) gi mi.family mi.base_eq') :
    ∃ c : (Stacks.AlgebraicGeometry.C1590Private.restrictX X w).total ⟶ r.pt.total,
      c ≫ r.hom.totalMap = (Stacks.AlgebraicGeometry.C1590Private.factorX φ w gi hgi).totalMap ≫ mi.contraction ∧
        R (Stacks.AlgebraicGeometry.C1590Private.restrictX X w) r.pt
          (eqToHom ((Stacks.AlgebraicGeometry.C1590Private.Restriction.hpt' r).trans (Stacks.AlgebraicGeometry.C1590Private.restrictX_base X w).symm).symm) c :=
  Stacks.AlgebraicGeometry.C1590Private.exists_contraction_of_hom hR (Stacks.AlgebraicGeometry.C1590Private.factorX φ w gi hgi) mi.isModel r.hom
    ((Stacks.AlgebraicGeometry.C1590Private.Restriction.hpt' r).trans (Stacks.AlgebraicGeometry.C1590Private.restrictX_base X w).symm) (by
      rw [Stacks.AlgebraicGeometry.C1590Private.Restriction.baseMap_hom r mi.base_eq, Stacks.AlgebraicGeometry.C1590Private.factorX_baseMap, Category.assoc,
          eqToHom_trans_assoc])

/-- The model of the chosen restriction of `X` on a restriction of the target of a model. -/
abbrev _root_.Stacks.AlgebraicGeometry.C1590Private.restrictedModel (hR : Stacks.AlgebraicGeometry.C1590Private.IsModelRelation R) {Xi : Stacks.AlgebraicGeometry.CurveFamily B hZ} (φ : Xi ⟶ X)
    (mi : Stacks.AlgebraicGeometry.C1590Private.Model R Xi)
    {W : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ} (w : W ⟶ X.base) (gi : W ⟶ Xi.base)
    (hgi : gi ≫ φ.baseMap = w)
    (r : Stacks.CategoryTheory.Functor.Restriction (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ) gi mi.family mi.base_eq') :
    Stacks.AlgebraicGeometry.C1590Private.Model R (Stacks.AlgebraicGeometry.C1590Private.restrictX X w) where
  family := r.pt
  base_eq := (Stacks.AlgebraicGeometry.C1590Private.Restriction.hpt' r).trans (Stacks.AlgebraicGeometry.C1590Private.restrictX_base X w).symm
  contraction := (Stacks.AlgebraicGeometry.C1590Private.exists_restrictedContraction hR φ mi w gi hgi r).choose
  isModel := (Stacks.AlgebraicGeometry.C1590Private.exists_restrictedContraction hR φ mi w gi hgi r).choose_spec.2

/-- The target of `restrictedModel hR φ mi w gi hgi r` is `r.pt`. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.restrictedModel_family (hR : Stacks.AlgebraicGeometry.C1590Private.IsModelRelation R) {Xi : Stacks.AlgebraicGeometry.CurveFamily B hZ} (φ : Xi ⟶ X)
    (mi : Stacks.AlgebraicGeometry.C1590Private.Model R Xi)
    {W : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ} (w : W ⟶ X.base) (gi : W ⟶ Xi.base)
    (hgi : gi ≫ φ.baseMap = w)
    (r : Stacks.CategoryTheory.Functor.Restriction (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ) gi mi.family mi.base_eq') :
    (Stacks.AlgebraicGeometry.C1590Private.restrictedModel hR φ mi w gi hgi r).family = r.pt := rfl

/-- The contraction of `restrictedModel hR φ mi w gi hgi r`, composed with the restriction
morphism, is the factorization through `φ` followed by the contraction of `mi`. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.restrictedModel_contraction (hR : Stacks.AlgebraicGeometry.C1590Private.IsModelRelation R) {Xi : Stacks.AlgebraicGeometry.CurveFamily B hZ} (φ : Xi ⟶ X)
    (mi : Stacks.AlgebraicGeometry.C1590Private.Model R Xi)
    {W : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ} (w : W ⟶ X.base) (gi : W ⟶ Xi.base)
    (hgi : gi ≫ φ.baseMap = w)
    (r : Stacks.CategoryTheory.Functor.Restriction (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ) gi mi.family mi.base_eq') :
    (Stacks.AlgebraicGeometry.C1590Private.restrictedModel hR φ mi w gi hgi r).contraction ≫ r.hom.totalMap =
      (Stacks.AlgebraicGeometry.C1590Private.factorX φ w gi hgi).totalMap ≫ mi.contraction :=
  (Stacks.AlgebraicGeometry.C1590Private.exists_restrictedContraction hR φ mi w gi hgi r).choose_spec.1

/-- The base map of the canonical comparison between two restrictions. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.Restriction.baseMap_compTo {W V U : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ} (g : W ⟶ V) (f : V ⟶ U)
    {h : W ⟶ U} (hh : h = g ≫ f) {x : Stacks.AlgebraicGeometry.CurveFamily B hZ}
    {hx : (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ).obj x = U}
    (xr : Stacks.CategoryTheory.Functor.Restriction (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ) f x hx)
    (xrW : Stacks.CategoryTheory.Functor.Restriction (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ) h x hx) :
    (Stacks.CategoryTheory.Functor.Restriction.compTo (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ) g f hh xr xrW).baseMap =
      eqToHom (Stacks.AlgebraicGeometry.C1590Private.Restriction.hpt' xrW) ≫ g ≫ eqToHom (Stacks.AlgebraicGeometry.C1590Private.Restriction.hpt' xr).symm := by
  have : (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ).IsHomLift (eqToHom xrW.hpt ≫ g ≫ eqToHom xr.hpt.symm)
      (Stacks.CategoryTheory.Functor.Restriction.compTo (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ) g f hh xr xrW) := by
    unfold Stacks.CategoryTheory.Functor.Restriction.compTo
    infer_instance
  have := IsHomLift.fac' (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ) (eqToHom xrW.hpt ≫ g ≫ eqToHom xr.hpt.symm)
    (Stacks.CategoryTheory.Functor.Restriction.compTo (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ) g f hh xr xrW)
  exact this.trans (by simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)

/-- The morphism between chosen restrictions of `X` over a morphism `g` of their bases. -/
def _root_.Stacks.AlgebraicGeometry.C1590Private.restrictXMap (X : Stacks.AlgebraicGeometry.CurveFamily B hZ) {W V : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ} {w : W ⟶ X.base}
    {w' : V ⟶ X.base} (g : W ⟶ V) (hg : g ≫ w' = w) : Stacks.AlgebraicGeometry.C1590Private.restrictX X w ⟶ Stacks.AlgebraicGeometry.C1590Private.restrictX X w' :=
  Stacks.AlgebraicGeometry.C1590Private.factorX (Stacks.AlgebraicGeometry.C1590Private.restrictXHom X w') w (g ≫ eqToHom (Stacks.AlgebraicGeometry.C1590Private.restrictX_base X w').symm) (by
    rw [Stacks.AlgebraicGeometry.C1590Private.restrictXHom_baseMap, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      hg])

/-- The base map of `restrictXMap X g hg` is `g`, up to the identification of bases. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.restrictXMap_baseMap (X : Stacks.AlgebraicGeometry.CurveFamily B hZ) {W V : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ}
    {w : W ⟶ X.base} {w' : V ⟶ X.base} (g : W ⟶ V) (hg : g ≫ w' = w) :
    (Stacks.AlgebraicGeometry.C1590Private.restrictXMap X g hg).baseMap =
      eqToHom (Stacks.AlgebraicGeometry.C1590Private.restrictX_base X w) ≫ g ≫ eqToHom (Stacks.AlgebraicGeometry.C1590Private.restrictX_base X w').symm :=
  Stacks.AlgebraicGeometry.C1590Private.factorX_baseMap _ _ _ _

/-- The composite of `restrictXMap X g hg` with `restrictXHom X w'` is `restrictXHom X w`. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.restrictXMap_comp (X : Stacks.AlgebraicGeometry.CurveFamily B hZ) {W V : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ}
    {w : W ⟶ X.base} {w' : V ⟶ X.base} (g : W ⟶ V) (hg : g ≫ w' = w) :
    Stacks.AlgebraicGeometry.C1590Private.restrictXMap X g hg ≫ Stacks.AlgebraicGeometry.C1590Private.restrictXHom X w' = Stacks.AlgebraicGeometry.C1590Private.restrictXHom X w :=
  Stacks.AlgebraicGeometry.C1590Private.factorX_comp _ _ _ _

/-- The factorizations through a morphism of families are compatible with the morphisms between
chosen restrictions. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.restrictXMap_comp_factorX {X Xi : Stacks.AlgebraicGeometry.CurveFamily B hZ} (φ : Xi ⟶ X)
    {W V : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ} {w : W ⟶ X.base} {w' : V ⟶ X.base} (g : W ⟶ V)
    (hg : g ≫ w' = w) (g' : V ⟶ Xi.base) (hg' : g' ≫ φ.baseMap = w') (h : W ⟶ Xi.base)
    (hh : h = g ≫ g') (hh' : h ≫ φ.baseMap = w) :
    Stacks.AlgebraicGeometry.C1590Private.restrictXMap X g hg ≫ Stacks.AlgebraicGeometry.C1590Private.factorX φ w' g' hg' = Stacks.AlgebraicGeometry.C1590Private.factorX φ w h hh' := by
  refine Stacks.AlgebraicGeometry.C1590Private.factorX_unique φ w h hh' _ ?_ ?_
  · change (Stacks.AlgebraicGeometry.C1590Private.restrictXMap X g hg).baseMap ≫ (Stacks.AlgebraicGeometry.C1590Private.factorX φ w' g' hg').baseMap = _
    rw [Stacks.AlgebraicGeometry.C1590Private.restrictXMap_baseMap, Stacks.AlgebraicGeometry.C1590Private.factorX_baseMap, hh]
    simp
  · rw [Category.assoc, Stacks.AlgebraicGeometry.C1590Private.factorX_comp, Stacks.AlgebraicGeometry.C1590Private.restrictXMap_comp]

/-- **The canonical comparison of restrictions is the morphism of models.** Between the models
induced on two restrictions of the target of a model, the canonical comparison of the two
restrictions is the morphism of models over the morphism of chosen restrictions of `X`. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.compTo_eq_modelHom (hR : Stacks.AlgebraicGeometry.C1590Private.IsModelRelation R) {X Xi : Stacks.AlgebraicGeometry.CurveFamily B hZ} (φ : Xi ⟶ X)
    (mi : Stacks.AlgebraicGeometry.C1590Private.Model R Xi) {W V : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ} {w : W ⟶ X.base} {w' : V ⟶ X.base}
    (g : W ⟶ V) (hg : g ≫ w' = w) (g' : V ⟶ Xi.base) (hg' : g' ≫ φ.baseMap = w')
    (h : W ⟶ Xi.base) (hh : h = g ≫ g') (hh' : h ≫ φ.baseMap = w)
    (r : Stacks.CategoryTheory.Functor.Restriction (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ) g' mi.family mi.base_eq')
    (rW : Stacks.CategoryTheory.Functor.Restriction (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ) h mi.family mi.base_eq') :
    Stacks.CategoryTheory.Functor.Restriction.compTo (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ) g g' hh r rW =
      Stacks.AlgebraicGeometry.C1590Private.modelHom hR (Stacks.AlgebraicGeometry.C1590Private.restrictXMap X g hg) (Stacks.AlgebraicGeometry.C1590Private.restrictedModel hR φ mi w h hh' rW)
        (Stacks.AlgebraicGeometry.C1590Private.restrictedModel hR φ mi w' g' hg' r) := by
  have hb : (Stacks.CategoryTheory.Functor.Restriction.compTo (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ) g g' hh r rW).baseMap =
      eqToHom (Stacks.AlgebraicGeometry.C1590Private.restrictedModel hR φ mi w h hh' rW).base_eq ≫ (Stacks.AlgebraicGeometry.C1590Private.restrictXMap X g hg).baseMap ≫
        eqToHom (Stacks.AlgebraicGeometry.C1590Private.restrictedModel hR φ mi w' g' hg' r).base_eq.symm := by
    rw [Stacks.AlgebraicGeometry.C1590Private.Restriction.baseMap_compTo, Stacks.AlgebraicGeometry.C1590Private.restrictXMap_baseMap]
    simp only [eqToHom_trans, eqToHom_trans_assoc, Category.assoc]
  refine (Stacks.AlgebraicGeometry.C1590Private.modelHom_unique hR (Stacks.AlgebraicGeometry.C1590Private.restrictXMap X g hg) (Stacks.AlgebraicGeometry.C1590Private.restrictedModel hR φ mi w h hh' rW)
    (Stacks.AlgebraicGeometry.C1590Private.restrictedModel hR φ mi w' g' hg' r) _ hb ?_)
  apply r.hom.cartesian.hom_ext
  · have h1 := congrArg Stacks.AlgebraicGeometry.CurveFamily.Hom.totalMap
      (Stacks.CategoryTheory.Functor.Restriction.compTo_hom (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ) g g' hh r rW)
    change _ ≫ r.hom.totalMap = rW.hom.totalMap at h1
    rw [Category.assoc, h1, Category.assoc, Stacks.AlgebraicGeometry.C1590Private.restrictedModel_contraction,
      Stacks.AlgebraicGeometry.C1590Private.restrictedModel_contraction, ← Category.assoc, ← Stacks.AlgebraicGeometry.C1590Private.curveFamily_comp_totalMap,
      Stacks.AlgebraicGeometry.C1590Private.restrictXMap_comp_factorX φ g hg g' hg' h hh hh']
  · rw [Category.assoc, (Stacks.CategoryTheory.Functor.Restriction.compTo (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ) g g' hh r
      rW).cartesian.w, ← Category.assoc, hR.w (Stacks.AlgebraicGeometry.C1590Private.restrictedModel hR φ mi w h hh' rW).isModel,
      Category.assoc, Category.assoc, hR.w (Stacks.AlgebraicGeometry.C1590Private.restrictedModel hR φ mi w' g' hg' r).isModel,
      ← Category.assoc (Stacks.AlgebraicGeometry.C1590Private.restrictXMap X g hg).totalMap, (Stacks.AlgebraicGeometry.C1590Private.restrictXMap X g hg).cartesian.w,
      Category.assoc, ← Stacks.AlgebraicGeometry.schemeSpaceMap_comp, ← Stacks.AlgebraicGeometry.schemeSpaceMap_comp, hb]
    simp

end RestrictModel

/-! ### Morphisms of models over identities -/

section ModelHomId

/-- A morphism of models over `𝟙 X'` followed by one over `σ` is the morphism of models over
`σ`. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.modelHom_id_comp (hR : Stacks.AlgebraicGeometry.C1590Private.IsModelRelation R) {X' X : Stacks.AlgebraicGeometry.CurveFamily B hZ} (σ : X' ⟶ X)
    (m₁ m₂ : Stacks.AlgebraicGeometry.C1590Private.Model R X') (n : Stacks.AlgebraicGeometry.C1590Private.Model R X) :
    Stacks.AlgebraicGeometry.C1590Private.modelHom hR (𝟙 X') m₁ m₂ ≫ Stacks.AlgebraicGeometry.C1590Private.modelHom hR σ m₂ n = Stacks.AlgebraicGeometry.C1590Private.modelHom hR σ m₁ n := by
  rw [← Stacks.AlgebraicGeometry.C1590Private.modelHom_comp, Category.id_comp]

/-- A morphism of models over `σ` followed by one over `𝟙 X` is the morphism of models over `σ`. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.modelHom_comp_id (hR : Stacks.AlgebraicGeometry.C1590Private.IsModelRelation R) {X' X : Stacks.AlgebraicGeometry.CurveFamily B hZ} (σ : X' ⟶ X)
    (m : Stacks.AlgebraicGeometry.C1590Private.Model R X') (n₁ n₂ : Stacks.AlgebraicGeometry.C1590Private.Model R X) :
    Stacks.AlgebraicGeometry.C1590Private.modelHom hR σ m n₁ ≫ Stacks.AlgebraicGeometry.C1590Private.modelHom hR (𝟙 X) n₁ n₂ = Stacks.AlgebraicGeometry.C1590Private.modelHom hR σ m n₂ := by
  rw [← Stacks.AlgebraicGeometry.C1590Private.modelHom_comp, Category.comp_id]

/-- A morphism of models over the identity is an isomorphism. -/
instance _root_.Stacks.AlgebraicGeometry.C1590Private.isIso_modelHom_id (hR : Stacks.AlgebraicGeometry.C1590Private.IsModelRelation R) {X : Stacks.AlgebraicGeometry.CurveFamily B hZ} (m m' : Stacks.AlgebraicGeometry.C1590Private.Model R X) :
    IsIso (Stacks.AlgebraicGeometry.C1590Private.modelHom hR (𝟙 X) m m') :=
  ⟨Stacks.AlgebraicGeometry.C1590Private.modelHom hR (𝟙 X) m' m, by rw [Stacks.AlgebraicGeometry.C1590Private.modelHom_id_comp, Stacks.AlgebraicGeometry.C1590Private.modelHom_id],
    by rw [Stacks.AlgebraicGeometry.C1590Private.modelHom_id_comp, Stacks.AlgebraicGeometry.C1590Private.modelHom_id]⟩

/-- A morphism of models over the identity is a morphism of the fibre over the base. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.fibreHom_modelHom_id (hR : Stacks.AlgebraicGeometry.C1590Private.IsModelRelation R) {X : Stacks.AlgebraicGeometry.CurveFamily B hZ} (m m' : Stacks.AlgebraicGeometry.C1590Private.Model R X)
    {U : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ} (h : (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ).obj m.family = U)
    (h' : (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ).obj m'.family = U) :
    Stacks.CategoryTheory.Functor.FibreHom (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ) m.family m'.family h h'
      (Stacks.AlgebraicGeometry.C1590Private.modelHom hR (𝟙 X) m m') := by
  refine IsHomLift.of_fac' _ _ _ rfl rfl ?_
  change (Stacks.AlgebraicGeometry.C1590Private.modelHom hR (𝟙 X) m m').baseMap = _
  rw [Stacks.AlgebraicGeometry.C1590Private.modelHom_baseMap]
  simp only [Category.id_comp, eqToHom_trans, eqToHom_refl, Category.comp_id,
    Stacks.AlgebraicGeometry.C1590Private.curveFamily_id_baseMap]
  rfl

end ModelHomId

/-! ### The descent datum of a family of local models -/

section DescentDatum

variable (hR : Stacks.AlgebraicGeometry.C1590Private.IsModelRelation R) {X : Stacks.AlgebraicGeometry.CurveFamily B hZ} {ι : Type*} (Xi : ι → Stacks.AlgebraicGeometry.CurveFamily B hZ)
  (φ : ∀ i, Xi i ⟶ X) (m : ∀ i, Stacks.AlgebraicGeometry.C1590Private.Model R (Xi i))

local notation "𝓟" => Stacks.AlgebraicGeometry.curvesProjectionOver B hZ

/-- The overlap `Vᵢ ×_S Vⱼ`. -/
abbrev _root_.Stacks.AlgebraicGeometry.C1590Private.ovl (i j : ι) : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ := pullback (φ i).baseMap (φ j).baseMap

/-- The triple overlap `(Vᵢ ×_S Vⱼ) ×_{Vⱼ} (Vⱼ ×_S Vₖ)`. -/
abbrev _root_.Stacks.AlgebraicGeometry.C1590Private.tri (i j k : ι) : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ :=
  pullback (pullback.snd (φ i).baseMap (φ j).baseMap) (pullback.fst (φ j).baseMap (φ k).baseMap)

/-- The first projection of the triple overlap to `Vᵢ`. -/
abbrev _root_.Stacks.AlgebraicGeometry.C1590Private.q₁ (i j k : ι) : Stacks.AlgebraicGeometry.C1590Private.tri Xi φ i j k ⟶ (Xi i).base :=
  pullback.fst _ _ ≫ pullback.fst (φ i).baseMap (φ j).baseMap

/-- The projection of the triple overlap to `Vⱼ`. -/
abbrev _root_.Stacks.AlgebraicGeometry.C1590Private.q₂ (i j k : ι) : Stacks.AlgebraicGeometry.C1590Private.tri Xi φ i j k ⟶ (Xi j).base :=
  pullback.fst _ _ ≫ pullback.snd (φ i).baseMap (φ j).baseMap

/-- The projection of the triple overlap to `Vₖ`. -/
abbrev _root_.Stacks.AlgebraicGeometry.C1590Private.q₃ (i j k : ι) : Stacks.AlgebraicGeometry.C1590Private.tri Xi φ i j k ⟶ (Xi k).base :=
  pullback.snd _ _ ≫ pullback.snd (φ j).baseMap (φ k).baseMap

/-- The morphism from the overlap to `S`. -/
abbrev _root_.Stacks.AlgebraicGeometry.C1590Private.wOvl (i j : ι) : Stacks.AlgebraicGeometry.C1590Private.ovl Xi φ i j ⟶ X.base :=
  pullback.fst (φ i).baseMap (φ j).baseMap ≫ (φ i).baseMap

/-- The morphism from the triple overlap to `S`. -/
abbrev _root_.Stacks.AlgebraicGeometry.C1590Private.wTri (i j k : ι) : Stacks.AlgebraicGeometry.C1590Private.tri Xi φ i j k ⟶ X.base := Stacks.AlgebraicGeometry.C1590Private.q₁ Xi φ i j k ≫ (φ i).baseMap

/-- The projection `q₂` followed by `φⱼ` is the morphism from the triple overlap to `S`. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.q₂_comp (i j k : ι) : Stacks.AlgebraicGeometry.C1590Private.q₂ Xi φ i j k ≫ (φ j).baseMap = Stacks.AlgebraicGeometry.C1590Private.wTri Xi φ i j k := by
  simp only [Stacks.AlgebraicGeometry.C1590Private.q₂, Stacks.AlgebraicGeometry.C1590Private.wTri, Stacks.AlgebraicGeometry.C1590Private.q₁, Category.assoc]
  rw [pullback.condition]

/-- The projection `q₃` followed by `φₖ` is the morphism from the triple overlap to `S`. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.q₃_comp (i j k : ι) : Stacks.AlgebraicGeometry.C1590Private.q₃ Xi φ i j k ≫ (φ k).baseMap = Stacks.AlgebraicGeometry.C1590Private.wTri Xi φ i j k := by
  rw [← Stacks.AlgebraicGeometry.C1590Private.q₂_comp]
  simp only [Stacks.AlgebraicGeometry.C1590Private.q₃, Stacks.AlgebraicGeometry.C1590Private.q₂, Category.assoc]
  have e₁ : pullback.snd (φ j).baseMap (φ k).baseMap ≫ (φ k).baseMap =
      pullback.fst (φ j).baseMap (φ k).baseMap ≫ (φ j).baseMap := pullback.condition.symm
  have e₂ : pullback.snd (pullback.snd (φ i).baseMap (φ j).baseMap)
      (pullback.fst (φ j).baseMap (φ k).baseMap) ≫ pullback.fst (φ j).baseMap (φ k).baseMap =
      pullback.fst (pullback.snd (φ i).baseMap (φ j).baseMap)
        (pullback.fst (φ j).baseMap (φ k).baseMap) ≫ pullback.snd (φ i).baseMap (φ j).baseMap :=
    pullback.condition.symm
  rw [e₁, ← Category.assoc, e₂, Category.assoc]

/-- The second projection of the overlap followed by `φⱼ` is the morphism from the overlap to
`S`. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.snd_comp_ovl (i j : ι) :
    pullback.snd (φ i).baseMap (φ j).baseMap ≫ (φ j).baseMap = Stacks.AlgebraicGeometry.C1590Private.wOvl Xi φ i j :=
  pullback.condition.symm

/-- The first projection of the triple overlap to `Vᵢ ×_S Vⱼ` commutes with the morphisms to
`S`. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.fst_comp_wOvl (i j k : ι) :
    pullback.fst (pullback.snd (φ i).baseMap (φ j).baseMap)
      (pullback.fst (φ j).baseMap (φ k).baseMap) ≫ Stacks.AlgebraicGeometry.C1590Private.wOvl Xi φ i j = Stacks.AlgebraicGeometry.C1590Private.wTri Xi φ i j k := by
  simp only [Stacks.AlgebraicGeometry.C1590Private.wOvl, Stacks.AlgebraicGeometry.C1590Private.wTri, Stacks.AlgebraicGeometry.C1590Private.q₁, Category.assoc]

/-- The second projection of the triple overlap to `Vⱼ ×_S Vₖ` commutes with the morphisms to
`S`. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.snd_comp_wOvl (i j k : ι) :
    pullback.snd (pullback.snd (φ i).baseMap (φ j).baseMap)
      (pullback.fst (φ j).baseMap (φ k).baseMap) ≫ Stacks.AlgebraicGeometry.C1590Private.wOvl Xi φ j k = Stacks.AlgebraicGeometry.C1590Private.wTri Xi φ i j k := by
  rw [← Stacks.AlgebraicGeometry.C1590Private.q₂_comp]
  simp only [Stacks.AlgebraicGeometry.C1590Private.wOvl, Stacks.AlgebraicGeometry.C1590Private.q₂, Category.assoc]
  rw [← Category.assoc, ← pullback.condition, Category.assoc]

/-- The projections `q₁` and `q₃` of the triple overlap agree over `S`. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.s₁₃_cond (i j k : ι) : Stacks.AlgebraicGeometry.C1590Private.q₁ Xi φ i j k ≫ (φ i).baseMap = Stacks.AlgebraicGeometry.C1590Private.q₃ Xi φ i j k ≫ (φ k).baseMap :=
  (Stacks.AlgebraicGeometry.C1590Private.q₃_comp Xi φ i j k).symm

/-- The comparison from the triple overlap to the overlap of the first and the last members. -/
abbrev _root_.Stacks.AlgebraicGeometry.C1590Private.s₁₃ (i j k : ι) : Stacks.AlgebraicGeometry.C1590Private.tri Xi φ i j k ⟶ Stacks.AlgebraicGeometry.C1590Private.ovl Xi φ i k :=
  pullback.lift (Stacks.AlgebraicGeometry.C1590Private.q₁ Xi φ i j k) (Stacks.AlgebraicGeometry.C1590Private.q₃ Xi φ i j k) (Stacks.AlgebraicGeometry.C1590Private.s₁₃_cond Xi φ i j k)

/-- The comparison `s₁₃` commutes with the morphisms to `S`. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.s₁₃_comp_wOvl (i j k : ι) : Stacks.AlgebraicGeometry.C1590Private.s₁₃ Xi φ i j k ≫ Stacks.AlgebraicGeometry.C1590Private.wOvl Xi φ i k = Stacks.AlgebraicGeometry.C1590Private.wTri Xi φ i j k := by
  rw [Stacks.AlgebraicGeometry.C1590Private.wOvl, ← Category.assoc, pullback.lift_fst]

variable (hp : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ)))

/-- The restriction of `Yᵢ` to the overlap. -/
abbrev _root_.Stacks.AlgebraicGeometry.C1590Private.resA (i j : ι) := Stacks.CategoryTheory.Functor.Restriction.ofIsFiberedInGroupoids 𝓟 hp
  (pullback.fst (φ i).baseMap (φ j).baseMap) (m i).family (m i).base_eq'

/-- The restriction of `Yⱼ` to the overlap. -/
abbrev _root_.Stacks.AlgebraicGeometry.C1590Private.resB (i j : ι) := Stacks.CategoryTheory.Functor.Restriction.ofIsFiberedInGroupoids 𝓟 hp
  (pullback.snd (φ i).baseMap (φ j).baseMap) (m j).family (m j).base_eq'

/-- The restriction of `Yᵢ` to the triple overlap. -/
abbrev _root_.Stacks.AlgebraicGeometry.C1590Private.res₁ (i j k : ι) := Stacks.CategoryTheory.Functor.Restriction.ofIsFiberedInGroupoids 𝓟 hp
  (Stacks.AlgebraicGeometry.C1590Private.q₁ Xi φ i j k) (m i).family (m i).base_eq'

/-- The restriction of `Yⱼ` to the triple overlap. -/
abbrev _root_.Stacks.AlgebraicGeometry.C1590Private.res₂ (i j k : ι) := Stacks.CategoryTheory.Functor.Restriction.ofIsFiberedInGroupoids 𝓟 hp
  (Stacks.AlgebraicGeometry.C1590Private.q₂ Xi φ i j k) (m j).family (m j).base_eq'

/-- The restriction of `Yₖ` to the triple overlap. -/
abbrev _root_.Stacks.AlgebraicGeometry.C1590Private.res₃ (i j k : ι) := Stacks.CategoryTheory.Functor.Restriction.ofIsFiberedInGroupoids 𝓟 hp
  (Stacks.AlgebraicGeometry.C1590Private.q₃ Xi φ i j k) (m k).family (m k).base_eq'

/-- The model on the restriction of `Yᵢ` to the overlap. -/
abbrev _root_.Stacks.AlgebraicGeometry.C1590Private.MA (i j : ι) := Stacks.AlgebraicGeometry.C1590Private.restrictedModel hR (φ i) (m i) (Stacks.AlgebraicGeometry.C1590Private.wOvl Xi φ i j) _ rfl (Stacks.AlgebraicGeometry.C1590Private.resA Xi φ m hp i j)

/-- The model on the restriction of `Yⱼ` to the overlap. -/
abbrev _root_.Stacks.AlgebraicGeometry.C1590Private.MB (i j : ι) :=
  Stacks.AlgebraicGeometry.C1590Private.restrictedModel hR (φ j) (m j) (Stacks.AlgebraicGeometry.C1590Private.wOvl Xi φ i j) _ (Stacks.AlgebraicGeometry.C1590Private.snd_comp_ovl Xi φ i j) (Stacks.AlgebraicGeometry.C1590Private.resB Xi φ m hp i j)

/-- The model on the restriction of `Yᵢ` to the triple overlap. -/
abbrev _root_.Stacks.AlgebraicGeometry.C1590Private.M₁ (i j k : ι) :=
  Stacks.AlgebraicGeometry.C1590Private.restrictedModel hR (φ i) (m i) (Stacks.AlgebraicGeometry.C1590Private.wTri Xi φ i j k) _ rfl (Stacks.AlgebraicGeometry.C1590Private.res₁ Xi φ m hp i j k)

/-- The model on the restriction of `Yⱼ` to the triple overlap. -/
abbrev _root_.Stacks.AlgebraicGeometry.C1590Private.M₂ (i j k : ι) :=
  Stacks.AlgebraicGeometry.C1590Private.restrictedModel hR (φ j) (m j) (Stacks.AlgebraicGeometry.C1590Private.wTri Xi φ i j k) _ (Stacks.AlgebraicGeometry.C1590Private.q₂_comp Xi φ i j k) (Stacks.AlgebraicGeometry.C1590Private.res₂ Xi φ m hp i j k)

/-- The model on the restriction of `Yₖ` to the triple overlap. -/
abbrev _root_.Stacks.AlgebraicGeometry.C1590Private.M₃ (i j k : ι) :=
  Stacks.AlgebraicGeometry.C1590Private.restrictedModel hR (φ k) (m k) (Stacks.AlgebraicGeometry.C1590Private.wTri Xi φ i j k) _ (Stacks.AlgebraicGeometry.C1590Private.q₃_comp Xi φ i j k) (Stacks.AlgebraicGeometry.C1590Private.res₃ Xi φ m hp i j k)

/-- The morphism of models from `Yᵢ` to `Yⱼ` on the triple overlap is the restriction of the one on
`Vᵢ ×_S Vⱼ`. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.restr₁₂ (i j k : ι) :
    Stacks.AlgebraicGeometry.C1590Private.modelHom hR (𝟙 _) (Stacks.AlgebraicGeometry.C1590Private.M₁ hR Xi φ m hp i j k) (Stacks.AlgebraicGeometry.C1590Private.M₂ hR Xi φ m hp i j k) ≫
        Stacks.CategoryTheory.Functor.Restriction.compTo 𝓟 (pullback.fst _ _)
          (pullback.snd (φ i).baseMap (φ j).baseMap) rfl (Stacks.AlgebraicGeometry.C1590Private.resB Xi φ m hp i j)
          (Stacks.AlgebraicGeometry.C1590Private.res₂ Xi φ m hp i j k) =
      Stacks.CategoryTheory.Functor.Restriction.compTo 𝓟 (pullback.fst _ _)
          (pullback.fst (φ i).baseMap (φ j).baseMap) rfl (Stacks.AlgebraicGeometry.C1590Private.resA Xi φ m hp i j)
          (Stacks.AlgebraicGeometry.C1590Private.res₁ Xi φ m hp i j k) ≫
        Stacks.AlgebraicGeometry.C1590Private.modelHom hR (𝟙 _) (Stacks.AlgebraicGeometry.C1590Private.MA hR Xi φ m hp i j) (Stacks.AlgebraicGeometry.C1590Private.MB hR Xi φ m hp i j) := by
  rw [Stacks.AlgebraicGeometry.C1590Private.compTo_eq_modelHom hR (φ j) (m j) _ (Stacks.AlgebraicGeometry.C1590Private.fst_comp_wOvl Xi φ i j k) _ (Stacks.AlgebraicGeometry.C1590Private.snd_comp_ovl Xi φ i j)
      (Stacks.AlgebraicGeometry.C1590Private.q₂ Xi φ i j k) rfl (Stacks.AlgebraicGeometry.C1590Private.q₂_comp Xi φ i j k),
    Stacks.AlgebraicGeometry.C1590Private.compTo_eq_modelHom hR (φ i) (m i) _ (Stacks.AlgebraicGeometry.C1590Private.fst_comp_wOvl Xi φ i j k) _ rfl (Stacks.AlgebraicGeometry.C1590Private.q₁ Xi φ i j k) rfl rfl,
    Stacks.AlgebraicGeometry.C1590Private.modelHom_id_comp, Stacks.AlgebraicGeometry.C1590Private.modelHom_comp_id]

/-- The morphism of models from `Yⱼ` to `Yₖ` on the triple overlap is the restriction of the one on
`Vⱼ ×_S Vₖ`. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.restr₂₃ (i j k : ι) (h₁ : Stacks.AlgebraicGeometry.C1590Private.q₂ Xi φ i j k = pullback.snd _ _ ≫
      pullback.fst (φ j).baseMap (φ k).baseMap) :
    Stacks.AlgebraicGeometry.C1590Private.modelHom hR (𝟙 _) (Stacks.AlgebraicGeometry.C1590Private.M₂ hR Xi φ m hp i j k) (Stacks.AlgebraicGeometry.C1590Private.M₃ hR Xi φ m hp i j k) ≫
        Stacks.CategoryTheory.Functor.Restriction.compTo 𝓟 (pullback.snd _ _)
          (pullback.snd (φ j).baseMap (φ k).baseMap) rfl (Stacks.AlgebraicGeometry.C1590Private.resB Xi φ m hp j k)
          (Stacks.AlgebraicGeometry.C1590Private.res₃ Xi φ m hp i j k) =
      Stacks.CategoryTheory.Functor.Restriction.compTo 𝓟 (pullback.snd _ _)
          (pullback.fst (φ j).baseMap (φ k).baseMap) h₁ (Stacks.AlgebraicGeometry.C1590Private.resA Xi φ m hp j k)
          (Stacks.AlgebraicGeometry.C1590Private.res₂ Xi φ m hp i j k) ≫
        Stacks.AlgebraicGeometry.C1590Private.modelHom hR (𝟙 _) (Stacks.AlgebraicGeometry.C1590Private.MA hR Xi φ m hp j k) (Stacks.AlgebraicGeometry.C1590Private.MB hR Xi φ m hp j k) := by
  rw [Stacks.AlgebraicGeometry.C1590Private.compTo_eq_modelHom hR (φ k) (m k) _ (Stacks.AlgebraicGeometry.C1590Private.snd_comp_wOvl Xi φ i j k) _ (Stacks.AlgebraicGeometry.C1590Private.snd_comp_ovl Xi φ j k)
      (Stacks.AlgebraicGeometry.C1590Private.q₃ Xi φ i j k) rfl (Stacks.AlgebraicGeometry.C1590Private.q₃_comp Xi φ i j k),
    Stacks.AlgebraicGeometry.C1590Private.compTo_eq_modelHom hR (φ j) (m j) _ (Stacks.AlgebraicGeometry.C1590Private.snd_comp_wOvl Xi φ i j k) _ rfl (Stacks.AlgebraicGeometry.C1590Private.q₂ Xi φ i j k) h₁
      (Stacks.AlgebraicGeometry.C1590Private.q₂_comp Xi φ i j k),
    Stacks.AlgebraicGeometry.C1590Private.modelHom_id_comp, Stacks.AlgebraicGeometry.C1590Private.modelHom_comp_id]

/-- The morphism of models from `Yᵢ` to `Yₖ` on the triple overlap is the restriction of the one on
`Vᵢ ×_S Vₖ`. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.restr₁₃ (i j k : ι) (h₁ : Stacks.AlgebraicGeometry.C1590Private.q₁ Xi φ i j k = Stacks.AlgebraicGeometry.C1590Private.s₁₃ Xi φ i j k ≫ pullback.fst _ _)
    (h₃ : Stacks.AlgebraicGeometry.C1590Private.q₃ Xi φ i j k = Stacks.AlgebraicGeometry.C1590Private.s₁₃ Xi φ i j k ≫ pullback.snd _ _) :
    Stacks.AlgebraicGeometry.C1590Private.modelHom hR (𝟙 _) (Stacks.AlgebraicGeometry.C1590Private.M₁ hR Xi φ m hp i j k) (Stacks.AlgebraicGeometry.C1590Private.M₃ hR Xi φ m hp i j k) ≫
        Stacks.CategoryTheory.Functor.Restriction.compTo 𝓟 (Stacks.AlgebraicGeometry.C1590Private.s₁₃ Xi φ i j k)
          (pullback.snd (φ i).baseMap (φ k).baseMap) h₃ (Stacks.AlgebraicGeometry.C1590Private.resB Xi φ m hp i k)
          (Stacks.AlgebraicGeometry.C1590Private.res₃ Xi φ m hp i j k) =
      Stacks.CategoryTheory.Functor.Restriction.compTo 𝓟 (Stacks.AlgebraicGeometry.C1590Private.s₁₃ Xi φ i j k)
          (pullback.fst (φ i).baseMap (φ k).baseMap) h₁ (Stacks.AlgebraicGeometry.C1590Private.resA Xi φ m hp i k)
          (Stacks.AlgebraicGeometry.C1590Private.res₁ Xi φ m hp i j k) ≫
        Stacks.AlgebraicGeometry.C1590Private.modelHom hR (𝟙 _) (Stacks.AlgebraicGeometry.C1590Private.MA hR Xi φ m hp i k) (Stacks.AlgebraicGeometry.C1590Private.MB hR Xi φ m hp i k) := by
  rw [Stacks.AlgebraicGeometry.C1590Private.compTo_eq_modelHom hR (φ k) (m k) _ (Stacks.AlgebraicGeometry.C1590Private.s₁₃_comp_wOvl Xi φ i j k) _ (Stacks.AlgebraicGeometry.C1590Private.snd_comp_ovl Xi φ i k)
      (Stacks.AlgebraicGeometry.C1590Private.q₃ Xi φ i j k) h₃ (Stacks.AlgebraicGeometry.C1590Private.q₃_comp Xi φ i j k),
    Stacks.AlgebraicGeometry.C1590Private.compTo_eq_modelHom hR (φ i) (m i) _ (Stacks.AlgebraicGeometry.C1590Private.s₁₃_comp_wOvl Xi φ i j k) _ rfl (Stacks.AlgebraicGeometry.C1590Private.q₁ Xi φ i j k) h₁ rfl,
    Stacks.AlgebraicGeometry.C1590Private.modelHom_id_comp, Stacks.AlgebraicGeometry.C1590Private.modelHom_comp_id]

/-- **The descent datum of a family of local models.** The targets of the local models, glued over
the overlaps by the unique morphisms of models. -/
def _root_.Stacks.AlgebraicGeometry.C1590Private.modelDescentDatum :
    Stacks.CategoryTheory.Functor.DescentDatum 𝓟 (fun i => (Xi i).base) (fun i => (φ i).baseMap) (Stacks.AlgebraicGeometry.C1590Private.ovl Xi φ)
      (fun _ _ => pullback.fst _ _) (fun _ _ => pullback.snd _ _)
      (fun _ _ => IsPullback.of_hasPullback _ _) (Stacks.AlgebraicGeometry.C1590Private.tri Xi φ)
      (fun _ _ _ => pullback.fst _ _) (fun _ _ _ => pullback.snd _ _)
      (fun _ _ _ => IsPullback.of_hasPullback _ _) (Stacks.AlgebraicGeometry.C1590Private.q₁ Xi φ) (Stacks.AlgebraicGeometry.C1590Private.q₂ Xi φ) (Stacks.AlgebraicGeometry.C1590Private.q₃ Xi φ)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) where
  x i := (m i).family
  hx i := (m i).base_eq'
  xrij i j := Stacks.AlgebraicGeometry.C1590Private.resA Xi φ m hp i j
  xrji i j := Stacks.AlgebraicGeometry.C1590Private.resB Xi φ m hp i j
  φ i j := Stacks.AlgebraicGeometry.C1590Private.modelHom hR (𝟙 _) (Stacks.AlgebraicGeometry.C1590Private.MA hR Xi φ m hp i j) (Stacks.AlgebraicGeometry.C1590Private.MB hR Xi φ m hp i j)
  φ_fibreHom i j :=
    Stacks.AlgebraicGeometry.C1590Private.fibreHom_modelHom_id hR (Stacks.AlgebraicGeometry.C1590Private.MA hR Xi φ m hp i j) (Stacks.AlgebraicGeometry.C1590Private.MB hR Xi φ m hp i j) _ _
  φ_iso i j := Stacks.AlgebraicGeometry.C1590Private.isIso_modelHom_id hR (Stacks.AlgebraicGeometry.C1590Private.MA hR Xi φ m hp i j) (Stacks.AlgebraicGeometry.C1590Private.MB hR Xi φ m hp i j)
  wi i j k := Stacks.AlgebraicGeometry.C1590Private.res₁ Xi φ m hp i j k
  wj i j k := Stacks.AlgebraicGeometry.C1590Private.res₂ Xi φ m hp i j k
  wk i j k := Stacks.AlgebraicGeometry.C1590Private.res₃ Xi φ m hp i j k
  αij i j k := Stacks.AlgebraicGeometry.C1590Private.modelHom hR (𝟙 _) (Stacks.AlgebraicGeometry.C1590Private.M₁ hR Xi φ m hp i j k) (Stacks.AlgebraicGeometry.C1590Private.M₂ hR Xi φ m hp i j k)
  αjk i j k := Stacks.AlgebraicGeometry.C1590Private.modelHom hR (𝟙 _) (Stacks.AlgebraicGeometry.C1590Private.M₂ hR Xi φ m hp i j k) (Stacks.AlgebraicGeometry.C1590Private.M₃ hR Xi φ m hp i j k)
  αik i j k := Stacks.AlgebraicGeometry.C1590Private.modelHom hR (𝟙 _) (Stacks.AlgebraicGeometry.C1590Private.M₁ hR Xi φ m hp i j k) (Stacks.AlgebraicGeometry.C1590Private.M₃ hR Xi φ m hp i j k)
  αij_restr i j k := Stacks.AlgebraicGeometry.C1590Private.restr₁₂ hR Xi φ m hp i j k
  αjk_restr i j k := Stacks.AlgebraicGeometry.C1590Private.restr₂₃ hR Xi φ m hp i j k _
  s₁₃ i j k := Stacks.AlgebraicGeometry.C1590Private.s₁₃ Xi φ i j k
  hs₁₃₁ _ _ _ := pullback.lift_fst _ _ _
  hs₁₃₂ _ _ _ := pullback.lift_snd _ _ _
  αik_restr i j k := Stacks.AlgebraicGeometry.C1590Private.restr₁₃ hR Xi φ m hp i j k _ _
  cocycle i j k := (Stacks.AlgebraicGeometry.C1590Private.modelHom_id_comp hR (𝟙 _) (Stacks.AlgebraicGeometry.C1590Private.M₁ hR Xi φ m hp i j k) (Stacks.AlgebraicGeometry.C1590Private.M₂ hR Xi φ m hp i j k)
    (Stacks.AlgebraicGeometry.C1590Private.M₃ hR Xi φ m hp i j k)).symm

/-- The canonical comparison into the trivial restriction is the restriction morphism. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.compTo_id_eq {W U : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ} (g : W ⟶ U) {x : Stacks.AlgebraicGeometry.CurveFamily B hZ}
    (hx : (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ).obj x = U) (xrW : Stacks.CategoryTheory.Functor.Restriction 𝓟 g x hx)
    (hg : g = g ≫ 𝟙 U) :
    Stacks.CategoryTheory.Functor.Restriction.compTo 𝓟 g (𝟙 U) hg (Stacks.CategoryTheory.Functor.Restriction.id 𝓟 x hx) xrW = xrW.hom := by
  have := Stacks.CategoryTheory.Functor.Restriction.compTo_hom 𝓟 g (𝟙 U) hg (Stacks.CategoryTheory.Functor.Restriction.id 𝓟 x hx) xrW
  exact (Category.comp_id _).symm.trans this

/-- **The local contractions agree on overlaps**, given the compatibility of an effective
descent datum with the gluing morphisms. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.localContraction_compat {x : Stacks.AlgebraicGeometry.CurveFamily B hZ}
    (hx : (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ).obj x = X.base)
    (xr : ∀ i, Stacks.CategoryTheory.Functor.Restriction 𝓟 (φ i).baseMap x hx) (ψ : ∀ i, (xr i).pt ⟶ (m i).family)
    [hψ : ∀ i, IsIso (ψ i)] (i j : ι)
    (xrij : Stacks.CategoryTheory.Functor.Restriction 𝓟 (pullback.fst (φ i).baseMap (φ j).baseMap ≫ (φ i).baseMap)
      x hx)
    (ψir : xrij.pt ⟶ (Stacks.AlgebraicGeometry.C1590Private.resA Xi φ m hp i j).pt) (ψjr : xrij.pt ⟶ (Stacks.AlgebraicGeometry.C1590Private.resB Xi φ m hp i j).pt)
    [hir : IsIso ψir] [hjr : IsIso ψjr]
    (hi : ψir ≫ Stacks.CategoryTheory.Functor.Restriction.compTo 𝓟 (pullback.fst (φ i).baseMap (φ j).baseMap) (𝟙 _)
        (by simp) (Stacks.CategoryTheory.Functor.Restriction.id 𝓟 (m i).family (m i).base_eq') (Stacks.AlgebraicGeometry.C1590Private.resA Xi φ m hp i j) =
      Stacks.CategoryTheory.Functor.Restriction.compTo 𝓟 (pullback.fst (φ i).baseMap (φ j).baseMap) (φ i).baseMap rfl
        (xr i) xrij ≫ ψ i)
    (hj : ψjr ≫ Stacks.CategoryTheory.Functor.Restriction.compTo 𝓟 (pullback.snd (φ i).baseMap (φ j).baseMap) (𝟙 _)
        (by simp) (Stacks.CategoryTheory.Functor.Restriction.id 𝓟 (m j).family (m j).base_eq') (Stacks.AlgebraicGeometry.C1590Private.resB Xi φ m hp i j) =
      Stacks.CategoryTheory.Functor.Restriction.compTo 𝓟 (pullback.snd (φ i).baseMap (φ j).baseMap) (φ j).baseMap
        pullback.condition (xr j) xrij ≫ ψ j)
    (hφ : ψir ≫ Stacks.AlgebraicGeometry.C1590Private.modelHom hR (𝟙 _) (Stacks.AlgebraicGeometry.C1590Private.MA hR Xi φ m hp i j) (Stacks.AlgebraicGeometry.C1590Private.MB hR Xi φ m hp i j) = ψjr) :
    (Stacks.AlgebraicGeometry.C1590Private.factorX (φ i) (Stacks.AlgebraicGeometry.C1590Private.wOvl Xi φ i j) _ rfl).totalMap ≫ (m i).contraction ≫
        (inv (ψ i)).totalMap ≫ (xr i).hom.totalMap =
      (Stacks.AlgebraicGeometry.C1590Private.factorX (φ j) (Stacks.AlgebraicGeometry.C1590Private.wOvl Xi φ i j) _ (Stacks.AlgebraicGeometry.C1590Private.snd_comp_ovl Xi φ i j)).totalMap ≫ (m j).contraction ≫
        (inv (ψ j)).totalMap ≫ (xr j).hom.totalMap := by
  rw [Stacks.AlgebraicGeometry.C1590Private.compTo_id_eq] at hi hj
  have ei : (Stacks.AlgebraicGeometry.C1590Private.resA Xi φ m hp i j).hom ≫ inv (ψ i) ≫ (xr i).hom = inv ψir ≫ xrij.hom := by
    rw [← cancel_epi ψir, IsIso.hom_inv_id_assoc, ← Category.assoc, hi, Category.assoc,
      IsIso.hom_inv_id_assoc, Stacks.CategoryTheory.Functor.Restriction.compTo_hom]
  have ej : (Stacks.AlgebraicGeometry.C1590Private.resB Xi φ m hp i j).hom ≫ inv (ψ j) ≫ (xr j).hom = inv ψjr ≫ xrij.hom := by
    rw [← cancel_epi ψjr, IsIso.hom_inv_id_assoc, ← Category.assoc, hj, Category.assoc,
      IsIso.hom_inv_id_assoc, Stacks.CategoryTheory.Functor.Restriction.compTo_hom]
  have eA := Stacks.AlgebraicGeometry.C1590Private.restrictedModel_contraction hR (φ i) (m i) (Stacks.AlgebraicGeometry.C1590Private.wOvl Xi φ i j) _ rfl (Stacks.AlgebraicGeometry.C1590Private.resA Xi φ m hp i j)
  have eB := Stacks.AlgebraicGeometry.C1590Private.restrictedModel_contraction hR (φ j) (m j) (Stacks.AlgebraicGeometry.C1590Private.wOvl Xi φ i j) _ (Stacks.AlgebraicGeometry.C1590Private.snd_comp_ovl Xi φ i j)
    (Stacks.AlgebraicGeometry.C1590Private.resB Xi φ m hp i j)
  have eφ := Stacks.AlgebraicGeometry.C1590Private.contraction_modelHom_totalMap hR (𝟙 _) (Stacks.AlgebraicGeometry.C1590Private.MA hR Xi φ m hp i j) (Stacks.AlgebraicGeometry.C1590Private.MB hR Xi φ m hp i j)
  rw [Stacks.AlgebraicGeometry.C1590Private.curveFamily_id_totalMap, Category.id_comp] at eφ
  have hψ : inv ψir = Stacks.AlgebraicGeometry.C1590Private.modelHom hR (𝟙 _) (Stacks.AlgebraicGeometry.C1590Private.MA hR Xi φ m hp i j) (Stacks.AlgebraicGeometry.C1590Private.MB hR Xi φ m hp i j) ≫ inv ψjr := by
    rw [IsIso.eq_comp_inv, IsIso.inv_comp_eq, hφ]
  have ei' := congrArg Stacks.AlgebraicGeometry.CurveFamily.Hom.totalMap ei
  have ej' := congrArg Stacks.AlgebraicGeometry.CurveFamily.Hom.totalMap ej
  have hψ' := congrArg Stacks.AlgebraicGeometry.CurveFamily.Hom.totalMap hψ
  simp only [Stacks.AlgebraicGeometry.C1590Private.curveFamily_comp_totalMap] at ei' ej' hψ'
  rw [← reassoc_of% eA, ei', hψ', Category.assoc, reassoc_of% eφ, ← ej', reassoc_of% eB]

end DescentDatum

/-- The commuting square of a morphism of families, read through Yoneda. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.CurveFamily.Hom.w_yoneda {Y Z : Stacks.AlgebraicGeometry.CurveFamily B hZ} (f : Y ⟶ Z) :
    f.totalMap.hom ≫ Stacks.AlgebraicGeometry.C1590Private.yonedaToBase Z = Stacks.AlgebraicGeometry.C1590Private.yonedaToBase Y ≫ yoneda.map f.baseMap :=
  congrArg (fun k => k.hom) f.cartesian.w

/-- The total map of a composite, through `ObjectProperty.hom`. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.CurveFamily.Hom.totalMap_hom_comp {Y Z T : Stacks.AlgebraicGeometry.CurveFamily B hZ} (f : Y ⟶ Z) (g : Z ⟶ T) :
    (f ≫ g).totalMap.hom = f.totalMap.hom ≫ g.totalMap.hom := rfl

/-! ### Gluing morphisms out of a family along a covering of its base -/

section GlueOut

variable {X : Stacks.AlgebraicGeometry.CurveFamily B hZ} {ι : Type*} (Xi : ι → Stacks.AlgebraicGeometry.CurveFamily B hZ) (φ : ∀ i, Xi i ⟶ X)

/-- The base change of `X` to the base of `Xᵢ`, read as a presheaf fibre product, maps to the total
space of `Xᵢ`. -/
def _root_.Stacks.AlgebraicGeometry.C1590Private.toPiece (i : ι) :
    pullback (yoneda.map (φ i).baseMap) (Stacks.AlgebraicGeometry.C1590Private.yonedaToBase X) ⟶ (Xi i).total.obj :=
  (Stacks.AlgebraicGeometry.AlgebraicSpaces.isPullback_hom B Stacks.AlgebraicGeometry.integerBase hZ (φ i).cartesian).lift (pullback.snd _ _)
    (pullback.fst _ _) pullback.condition.symm

/-- The composite of `toPiece Xi φ i` with the total map of `φ i` is the second projection. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.toPiece_totalMap (i : ι) :
    Stacks.AlgebraicGeometry.C1590Private.toPiece Xi φ i ≫ (φ i).totalMap.hom = pullback.snd _ _ :=
  (Stacks.AlgebraicGeometry.AlgebraicSpaces.isPullback_hom B Stacks.AlgebraicGeometry.integerBase hZ (φ i).cartesian).lift_fst _ _ _

/-- The composite of `toPiece Xi φ i` with the structure map of `Xᵢ` is the first projection. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.toPiece_toBase (i : ι) :
    Stacks.AlgebraicGeometry.C1590Private.toPiece Xi φ i ≫ Stacks.AlgebraicGeometry.C1590Private.yonedaToBase (Xi i) = pullback.fst _ _ :=
  (Stacks.AlgebraicGeometry.AlgebraicSpaces.isPullback_hom B Stacks.AlgebraicGeometry.integerBase hZ (φ i).cartesian).lift_snd _ _ _

/-- The inverse of `toPiece`. -/
def _root_.Stacks.AlgebraicGeometry.C1590Private.ofPiece (i : ι) :
    (Xi i).total.obj ⟶ pullback (yoneda.map (φ i).baseMap) (Stacks.AlgebraicGeometry.C1590Private.yonedaToBase X) :=
  pullback.lift (Xi i).toBase.hom (φ i).totalMap.hom
    (congrArg (fun k => k.hom) (φ i).cartesian.w).symm

/-- `ofPiece Xi φ i` is a section of `toPiece Xi φ i`. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.ofPiece_toPiece (i : ι) : Stacks.AlgebraicGeometry.C1590Private.ofPiece Xi φ i ≫ Stacks.AlgebraicGeometry.C1590Private.toPiece Xi φ i = 𝟙 _ := by
  apply (Stacks.AlgebraicGeometry.AlgebraicSpaces.isPullback_hom B Stacks.AlgebraicGeometry.integerBase hZ (φ i).cartesian).hom_ext
  · rw [Category.assoc, Stacks.AlgebraicGeometry.C1590Private.toPiece_totalMap, Category.id_comp]
    exact pullback.lift_snd _ _ _
  · change _ ≫ Stacks.AlgebraicGeometry.C1590Private.toPiece Xi φ i ≫ Stacks.AlgebraicGeometry.C1590Private.yonedaToBase (Xi i) = 𝟙 _ ≫ Stacks.AlgebraicGeometry.C1590Private.yonedaToBase (Xi i)
    rw [Stacks.AlgebraicGeometry.C1590Private.toPiece_toBase, Category.id_comp]
    exact pullback.lift_fst _ _ _

/-- The square defining `toOvl` commutes. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.toOvl_cond {i j : ι} {W : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ} {gi : W ⟶ (Xi i).base}
    (gij : W ⟶ Stacks.AlgebraicGeometry.C1590Private.ovl Xi φ i j) (hgi : gij ≫ pullback.fst _ _ = gi) :
    pullback.snd (yoneda.map gi ≫ yoneda.map (φ i).baseMap)
        (Stacks.AlgebraicGeometry.C1590Private.yonedaToBase X) ≫ Stacks.AlgebraicGeometry.C1590Private.yonedaToBase X =
      (pullback.fst (yoneda.map gi ≫ yoneda.map (φ i).baseMap)
          (Stacks.AlgebraicGeometry.C1590Private.yonedaToBase X) ≫
        yoneda.map (gij ≫ eqToHom (Stacks.AlgebraicGeometry.C1590Private.restrictX_base X (Stacks.AlgebraicGeometry.C1590Private.wOvl Xi φ i j)).symm)) ≫
        yoneda.map (Stacks.AlgebraicGeometry.C1590Private.restrictXHom X (Stacks.AlgebraicGeometry.C1590Private.wOvl Xi φ i j)).baseMap := by
  have e : yoneda.map gi ≫ yoneda.map (φ i).baseMap =
      yoneda.map (gij ≫ eqToHom (Stacks.AlgebraicGeometry.C1590Private.restrictX_base X (Stacks.AlgebraicGeometry.C1590Private.wOvl Xi φ i j)).symm) ≫
        yoneda.map (Stacks.AlgebraicGeometry.C1590Private.restrictXHom X (Stacks.AlgebraicGeometry.C1590Private.wOvl Xi φ i j)).baseMap := by
    rw [Stacks.AlgebraicGeometry.C1590Private.restrictXHom_baseMap, ← Functor.map_comp, ← Functor.map_comp, ← hgi]
    congr 1
    simp [Stacks.AlgebraicGeometry.C1590Private.wOvl]
  exact pullback.condition.symm.trans ((congrArg (pullback.fst _ _ ≫ ·) e).trans
    (Category.assoc _ _ _).symm)

/-- The comparison from a base change of `X` along `W ⟶ Vᵢ ×_S Vⱼ` to the chosen restriction of `X`
to the overlap. -/
def _root_.Stacks.AlgebraicGeometry.C1590Private.toOvl {i j : ι} {W : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ} {gi : W ⟶ (Xi i).base}
    (gij : W ⟶ Stacks.AlgebraicGeometry.C1590Private.ovl Xi φ i j) (hgi : gij ≫ pullback.fst _ _ = gi) :
    pullback (yoneda.map gi ≫ yoneda.map (φ i).baseMap) (Stacks.AlgebraicGeometry.C1590Private.yonedaToBase X) ⟶
      (Stacks.AlgebraicGeometry.C1590Private.restrictX X (Stacks.AlgebraicGeometry.C1590Private.wOvl Xi φ i j)).total.obj :=
  (Stacks.AlgebraicGeometry.AlgebraicSpaces.isPullback_hom B Stacks.AlgebraicGeometry.integerBase hZ
    (Stacks.AlgebraicGeometry.C1590Private.restrictXHom X (Stacks.AlgebraicGeometry.C1590Private.wOvl Xi φ i j)).cartesian).lift (pullback.snd _ _)
    (pullback.fst _ _ ≫ yoneda.map (gij ≫ eqToHom (Stacks.AlgebraicGeometry.C1590Private.restrictX_base X (Stacks.AlgebraicGeometry.C1590Private.wOvl Xi φ i j)).symm))
    (Stacks.AlgebraicGeometry.C1590Private.toOvl_cond Xi φ gij hgi)

/-- The composite of `toOvl` with the restriction morphism to `X` is the second projection. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.toOvl_snd {i j : ι} {W : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ} {gi : W ⟶ (Xi i).base}
    (gij : W ⟶ Stacks.AlgebraicGeometry.C1590Private.ovl Xi φ i j) (hgi : gij ≫ pullback.fst _ _ = gi) :
    Stacks.AlgebraicGeometry.C1590Private.toOvl Xi φ gij hgi ≫ (Stacks.AlgebraicGeometry.C1590Private.restrictXHom X (Stacks.AlgebraicGeometry.C1590Private.wOvl Xi φ i j)).totalMap.hom = pullback.snd _ _ :=
  (Stacks.AlgebraicGeometry.AlgebraicSpaces.isPullback_hom B Stacks.AlgebraicGeometry.integerBase hZ
    (Stacks.AlgebraicGeometry.C1590Private.restrictXHom X (Stacks.AlgebraicGeometry.C1590Private.wOvl Xi φ i j)).cartesian).lift_fst _ _ _

/-- The composite of `toOvl` with the structure map of the chosen restriction is the first
projection followed by `gij`. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.toOvl_base {i j : ι} {W : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ} {gi : W ⟶ (Xi i).base}
    (gij : W ⟶ Stacks.AlgebraicGeometry.C1590Private.ovl Xi φ i j) (hgi : gij ≫ pullback.fst _ _ = gi) :
    Stacks.AlgebraicGeometry.C1590Private.toOvl Xi φ gij hgi ≫ Stacks.AlgebraicGeometry.C1590Private.yonedaToBase (Stacks.AlgebraicGeometry.C1590Private.restrictX X (Stacks.AlgebraicGeometry.C1590Private.wOvl Xi φ i j)) =
      pullback.fst _ _ ≫ yoneda.map (gij ≫ eqToHom (Stacks.AlgebraicGeometry.C1590Private.restrictX_base X (Stacks.AlgebraicGeometry.C1590Private.wOvl Xi φ i j)).symm) :=
  (Stacks.AlgebraicGeometry.AlgebraicSpaces.isPullback_hom B Stacks.AlgebraicGeometry.integerBase hZ
    (Stacks.AlgebraicGeometry.C1590Private.restrictXHom X (Stacks.AlgebraicGeometry.C1590Private.wOvl Xi φ i j)).cartesian).lift_snd _ _ _

/-- The lift to the base change of `X` along `W ⟶ (Xi i).base`, followed by `toPiece Xi φ k`, is
`toOvl` followed by the factorization through `φ k` of the chosen restriction of `X` to the
overlap, where `gk` is the composite of `gij` with a map `gi'` from the overlap to `Vₖ`. -/
private theorem _root_.Stacks.AlgebraicGeometry.C1590Private.lift_toPiece_eq_toOvl_comp {i j : ι} {W : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ}
    {gi : W ⟶ (Xi i).base} (gij : W ⟶ Stacks.AlgebraicGeometry.C1590Private.ovl Xi φ i j) (hgi : gij ≫ pullback.fst _ _ = gi) (k : ι)
    (gi' : Stacks.AlgebraicGeometry.C1590Private.ovl Xi φ i j ⟶ (Xi k).base) (hk : gi' ≫ (φ k).baseMap = Stacks.AlgebraicGeometry.C1590Private.wOvl Xi φ i j)
    {gk : W ⟶ (Xi k).base} (hgk : gij ≫ gi' = gk)
    (hw : (pullback.fst (yoneda.map gi ≫ yoneda.map (φ i).baseMap) (Stacks.AlgebraicGeometry.C1590Private.yonedaToBase X) ≫
      yoneda.map gk) ≫ yoneda.map (φ k).baseMap = pullback.snd _ _ ≫ Stacks.AlgebraicGeometry.C1590Private.yonedaToBase X) :
    pullback.lift (pullback.fst (yoneda.map gi ≫ yoneda.map (φ i).baseMap) (Stacks.AlgebraicGeometry.C1590Private.yonedaToBase X) ≫
        yoneda.map gk) (pullback.snd _ _) hw ≫ Stacks.AlgebraicGeometry.C1590Private.toPiece Xi φ k =
      Stacks.AlgebraicGeometry.C1590Private.toOvl Xi φ gij hgi ≫ (Stacks.AlgebraicGeometry.C1590Private.factorX (φ k) (Stacks.AlgebraicGeometry.C1590Private.wOvl Xi φ i j) gi' hk).totalMap.hom := by
  apply (Stacks.AlgebraicGeometry.AlgebraicSpaces.isPullback_hom B Stacks.AlgebraicGeometry.integerBase hZ (φ k).cartesian).hom_ext
  · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Stacks.AlgebraicGeometry.C1590Private.toPiece_totalMap Xi φ k)).trans
      (pullback.lift_snd _ _ _))).trans ?_
    refine (Stacks.AlgebraicGeometry.C1590Private.toOvl_snd Xi φ gij hgi).symm.trans ?_
    rw [Category.assoc, ← Stacks.AlgebraicGeometry.C1590Private.CurveFamily.Hom.totalMap_hom_comp, Stacks.AlgebraicGeometry.C1590Private.factorX_comp]
  · change _ ≫ Stacks.AlgebraicGeometry.C1590Private.yonedaToBase (Xi k) = _ ≫ Stacks.AlgebraicGeometry.C1590Private.yonedaToBase (Xi k)
    rw [Category.assoc, Stacks.AlgebraicGeometry.C1590Private.toPiece_toBase, pullback.lift_fst, Category.assoc,
      Stacks.AlgebraicGeometry.C1590Private.CurveFamily.Hom.w_yoneda, ← Category.assoc, Stacks.AlgebraicGeometry.C1590Private.toOvl_base, Category.assoc]
    exact congrArg (pullback.fst _ _ ≫ ·) (by rw [← Functor.map_comp, Stacks.AlgebraicGeometry.C1590Private.factorX_baseMap, ← hgk]; simp)

/-- The lift to the base change of `X` along `W ⟶ (Xi i).base`, followed by `toPiece Xi φ i`, is
`toOvl` followed by the factorization through `φ i` of the chosen restriction of `X` to the
overlap `Vᵢ ×_S Vⱼ`. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.lift_toPiece_fst {i j : ι} {W : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ} {gi : W ⟶ (Xi i).base}
    (gij : W ⟶ Stacks.AlgebraicGeometry.C1590Private.ovl Xi φ i j) (hgi : gij ≫ pullback.fst _ _ = gi)
    (hw : (pullback.fst (yoneda.map gi ≫ yoneda.map (φ i).baseMap) (Stacks.AlgebraicGeometry.C1590Private.yonedaToBase X) ≫
      yoneda.map gi) ≫ yoneda.map (φ i).baseMap = pullback.snd _ _ ≫ Stacks.AlgebraicGeometry.C1590Private.yonedaToBase X) :
    pullback.lift (pullback.fst (yoneda.map gi ≫ yoneda.map (φ i).baseMap) (Stacks.AlgebraicGeometry.C1590Private.yonedaToBase X) ≫
        yoneda.map gi) (pullback.snd _ _) hw ≫ Stacks.AlgebraicGeometry.C1590Private.toPiece Xi φ i =
      Stacks.AlgebraicGeometry.C1590Private.toOvl Xi φ gij hgi ≫ (Stacks.AlgebraicGeometry.C1590Private.factorX (φ i) (Stacks.AlgebraicGeometry.C1590Private.wOvl Xi φ i j) _ rfl).totalMap.hom :=
  Stacks.AlgebraicGeometry.C1590Private.lift_toPiece_eq_toOvl_comp Xi φ gij hgi i _ rfl hgi hw

/-- The lift to the base change of `X` along `W ⟶ (Xi j).base`, followed by `toPiece Xi φ j`, is
`toOvl` followed by the factorization through `φ j` of the chosen restriction of `X` to the
overlap `Vᵢ ×_S Vⱼ`. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.lift_toPiece_snd {i j : ι} {W : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ} {gi : W ⟶ (Xi i).base}
    {gj : W ⟶ (Xi j).base} (gij : W ⟶ Stacks.AlgebraicGeometry.C1590Private.ovl Xi φ i j) (hgi : gij ≫ pullback.fst _ _ = gi)
    (hgj : gij ≫ pullback.snd _ _ = gj)
    (hw : (pullback.fst (yoneda.map gi ≫ yoneda.map (φ i).baseMap) (Stacks.AlgebraicGeometry.C1590Private.yonedaToBase X) ≫
      yoneda.map gj) ≫ yoneda.map (φ j).baseMap = pullback.snd _ _ ≫ Stacks.AlgebraicGeometry.C1590Private.yonedaToBase X) :
    pullback.lift (pullback.fst (yoneda.map gi ≫ yoneda.map (φ i).baseMap) (Stacks.AlgebraicGeometry.C1590Private.yonedaToBase X) ≫
        yoneda.map gj) (pullback.snd _ _) hw ≫ Stacks.AlgebraicGeometry.C1590Private.toPiece Xi φ j =
      Stacks.AlgebraicGeometry.C1590Private.toOvl Xi φ gij hgi ≫
        (Stacks.AlgebraicGeometry.C1590Private.factorX (φ j) (Stacks.AlgebraicGeometry.C1590Private.wOvl Xi φ i j) _ (Stacks.AlgebraicGeometry.C1590Private.snd_comp_ovl Xi φ i j)).totalMap.hom :=
  Stacks.AlgebraicGeometry.C1590Private.lift_toPiece_eq_toOvl_comp Xi φ gij hgi j _ (Stacks.AlgebraicGeometry.C1590Private.snd_comp_ovl Xi φ i j) hgj hw

/-- **Gluing a morphism out of `X` along a covering of its base.** Morphisms `nᵢ : Xᵢ ⟶ x` out of
the members of a covering of `X` by morphisms of families, lying over the morphisms of bases and
agreeing on the overlaps, glue to a morphism `X ⟶ x` over the base. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.exists_glue_out {x : Stacks.AlgebraicGeometry.CurveFamily B hZ} (hx : x.base = X.base)
    (hcov : Sieve.ofArrows (fun i => (Xi i).base) (fun i => (φ i).baseMap) ∈
      Stacks.AlgebraicGeometry.BigFppfOver.topology B Stacks.AlgebraicGeometry.integerBase hZ X.base)
    (n : ∀ i, (Xi i).total ⟶ x.total)
    (hn : ∀ i, (n i).hom ≫ Stacks.AlgebraicGeometry.C1590Private.yonedaToBase x ≫ yoneda.map (eqToHom hx) =
      Stacks.AlgebraicGeometry.C1590Private.yonedaToBase (Xi i) ≫ yoneda.map (φ i).baseMap)
    (hc : ∀ i j, (Stacks.AlgebraicGeometry.C1590Private.factorX (φ i) (Stacks.AlgebraicGeometry.C1590Private.wOvl Xi φ i j) _ rfl).totalMap ≫ n i =
      (Stacks.AlgebraicGeometry.C1590Private.factorX (φ j) (Stacks.AlgebraicGeometry.C1590Private.wOvl Xi φ i j) _ (Stacks.AlgebraicGeometry.C1590Private.snd_comp_ovl Xi φ i j)).totalMap ≫ n j) :
    ∃ c : X.total ⟶ x.total, c.hom ≫ Stacks.AlgebraicGeometry.C1590Private.yonedaToBase x ≫ yoneda.map (eqToHom hx) = Stacks.AlgebraicGeometry.C1590Private.yonedaToBase X ∧
      ∀ i, (φ i).totalMap ≫ c = n i := by
  have hglue := Stacks.AlgebraicGeometry.C1590Private.exists_hom_of_local X.total.property x.total.property (Stacks.AlgebraicGeometry.C1590Private.yonedaToBase X)
    (Stacks.AlgebraicGeometry.C1590Private.yonedaToBase x ≫ yoneda.map (eqToHom hx)) (fun i => (Xi i).base) (fun i => (φ i).baseMap)
    hcov (fun i => Stacks.AlgebraicGeometry.C1590Private.toPiece Xi φ i ≫ (n i).hom) (fun i => by
      rw [Category.assoc, hn, ← Category.assoc, Stacks.AlgebraicGeometry.C1590Private.toPiece_toBase, pullback.condition])
  obtain ⟨m₀, hm₀, hm₀μ⟩ := hglue (fun i j W gi gj h => by
    have hij : gi ≫ (φ i).baseMap = gj ≫ (φ j).baseMap :=
      Yoneda.fullyFaithful.map_injective (by rwa [Functor.map_comp, Functor.map_comp])
    rw [← Category.assoc, Stacks.AlgebraicGeometry.C1590Private.lift_toPiece_fst Xi φ (pullback.lift gi gj hij) (pullback.lift_fst _ _ _),
      ← Category.assoc, Stacks.AlgebraicGeometry.C1590Private.lift_toPiece_snd Xi φ (pullback.lift gi gj hij) (pullback.lift_fst _ _ _)
        (pullback.lift_snd _ _ _), Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) (congrArg (fun k => k.hom) (hc i j)))
  refine ⟨ObjectProperty.homMk m₀, hm₀, fun i => ?_⟩
  apply ObjectProperty.hom_ext
  change (φ i).totalMap.hom ≫ m₀ = (n i).hom
  have hl : (φ i).totalMap.hom = Stacks.AlgebraicGeometry.C1590Private.ofPiece Xi φ i ≫ pullback.snd _ _ := (pullback.lift_snd _ _ _).symm
  rw [hl, Category.assoc, hm₀μ i, ← Category.assoc, Stacks.AlgebraicGeometry.C1590Private.ofPiece_toPiece, Category.id_comp]

end GlueOut

/-! ### Descent of local models -/

section Descent

variable {X : Stacks.AlgebraicGeometry.CurveFamily B hZ} {ι : Type u} (Xi : ι → Stacks.AlgebraicGeometry.CurveFamily B hZ)
  (φ : ∀ i, Xi i ⟶ X) (m : ∀ i, Stacks.AlgebraicGeometry.C1590Private.Model R (Xi i))

/-- The base map of a fibre morphism of families of curves. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.baseMap_of_fibreHom {a b : Stacks.AlgebraicGeometry.CurveFamily B hZ} {U : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ}
    {ha : (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ).obj a = U} {hb : (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ).obj b = U}
    {ψ : a ⟶ b} (h : Stacks.CategoryTheory.Functor.FibreHom (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ) a b ha hb ψ)
    (hab : a.base = b.base) : ψ.baseMap = eqToHom hab := by
  have := h
  have := IsHomLift.fac' (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ) (eqToHom ha ≫ eqToHom hb.symm) ψ
  refine this.trans ?_
  simp only [eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- **Descent of local models.** A family of models `mᵢ` of the members `Xᵢ` of a covering of
`X` descends: there is a family `x` over the base of `X`, a morphism `c : X ⟶ x` over the base,
and morphisms from the targets of the `mᵢ` to `x` over the `φᵢ`, compatible with the
contractions. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.exists_descent_of_models (hR : Stacks.AlgebraicGeometry.C1590Private.IsModelRelation R)
    (hcov : Sieve.ofArrows (fun i => (Xi i).base) (fun i => (φ i).baseMap) ∈
      Stacks.AlgebraicGeometry.BigFppfOver.topology B Stacks.AlgebraicGeometry.integerBase hZ X.base) :
    ∃ (x : Stacks.AlgebraicGeometry.CurveFamily B hZ) (hx : x.base = X.base) (c : X.total ⟶ x.total)
      (ψ : ∀ i, (m i).family ⟶ x),
      c ≫ x.toBase = X.toBase ≫ Stacks.AlgebraicGeometry.schemeSpaceMap (eqToHom hx.symm) ∧
      ∀ i, (ψ i).baseMap = eqToHom (m i).base_eq ≫ (φ i).baseMap ≫ eqToHom hx.symm ∧
        (m i).contraction ≫ (ψ i).totalMap = (φ i).totalMap ≫ c := by
  have hp := Stacks.AlgebraicGeometry.CurveDeformation.curvesProjectionOver_isFiberedInGroupoids (B := B) (hZ := hZ)
  have hst : (Stacks.CategoryTheory.Functor.IsStackInGroupoids.{u} (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ)
      (Stacks.AlgebraicGeometry.BigFppfOver.topology B Stacks.AlgebraicGeometry.integerBase hZ)) :=
    (Stacks.AlgebraicGeometry.curvesProjectionOver_isStack B hZ).isStackInGroupoids hp
  obtain ⟨x, hx, xr, ψ, hψf, hψi, hcomp⟩ := hst.effective_descent _ _ hcov _ _ _ _ _ _ _ _ _ _ _
    _ _ _ (Stacks.AlgebraicGeometry.C1590Private.modelDescentDatum hR Xi φ m hp)
  have hx' : x.base = X.base := hx
  let ψ' : ∀ i, (m i).family ⟶ x := fun i => @inv _ _ _ _ (ψ i) (hψi i) ≫ (xr i).hom
  have hψ'b : ∀ i, (ψ' i).baseMap = eqToHom (m i).base_eq ≫ (φ i).baseMap ≫ eqToHom hx'.symm := by
    intro i
    have := hψi i
    have : IsIso (ψ i).baseMap := Functor.map_isIso (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ) (ψ i)
    have h₁ := Stacks.AlgebraicGeometry.C1590Private.baseMap_of_fibreHom (hψf i) (((Stacks.AlgebraicGeometry.C1590Private.Restriction.hpt' (xr i)).trans (m i).base_eq.symm))
    have h₂ : (inv (ψ i)).baseMap = inv (ψ i).baseMap :=
      (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ).map_inv (ψ i)
    change (inv (ψ i) ≫ (xr i).hom).baseMap = _
    rw [Stacks.AlgebraicGeometry.C1590Private.curveFamily_comp_baseMap, h₂]
    simp only [h₁, inv_eqToHom, Stacks.AlgebraicGeometry.C1590Private.Restriction.baseMap_hom (xr i) hx', eqToHom_trans_assoc]
    rfl
  let n : ∀ i, (Xi i).total ⟶ x.total := fun i => (m i).contraction ≫ (ψ' i).totalMap
  have hn : ∀ i, (n i).hom ≫ Stacks.AlgebraicGeometry.C1590Private.yonedaToBase x ≫ yoneda.map (eqToHom hx') =
      Stacks.AlgebraicGeometry.C1590Private.yonedaToBase (Xi i) ≫ yoneda.map (φ i).baseMap := by
    intro i
    have e : n i ≫ x.toBase ≫ Stacks.AlgebraicGeometry.schemeSpaceMap (eqToHom hx') =
        (Xi i).toBase ≫ Stacks.AlgebraicGeometry.schemeSpaceMap (φ i).baseMap := by
      change (m i).contraction ≫ (ψ' i).totalMap ≫ x.toBase ≫ Stacks.AlgebraicGeometry.schemeSpaceMap (eqToHom hx') = _
      rw [← Category.assoc (ψ' i).totalMap, (ψ' i).cartesian.w, ← Category.assoc, ← Category.assoc,
        hR.w (m i).isModel, Category.assoc, Category.assoc, ← Stacks.AlgebraicGeometry.schemeSpaceMap_comp,
        ← Stacks.AlgebraicGeometry.schemeSpaceMap_comp, hψ'b]
      simp
    exact congrArg (fun k => k.hom) e
  have hc : ∀ i j, (Stacks.AlgebraicGeometry.C1590Private.factorX (φ i) (Stacks.AlgebraicGeometry.C1590Private.wOvl Xi φ i j) _ rfl).totalMap ≫ n i =
      (Stacks.AlgebraicGeometry.C1590Private.factorX (φ j) (Stacks.AlgebraicGeometry.C1590Private.wOvl Xi φ i j) _ (Stacks.AlgebraicGeometry.C1590Private.snd_comp_ovl Xi φ i j)).totalMap ≫ n j := by
    intro i j
    obtain ⟨xrij, ψir, ψjr, -, -, hir, hjr, hri, hrj, hφ⟩ := hcomp i j
    have := Stacks.AlgebraicGeometry.C1590Private.localContraction_compat hR Xi φ m hp hx xr ψ (hψ := hψi) i j xrij ψir ψjr
      (hir := hir) (hjr := hjr) hri hrj hφ
    simpa only [n, ψ', Stacks.AlgebraicGeometry.C1590Private.curveFamily_comp_totalMap] using this
  obtain ⟨c, hc₁, hc₂⟩ := Stacks.AlgebraicGeometry.C1590Private.exists_glue_out Xi φ hx' hcov n hn hc
  refine ⟨x, hx', c, ψ', ?_, fun i => ⟨hψ'b i, (hc₂ i).symm⟩⟩
  apply ObjectProperty.hom_ext
  have : IsIso (yoneda.map (eqToHom hx')) := Functor.map_isIso _ _
  refine (cancel_mono (yoneda.map (eqToHom hx'))).1 ?_
  have e₁ : (c ≫ x.toBase).hom ≫ yoneda.map (eqToHom hx') = Stacks.AlgebraicGeometry.C1590Private.yonedaToBase X :=
    (Category.assoc _ _ _).trans hc₁
  have e₂ : (X.toBase ≫ Stacks.AlgebraicGeometry.schemeSpaceMap (eqToHom hx'.symm)).hom ≫ yoneda.map (eqToHom hx') =
      Stacks.AlgebraicGeometry.C1590Private.yonedaToBase X := by
    change (Stacks.AlgebraicGeometry.C1590Private.yonedaToBase X ≫ yoneda.map _) ≫ _ = _
    rw [Category.assoc, ← Functor.map_comp, eqToHom_trans, eqToHom_refl,
      CategoryTheory.Functor.map_id, Category.comp_id]
  exact e₁.trans e₂.symm

end Descent

end AlgebraicGeometry.C1590Private

end
