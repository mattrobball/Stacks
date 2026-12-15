module

public import StacksFrontier.AlgebraicGeometry.DeRham.KatzOdaCechProjection
public import StacksFrontier.AlgebraicGeometry.DeRham.KatzOdaCechCup
public import StacksFrontier.AlgebraicGeometry.DeRham.LerayHirsch.CechClassLeray
public import StacksFrontier.AlgebraicGeometry.DeRham.LerayHirsch.DeRhamComparisonAdjoint
public import StacksFrontier.AlgebraicGeometry.DeRham.LerayHirsch.RealizationEdge

/-!
# The Čech class of the projection of a cocycle to forms relative to `Y`

For `f : X ⟶ Y` smooth and `g : Y ⟶ S` with `Y`, `S` affine, and a finite covering `U` of `X` by
affine opens with affine intersections, the class in `H^*_{dR}(X/Y)` of the image of a cocycle `x`
of `Tot(Č(U, Ω^•_{X/S}))` under the projection of forms (`Stacks.KatzOda.Cech.projHom`) is the
de Rham pullback along the square `(𝟙 X, g)` ([Stacks, Tag 0FL6]) of the class of `x`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.CategoryTheory.CechComplex Stacks.AlgebraicGeometry.SectionsBaseChange
open Stacks.SheafOfModules.Tensor (ringSheaf)
open Stacks.Cohomology.CechSheaf (SectionRing coverObject sectionsPresheafFunctor)
open Stacks.Cech.LinearCupProduct (PresheafModules totalCechComplexFunctor)

universe u

namespace Stacks.CategoryTheory.CechComplex

attribute [local instance] ModuleCat.hasLimitsOfSize ModuleCat.hasColimitsOfSize
attribute [local instance] totIndexFintype

variable {C : Type u} [Category.{u} C] [HasFiniteProducts C] {ι : Type u} (W : ι → C)
  {R : Type u} [CommRing R]

/-- **The comparison of the two concrete models of a total Čech complex**: going to the
library's total complex through one identification of the terms and back through another is the
map of concrete total complexes induced by a map of coefficients compatible with both. -/
theorem totalTo_totalFrom_apply {K : CochainComplex (PresheafModules.{u} C R) ℤ}
    {P P' : CochainComplex (Cᵒᵖ ⥤ ModuleCat.{u} R) ℕ} (e : ∀ b : ℕ, K.X (b : ℤ) ≅ P.X b)
    (e' : ∀ b : ℕ, K.X (b : ℤ) ≅ P'.X b) (Φ : P ⟶ P')
    (hΦ : ∀ b : ℕ, (e b).hom ≫ Φ.f b = (e' b).hom) (n : ℤ) (x : TotX W P n) :
    (totalTo W K P' e' n).hom ((totalFrom W K P e n).hom x) = totMap Φ n x := by
  have h := totalTo_naturality W e e' (𝟙 K) Φ (fun b => by
    rw [HomologicalComplex.id_f, Category.id_comp]
    exact (hΦ b).symm) n
  rw [CategoryTheory.Functor.map_id, HomologicalComplex.id_f, Category.id_comp] at h
  refine (ConcreteCategory.congr_hom h ((totalFrom W K P e n).hom x)).trans ?_
  refine (ConcreteCategory.comp_apply _ _ _).trans ?_
  have hx : (totalTo W K P e n).hom ((totalFrom W K P e n).hom x) = x :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (totalFrom_totalTo W K P e n)) x
  exact congrArg ((cechTotMap W P Φ).f n).hom hx

end Stacks.CategoryTheory.CechComplex

namespace Stacks.Cech.RingChange

open _root_.Stacks.AlgebraicGeometry.SheafOfModules (baseRingedSpace)

attribute [local instance] ModuleCat.hasLimitsOfSize ModuleCat.hasColimitsOfSize
attribute [local instance] totIndexFintype

/-- `ecl`, read in the elementwise total complexes. -/
theorem cechNatIso_hom_ecl {X : AlgebraicGeometry.RingedSpace.{u, u}}
    {A A' : Sheaf (Opens.grothendieckTopology X.carrier) CommRingCat.{u}}
    (h : baseRingedSpace A ⟶ baseRingedSpace A') (hh : h.hom.base = 𝟙 X.carrier)
    {ι : Type u} (U : ι → Opens X.carrier) (hU : ⊤ = ⨆ i, U i)
    (M : CochainComplex (SheafOfModules.{u} (ringSheaf A)) ℤ)
    (hM : ∀ a : ℤ, a < 0 → IsZero (M.X a)) (n : ℤ)
    (z : ((Stacks.Cech.Hypercohomology.cech A' U hU).obj (pushC h M)).X n) :
    (((cechNatIso A U hU M hM).hom.f n).hom (ecl h hh U hU M hM n z) : TotX _ _ n) =
      totMap (pushSectionsIso h hh M).hom n
        (((cechNatIso A' U hU (pushC h M) (isZero_pushC_X h M hM)).hom.f n).hom z) :=
  (congrArg ((cechNatIso A U hU M hM).hom.f n).hom (ecl_apply h hh U hU M hM n z)).trans
    (iso_inv_hom_f_apply _ (cechNatIso A U hU M hM) n _)

end Stacks.Cech.RingChange

namespace AlgebraicGeometry.DeRhamKatzOdaCech

attribute [local instance] ModuleCat.hasLimitsOfSize ModuleCat.hasColimitsOfSize
attribute [local instance] totIndexFintype

variable {X S : Scheme.{u}} (p : X ⟶ S)

/-- The slice de Rham complex, read as the sections of the de Rham complex in nonnegative
degrees. -/
def _root_.Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.sliceToNat : Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.sliceDeRhamComplex p ⟶
    Stacks.Cech.RingChange.natSections (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.baseSheaf p) (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.deRhamPlus p).obj where
  f b := (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.sliceExtendXIso p b).inv
  comm' i j hij := by
    obtain rfl : j = i + 1 := hij.symm
    exact (Iso.inv_comp_eq _).2 (((Iso.eq_comp_inv _).2 (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.sliceExtendXIso_comm p i)).trans
      (Category.assoc _ _ _))

/-- The de Rham complex `(deRhamPlus p).obj` vanishes in negative degrees. -/
theorem _root_.Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.isZero_deRhamPlus_X (a : ℤ) (ha : a < 0) : IsZero ((Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.deRhamPlus p).obj.X a) :=
  (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.deRhamPlus p).obj.isZero_of_isStrictlyGE 0 a ha

variable {ι : Type u} (U : ι → X.Opens) (hU : ⊤ = ⨆ i, U i)

/-- **The two comparisons of the elementwise total Čech complex of the de Rham complex with the
library's agree**, up to the identification of the slice de Rham complex with its sections. -/
theorem _root_.Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.cechNatIso_hom_cechIso (n : ℤ) (z : TotX U (Stacks.AlgebraicGeometry.Scheme.Hom.sectionsDeRhamComplex p) n) :
    ((Stacks.Cech.RingChange.cechNatIso (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.baseSheaf p) U hU (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.deRhamPlus p).obj
        (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.isZero_deRhamPlus_X p)).hom.f n).hom (((Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.cechIso p U hU).hom.f n).hom z) =
      totMap (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.sliceToNat p) n (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.sliceTot p U hU n z) := by
  let := Stacks.Cech.ModuleCupProduct.sectionCommRing (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.baseSheaf p) ⊤
  change (totalTo (coverObject U hU) (Stacks.Cech.RingChange.sectionsK (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.baseSheaf p)
      (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.deRhamPlus p).obj) (Stacks.Cech.RingChange.natSections (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.baseSheaf p) (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.deRhamPlus p).obj)
      (Stacks.Cech.RingChange.natSectionsXIso (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.baseSheaf p) (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.deRhamPlus p).obj) n).hom
    ((totalFrom (R := SectionRing (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.baseSheaf p)) ⊤)
        (coverObject U hU)
        (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.sliceDeRhamComplexInt p) (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.sliceDeRhamComplex p) (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.sliceExtendXIso p) n).hom
      (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.sliceTot p U hU n z)) = _
  exact totalTo_totalFrom_apply (coverObject U hU) (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.sliceExtendXIso p)
    (Stacks.Cech.RingChange.natSectionsXIso (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.baseSheaf p) (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.deRhamPlus p).obj) (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.sliceToNat p)
    (fun b => (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.sliceExtendXIso p b).hom_inv_id) n _


section RingChange

variable {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S)

/-- The change of base rings `(X, f⁻¹𝒪_Y) ⟶ (X, (f ≫ g)⁻¹𝒪_S)` of the square `(𝟙 X, g)`, the
identity on the underlying space. -/
abbrev _root_.Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relBaseMap : Stacks.AlgebraicGeometry.SheafOfModules.baseRingedSpace (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.baseSheaf f) ⟶
    Stacks.AlgebraicGeometry.SheafOfModules.baseRingedSpace (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.baseSheaf (f ≫ g)) :=
  Stacks.DeRhamBaseChange.inverseImageBaseMap (𝟙 X) f (f ≫ g) g (Category.id_comp _)

/-- The change of base rings `relBaseMap f g` is the identity on the underlying space of `X`. -/
theorem _root_.Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relBaseMap_base : (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relBaseMap f g).hom.base = 𝟙 X.carrier := rfl

/-- The canonical map `Ω^•_{X/S} ⟶ Ω^•_{X/Y}` of the square `(𝟙 X, g)`, as a map of complexes
of `(f ≫ g)⁻¹𝒪_S`-modules into the direct image along the change of base rings. -/
def _root_.Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relPushforwardInt : (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.deRhamPlus (f ≫ g)).obj ⟶
    Stacks.Cech.RingChange.pushC (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relBaseMap f g) (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.deRhamPlus f).obj :=
  Stacks.DeRhamBaseChange.deRhamPushforwardInt (𝟙 X) f (f ≫ g) g (Category.id_comp _)

/-- **The canonical map of de Rham complexes of the square `(𝟙 X, g)`, on sections**, is the map
`relSections` of forms. -/
theorem _root_.Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.deRhamPushforwardChain_f_apply (a : ℕ) (V : X.Opens)
    (y : Γ(Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms (f ≫ g) (a : ℤ), V)) :
    ((Stacks.DeRhamBaseChange.deRhamPushforwardChain (𝟙 X) f (f ≫ g) g
        (Category.id_comp _)).f a).val.app (op V) y = Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relSections f g a V y :=
  (Stacks.DeRhamBaseChange.pushforwardSquareIso_inv_val_app (𝟙 X) f (f ≫ g) g
    (Category.id_comp _) (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f (a : ℤ)) (op V)
    ((Stacks.DeRhamBaseChange.formsAdjoint (𝟙 X) f (f ≫ g) g (Category.id_comp _) a).val.app
      (op V) y)).trans
    (congrArg (fun φ => φ.val.app (op V) y)
      (Stacks.DeRhamBaseChange.formsAdjoint_eq_deRhamFormsPushforwardHom (𝟙 X) f (f ≫ g) g
        (Category.id_comp _) a))


/-- `relSections` commutes with restriction. -/
theorem _root_.Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relSections_restrict (a : ℕ) {V V' : X.Opens} (i : V' ⟶ V)
    (y : Γ(Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms (f ≫ g) (a : ℤ), V)) :
    (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f (a : ℤ)).presheaf.map i.op (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relSections f g a V y) =
      Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relSections f g a V' ((Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms (f ≫ g) (a : ℤ)).presheaf.map
        i.op y) :=
  (PresheafOfModules.naturality_apply ((Stacks.AlgebraicGeometry.Scheme.Hom.deRhamFormsPushforwardHom (𝟙 X) (f ≫ g) f g
    (Category.id_comp _)).app (a : ℤ)).val i.op y).symm

/-- **The canonical map of de Rham complexes, read on the sections over an object of the slice**:
through the identifications of the slice de Rham complexes with the sections and of the sections
of a direct image along the change of base rings with the sections, it is `relSections`. -/
theorem _root_.Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.slice_relPushforwardInt_apply (a : ℕ) (W : Over (⊤ : X.Opens))
    (z : ((Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.sliceDeRhamComplex (f ≫ g)).X a).obj (op W)) :
    (((Stacks.Cech.RingChange.pushSectionsIso (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relBaseMap f g) (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relBaseMap_base f g)
        (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.deRhamPlus f).obj).hom.f a).app (op W)).hom
      ((((Stacks.Cech.RingChange.natSectionsMap (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.baseSheaf (f ≫ g))
          (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relPushforwardInt f g)).f a).app (op W)).hom
        ((((Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.sliceToNat (f ≫ g)).f a).app (op W)).hom z)) =
      (((Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.sliceToNat f).f a).app (op W)).hom (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relSections f g a W.left z) := by
  change (((Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.deRhamPlus f).obj.X a).val.map (eqToHom (Stacks.Cech.RingChange.map_obj_eq
      (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relBaseMap f g) (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relBaseMap_base f g) W.left).symm).op).hom
    ((((Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relPushforwardInt f g).f a).val.app (op W.left)).hom
      ((((Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.sliceExtendXIso (f ≫ g) a).inv).app (op W)).hom z)) =
    ((((Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.sliceExtendXIso f a).inv).app (op W)).hom (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relSections f g a W.left z))
  let E' := (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamComplex (f ≫ g)).extendXIso ComplexShape.embeddingUpNat (i := a)
    (i' := (a : ℤ)) rfl
  let E := (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamComplex f).extendXIso ComplexShape.embeddingUpNat (i := a)
    (i' := (a : ℤ)) rfl
  change (((Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.deRhamPlus f).obj.X a).val.map (eqToHom (Stacks.Cech.RingChange.map_obj_eq
      (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relBaseMap f g) (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relBaseMap_base f g) W.left).symm).op).hom
    ((((Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relPushforwardInt f g).f a).val.app (op W.left)).hom
      ((E'.inv.val.app (op W.left)).hom z)) =
    (E.inv.val.app (op W.left)).hom (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relSections f g a W.left z)
  have hI := congrArg (fun φ => (φ.val.app (op W.left)).hom ((E'.inv.val.app (op W.left)).hom z))
    (Stacks.DeRhamBaseChange.deRhamPushforwardInt_f (𝟙 X) f (f ≫ g) g (Category.id_comp _) a)
  have hc : (E'.hom.val.app (op W.left)).hom ((E'.inv.val.app (op W.left)).hom z) = z :=
    congrArg (fun φ => (φ.val.app (op W.left)).hom z) E'.inv_hom_id
  refine (congrArg (((Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.deRhamPlus f).obj.X a).val.map (eqToHom (Stacks.Cech.RingChange.map_obj_eq
      (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relBaseMap f g) (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relBaseMap_base f g) W.left).symm).op).hom hI).trans ?_
  change (((Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.deRhamPlus f).obj.X a).val.map (eqToHom (Stacks.Cech.RingChange.map_obj_eq
      (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relBaseMap f g) (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relBaseMap_base f g) W.left).symm).op).hom
    ((E.inv.val.app (op W.left)).hom
      ((((Stacks.DeRhamBaseChange.deRhamPushforwardChain (𝟙 X) f (f ≫ g) g
        (Category.id_comp _)).f a).val.app (op W.left)).hom
        ((E'.hom.val.app (op W.left)).hom ((E'.inv.val.app (op W.left)).hom z)))) = _
  rw [hc]
  refine (congrArg (fun r => (((Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.deRhamPlus f).obj.X a).val.map (eqToHom
    (Stacks.Cech.RingChange.map_obj_eq (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relBaseMap f g) (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relBaseMap_base f g) W.left).symm).op).hom
      ((E.inv.val.app (op W.left)).hom r)) (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.deRhamPushforwardChain_f_apply f g a W.left z)).trans ?_
  refine (PresheafOfModules.naturality_apply E.inv.val (eqToHom (Stacks.Cech.RingChange.map_obj_eq
      (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relBaseMap f g) (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relBaseMap_base f g) W.left).symm).op _).symm.trans ?_
  exact congrArg (E.inv.val.app (op W.left)).hom
    (Stacks.Cech.RingChange.presheafOfModules_map_self _ _ _)


variable [IsAffine Y] [IsAffine S] [Smooth f] {ι : Type u} (U : ι → X.Opens) (hU : ⊤ = ⨆ i, U i)
  (haff : ∀ {m : ℕ} (t : Fin (m + 1) → ι), IsAffineOpen (inter U t)) [Fintype ι] [DecidableEq ι]

/-- The projection of a cochain to forms relative to `Y`, read on the slice, is `relSections`
componentwise. -/
theorem _root_.Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.sliceTot_projHom (n : ℤ) (x : TotX U (Stacks.AlgebraicGeometry.Scheme.Hom.sectionsDeRhamComplex (f ≫ g)) n)
    (i : TotIndex n) (t : Fin (i.val.1 + 1) → ι) :
    Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.sliceTot f U hU n ((Stacks.KatzOda.Cech.projHom (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.chartData f g U haff)
        (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.formsDataTotal f g U haff) (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.formsDataRel f g U haff)).totAddHom n x) i t =
      Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relSections f g i.val.2 (inter (coverObject U hU) t).left (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.sliceTot (f ≫ g) U hU n x
          i t) := by
  change (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f (i.val.2 : ℤ)).presheaf.map
      (homOfLE (le_of_eq (interOver_left_eq U (fun _ => le_top) t))).op
      (Stacks.KatzOda.Cech.projAt (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.chartData f g U haff) (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.formsDataTotal f g U haff)
        (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.formsDataRel f g U haff) i.val.2 t (x i t)) = _
  rw [Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.projAt_eq_relSections]
  exact Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relSections_restrict f g i.val.2 _ _

omit [IsAffine Y] [IsAffine S] [Smooth f] [Fintype ι] [DecidableEq ι] in
/-- The canonical map of de Rham complexes, read in the elementwise total complexes. -/
theorem _root_.Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.cechNatIso_hom_cech_relPushforwardInt (n : ℤ)
    (x : TotX U (Stacks.AlgebraicGeometry.Scheme.Hom.sectionsDeRhamComplex (f ≫ g)) n) :
    (((Stacks.Cech.RingChange.cechNatIso (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.baseSheaf (f ≫ g)) U hU
        (Stacks.Cech.RingChange.pushC (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relBaseMap f g) (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.deRhamPlus f).obj)
        (Stacks.Cech.RingChange.isZero_pushC_X (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relBaseMap f g) (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.deRhamPlus f).obj
          (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.isZero_deRhamPlus_X f))).hom.f n).hom
        ((((Stacks.Cech.Hypercohomology.cech (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.baseSheaf (f ≫ g)) U hU).map
          (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relPushforwardInt f g)).f n).hom (((Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.cechIso (f ≫ g) U hU).hom.f n).hom x))) =
      totMap (Stacks.Cech.RingChange.natSectionsMap (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.baseSheaf (f ≫ g)) (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relPushforwardInt f g)) n
        (totMap (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.sliceToNat (f ≫ g)) n (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.sliceTot (f ≫ g) U hU n x)) := by
  have h1 := Stacks.Cech.RingChange.cechNatIso_hom_f_naturality_apply (O := Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.baseSheaf (f ≫ g))
    (M := (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.deRhamPlus (f ≫ g)).obj)
    (M' := Stacks.Cech.RingChange.pushC (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relBaseMap f g) (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.deRhamPlus f).obj) U hU
    (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.isZero_deRhamPlus_X (f ≫ g))
    (Stacks.Cech.RingChange.isZero_pushC_X (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relBaseMap f g) (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.deRhamPlus f).obj
      (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.isZero_deRhamPlus_X f)) (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relPushforwardInt f g) n (((Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.cechIso (f ≫ g) U hU).hom.f n).hom x)
  convert h1.trans (congrArg _ (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.cechNatIso_hom_cechIso (f ≫ g) U hU n x)) using 2

/-- On the elementwise total complexes, the canonical map of de Rham complexes followed by the
identification of the sections of the direct image is the projection of forms
`Stacks.KatzOda.Cech.projHom`, read on the slices. -/
theorem _root_.Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.totMap_pushSectionsIso_relPushforwardInt (n : ℤ)
    (x : TotX U (Stacks.AlgebraicGeometry.Scheme.Hom.sectionsDeRhamComplex (f ≫ g)) n) :
    (totMap (Stacks.Cech.RingChange.pushSectionsIso (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relBaseMap f g) (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relBaseMap_base f g)
        (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.deRhamPlus f).obj).hom n
      (totMap (Stacks.Cech.RingChange.natSectionsMap (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.baseSheaf (f ≫ g)) (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relPushforwardInt f g)) n
        (totMap (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.sliceToNat (f ≫ g)) n (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.sliceTot (f ≫ g) U hU n x))) : TotX _ _ n) =
      totMap (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.sliceToNat f) n (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.sliceTot f U hU n ((Stacks.KatzOda.Cech.projHom
        (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.chartData f g U haff) (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.formsDataTotal f g U haff)
        (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.formsDataRel f g U haff)).totAddHom n x)) := by
  funext i t
  refine (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.slice_relPushforwardInt_apply f g i.val.2 (inter (coverObject U hU) t)
    (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.sliceTot (f ≫ g) U hU n x i t)).trans ?_
  exact congrArg (((Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.sliceToNat f).f i.val.2).app (op (inter (coverObject U hU) t))).hom
    (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.sliceTot_projHom f g U hU haff n x i t).symm

omit [IsAffine Y] [IsAffine S] [Smooth f] [Fintype ι] [DecidableEq ι] in
/-- The comparison `ecl`, applied to the image of a cochain under the canonical map of de Rham
complexes and read in the elementwise total complexes, is the image of the cochain read on the
slice under the canonical map of de Rham complexes and the identification of the sections. -/
theorem _root_.Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.cechNatIso_hom_ecl_cech (n : ℤ) (x : TotX U (Stacks.AlgebraicGeometry.Scheme.Hom.sectionsDeRhamComplex (f ≫ g)) n) :
    (((Stacks.Cech.RingChange.cechNatIso (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.baseSheaf f) U hU (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.deRhamPlus f).obj
        (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.isZero_deRhamPlus_X f)).hom.f n).hom
      (Stacks.Cech.RingChange.ecl (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relBaseMap f g) (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relBaseMap_base f g) U hU (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.deRhamPlus f).obj
        (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.isZero_deRhamPlus_X f) n
        ((((Stacks.Cech.Hypercohomology.cech (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.baseSheaf (f ≫ g)) U hU).map
          (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relPushforwardInt f g)).f n).hom (((Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.cechIso (f ≫ g) U hU).hom.f n).hom x)))) =
      totMap (Stacks.Cech.RingChange.pushSectionsIso (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relBaseMap f g) (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relBaseMap_base f g)
        (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.deRhamPlus f).obj).hom n
      (totMap (Stacks.Cech.RingChange.natSectionsMap (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.baseSheaf (f ≫ g)) (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relPushforwardInt f g)) n
        (totMap (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.sliceToNat (f ≫ g)) n (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.sliceTot (f ≫ g) U hU n x))) := by
  have e1 := Stacks.Cech.RingChange.cechNatIso_hom_ecl (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relBaseMap f g) (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relBaseMap_base f g) U hU
    (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.deRhamPlus f).obj (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.isZero_deRhamPlus_X f) n
    ((((Stacks.Cech.Hypercohomology.cech (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.baseSheaf (f ≫ g)) U hU).map
      (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relPushforwardInt f g)).f n).hom (((Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.cechIso (f ≫ g) U hU).hom.f n).hom x))
  have e2 := congrArg (totMap (Stacks.Cech.RingChange.pushSectionsIso (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relBaseMap f g)
    (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relBaseMap_base f g) (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.deRhamPlus f).obj).hom n)
    (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.cechNatIso_hom_cech_relPushforwardInt f g U hU n x)
  convert e1.trans e2 using 2

/-- **The comparison `ecl` of the total Čech complexes across the change of base rings, on the
image of the canonical map of de Rham complexes**, is the projection of forms
`Stacks.KatzOda.Cech.projHom`, read through the comparisons `cechIso`. -/
theorem _root_.Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.ecl_cech_relPushforwardInt (n : ℤ) (x : TotX U (Stacks.AlgebraicGeometry.Scheme.Hom.sectionsDeRhamComplex (f ≫ g)) n) :
    Stacks.Cech.RingChange.ecl (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relBaseMap f g) (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relBaseMap_base f g) U hU (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.deRhamPlus f).obj
        (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.isZero_deRhamPlus_X f) n
        ((((Stacks.Cech.Hypercohomology.cech (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.baseSheaf (f ≫ g)) U hU).map
          (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relPushforwardInt f g)).f n).hom (((Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.cechIso (f ≫ g) U hU).hom.f n).hom x)) =
      ((Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.cechIso f U hU).hom.f n).hom ((Stacks.KatzOda.Cech.projHom (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.chartData f g U haff)
        (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.formsDataTotal f g U haff) (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.formsDataRel f g U haff)).totAddHom n x) := by
  let C := Stacks.Cech.RingChange.cechNatIso (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.baseSheaf f) U hU (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.deRhamPlus f).obj
    (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.isZero_deRhamPlus_X f)
  have inj : Function.Injective (C.hom.f n).hom := fun a b hab =>
    (Stacks.Cech.RingChange.iso_hom_inv_f_apply _ C n a).symm.trans
      ((congrArg (C.inv.f n).hom hab).trans (Stacks.Cech.RingChange.iso_hom_inv_f_apply _ C n b))
  apply inj
  have e := (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.cechNatIso_hom_ecl_cech f g U hU n x).trans
    ((Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.totMap_pushSectionsIso_relPushforwardInt f g U hU haff n x).trans
      (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.cechNatIso_hom_cechIso f U hU n _).symm)
  convert e using 2

end RingChange


section Classes

open Stacks.Cech.Hypercohomology (cocycleClass toMor cechClass)
open Stacks.Cohomology.DerivedSectionsLeray Stacks.Cohomology.LerayCupPairing
open Stacks.Cohomology.CupProductAndDerivedPushforwardOnRingedSpaces
open Stacks.Cohomology.GlobalKunneth

attribute [local instance 2000] HasDerivedCategory.standard

variable {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S)

/-- A cocycle of the elementwise total Čech complex of the de Rham complex of `p` is carried by
`cechIso` to a cocycle of the total Čech complex of `(deRhamPlus p).obj`. -/
theorem _root_.Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.Θ_cocycle' {T : Scheme.{u}} (p : X ⟶ T) {ι : Type u} (U : ι → X.Opens)
    (hU : ⊤ = ⨆ i, U i) (n : ℤ) (z : TotX U (Stacks.AlgebraicGeometry.Scheme.Hom.sectionsDeRhamComplex p) n)
    (hz : ((cechTot U (Stacks.AlgebraicGeometry.Scheme.Hom.sectionsDeRhamComplex p)).d n (n + 1)).hom z = 0) :
    (((Stacks.Cech.Hypercohomology.cech (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.baseSheaf p) U hU).obj (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.deRhamPlus p).obj).d n
      (n + 1)).hom (((Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.cechIso p U hU).hom.f n).hom z) = 0 :=
  Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.Θ_cocycle p U hU n z hz

/-- **The class of a cocycle in `H^n_{dR}(X/T)` is its Čech class**, read through `sideA`. -/
theorem _root_.Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.classMap_cocycleClass_eq_sideA {T : Scheme.{u}} (p : X ⟶ T) {ι : Type u}
    (U : ι → X.Opens) (hU : ⊤ = ⨆ i, U i) (n : ℤ) (z : TotX U (Stacks.AlgebraicGeometry.Scheme.Hom.sectionsDeRhamComplex p) n)
    (hz : ((cechTot U (Stacks.AlgebraicGeometry.Scheme.Hom.sectionsDeRhamComplex p)).d n (n + 1)).hom z = 0) :
    (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.classMap p U hU n).hom ((cocycleClass n (toMor z) (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.toMor_comp_d_eq_zero _ hz)).hom 1) =
      (Stacks.Cech.RingChange.sideA (A := Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.baseSheaf p) U hU (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.deRhamPlus p) n).hom
        (Stacks.Cech.RingChange.cls _ n (((Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.cechIso p U hU).hom.f n).hom z)
          (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.Θ_cocycle' p U hU n z hz)) :=
  (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.classMap_cocycleClass p U hU n z hz).trans rfl


variable [IsAffine Y] [IsAffine S] [Smooth f] {ι : Type u} (U : ι → X.Opens) (hU : ⊤ = ⨆ i, U i)
  (haff : ∀ {m : ℕ} (t : Fin (m + 1) → ι), IsAffineOpen (inter U t)) [Fintype ι] [DecidableEq ι]

/-- **The Čech class over `f⁻¹𝒪_Y` of the projection of a cocycle** is the class over
`(f ≫ g)⁻¹𝒪_S` of the image of the cocycle under the canonical map of de Rham complexes, carried
by `h_* ⟶ Rh_*` and the Leray identification. -/
theorem _root_.Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.sideA_projHom_eq_sideA' (n : ℤ) (x : TotX U (Stacks.AlgebraicGeometry.Scheme.Hom.sectionsDeRhamComplex (f ≫ g)) n)
    (hz : (((Stacks.Cech.Hypercohomology.cech (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.baseSheaf (f ≫ g)) U hU).obj
      (Stacks.Cech.RingChange.pushC (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relBaseMap f g) (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.deRhamPlus f).obj)).d n (n + 1)).hom
      ((((Stacks.Cech.Hypercohomology.cech (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.baseSheaf (f ≫ g)) U hU).map
        (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relPushforwardInt f g)).f n).hom (((Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.cechIso (f ≫ g) U hU).hom.f n).hom x)) = 0)
    (hy : (((Stacks.Cech.Hypercohomology.cech (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.baseSheaf f) U hU).obj (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.deRhamPlus f).obj).d n
      (n + 1)).hom (((Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.cechIso f U hU).hom.f n).hom ((Stacks.KatzOda.Cech.projHom
        (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.chartData f g U haff) (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.formsDataTotal f g U haff) (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.formsDataRel f g U haff)).totAddHom n
          x)) = 0) :
    (Stacks.Cech.RingChange.sideA (A := Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.baseSheaf f) U hU (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.deRhamPlus f) n).hom
        (Stacks.Cech.RingChange.cls _ n _ hy) =
      (Stacks.Cech.RingChange.sideA' (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relBaseMap f g) U hU (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.deRhamPlus f) inferInstance n).hom
        (Stacks.Cech.RingChange.cls _ n _ hz) := by
  have e1 := Stacks.Cech.RingChange.sideA'_cls (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relBaseMap f g) (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relBaseMap_base f g) U hU
    (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.deRhamPlus f) inferInstance n _ hz
  refine Eq.trans ?_ e1.symm
  have e2 := congrArg (Stacks.Cech.RingChange.sideA (A := Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.baseSheaf f) U hU (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.deRhamPlus f) n).hom
    (Stacks.Cech.RingChange.cls_congr
      ((Stacks.Cech.Hypercohomology.cech (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.baseSheaf f) U hU).obj (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.deRhamPlus f).obj) n
      (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.ecl_cech_relPushforwardInt f g U hU haff n x).symm hy
      (Stacks.Cech.RingChange.ecl_cocycle (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relBaseMap f g) (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.relBaseMap_base f g) U hU
        (Stacks.AlgebraicGeometry.DeRhamKatzOdaCech.deRhamPlus f).obj (Stacks.Cech.RingChange.isZero_of_isStrictlyGE_zero inferInstance)
        n _ hz))
  convert e2 using 2

end Classes

end AlgebraicGeometry.DeRhamKatzOdaCech

end
