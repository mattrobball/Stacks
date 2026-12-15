module

public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.MayerVietorisExt
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.MayerVietorisTag
import StacksCore.Tactic.StacksAttribute

/-!
# The maps of the Mayer–Vietoris sequence of homomorphisms

Let `(U ⊆ X, j_V : V ⟶ X)` be an elementary distinguished square of algebraic spaces over a
scheme `S`, let `P = U ×_X V` and let `E`, `F` be objects of `D(𝒪_X)`.  Stacks 08H9 is the
Mayer–Vietoris long exact sequence

`⋯ ⟶ Ext⁻¹(E|_P, F|_P) ⟶ Hom(E, F) ⟶ Hom(E|_U, F|_U) ⊕ Hom(E|_V, F|_V) ⟶ Hom(E|_P, F|_P) ⟶ ⋯`

whose maps are, in the source, the restrictions along the morphisms of the square, their
difference over the intersection, and the connecting homomorphism of the Mayer–Vietoris
distinguished triangle.  `StacksFrontier.AlgebraicGeometry.Spaces.Perfect.MayerVietorisExt` obtains
the exactness with its three maps quantified over.  This file says what they are.

## Main definitions

* `CategoryTheory.comparisonShiftedHomMap`: the map `Ext^n(E|_U, F|_U) ⟶ Ext^n(E|_P, F|_P)`
  induced by a comparison `j_{P!}((-)|_P) ⟶ j_{U!}((-)|_U)` of extensions by zero, read through
  the identifications of Stacks 08FJ.
* `CategoryTheory.mayerVietorisShiftedHomBoundary`: the connecting homomorphism attached to a
  connecting morphism of the Mayer–Vietoris triangle.
* `AlgebraicGeometry.Space.edsDerivedHomRestrictionOpen`,
  `AlgebraicGeometry.Space.edsDerivedHomRestrictionEtale` and
  `AlgebraicGeometry.Space.edsDerivedHomBoundary`: those three for an elementary distinguished
  square and the extension by zero `AlgebraicGeometry.Space.etaleModuleLowerShriek`.

## Main results

* `CategoryTheory.Adjunction.mapDerivedCategory_counit_eq`: **the derived form of the counit of
  an adjunction of exact functors is the counit of the derived adjunction.**  This is what turns
  the first map of the sequence into a restriction map; the triangle of Stacks 08GV is built from
  the former and the identification of Stacks 08FJ is built from the latter.
* `CategoryTheory.Adjunction.shiftedHomMapDerivedCategoryEquiv_derivedCounit`: across the
  identification of Stacks 08FJ, precomposition with that counit is the action
  `CategoryTheory.ShiftedHom.map` of derived restriction.
* `CategoryTheory.comparisonShiftedHomMap_map`: a comparison compatible with the counits induces
  restriction to the intersection.
* `CategoryTheory.mayerVietoris_shiftedHom_longExactSequence_restrictions`: for a Mayer–Vietoris
  triangle of three exact adjunctions, the sequence **with those maps** is exact at each of its
  three kinds of spot and in every integer degree.
* `AlgebraicGeometry.Space.exists_mem_distTriang_edsDerivedShriekMayerVietoris`: part (2) of
  Stacks 08GV read at the composites of the derived functors, which is the triangle the
  connecting homomorphism comes from.
* `AlgebraicGeometry.Space.edsDerivedHomRestrictionOpen_map` and
  `AlgebraicGeometry.Space.edsDerivedHomRestrictionEtale_map`: each of the two maps out of the
  summands carries the restriction of a morphism of `D(𝒪_X)` to the restriction of that morphism
  to the intersection.

Stacks 08H9 itself is registered on
`AlgebraicGeometry.Space.mayerVietoris_derivedHom_longExactSequence_of_eds_lowerShriek` of
`StacksFrontier.AlgebraicGeometry.Spaces.Perfect.MayerVietorisExtTag`, which assembles these.

## Implementation notes

The content of the file is the identification of the counit.  The triangle of Stacks 08GV is
built from `CategoryTheory.NatTrans.mapDerivedCategory` of the degreewise counit, read
through the comparison `CategoryTheory.Functor.mapDerivedCategoryComp` of the derived functor of
a composite and the comparison `CategoryTheory.Functor.mapDerivedCategoryIdIso` for the identity;
the identification of homomorphism groups is built from the counit of
`CategoryTheory.Adjunction.mapDerivedCategory`, the localization of the degreewise adjunction.
That the two agree is proved where a transformation out of a localized category is determined,
namely on the image of `DerivedCategory.Q`: `CategoryTheory.Localization.natTrans_ext` reduces it
to a computation with the three comparisons at a cochain complex, which is then a degreewise
identity.  The two `Q`-formulas that the computation needs,
`CategoryTheory.Functor.mapDerivedCategoryComp_inv_app_Q` and
`CategoryTheory.Functor.mapDerivedCategoryIdIso_hom_app_Q`, are proved here; the second has to
cross from `DerivedCategory.Qh` to `DerivedCategory.Q`, since the comparison for the identity is
a lift along the first, and that crossing goes through
`CategoryTheory.DerivedCategory.quotientCompQhIso` because `Qh` carries `no_expose`.

The two maps out of the summands are *not* produced from a restriction-of-a-restriction functor:
that would need the comparison of the two legs of the square on derived categories to commute
with the shift.  They are produced from the comparisons of the square, and
`AlgebraicGeometry.Space.edsDerivedHomRestrictionOpen_map` is what says that such a comparison
really does restrict — it carries the restriction of `x` to `U` to the restriction of `x` to `P`.

The three geometric maps are given names, and the carrier of the tag mentions those names rather
than their definitions; written out inline they make the statement unreadable, and elaborating
the structure maps of the triangle through a wrapper is what exhausts the heartbeat budget in
this chapter.
-/

attribute [local instance] Stacks.AlgebraicGeometry.Space.etaleModuleLowerShriek_additive
attribute [local instance] Stacks.AlgebraicGeometry.Space.preservesFiniteLimits_etaleModuleLowerShriek
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

attribute [local instance] HasDerivedCategory.standard

section Comparisons

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]
  {C₃ : Type u₃} [Category.{v₃} C₃] [Abelian C₃] [HasDerivedCategory.{w₃} C₃]

/-- The comparison of the derived functor of a composite with the composite of the derived
functors, at an object in the image of the localization. -/
theorem _root_.Stacks.CategoryTheory.Functor.mapDerivedCategoryComp_inv_app_Q (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (K : CochainComplex C₁ ℤ) :
    (Stacks.CategoryTheory.Functor.mapDerivedCategoryComp F G).inv.app (DerivedCategory.Q.obj K) =
      G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app K) ≫
        G.mapDerivedCategoryFactors.hom.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
        DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G))
            (ComplexShape.up ℤ)).hom.app K) ≫
        (F ⋙ G).mapDerivedCategoryFactors.inv.app K := by
  rw [Stacks.CategoryTheory.Functor.mapDerivedCategoryComp, Localization.liftNatIso_inv,
    Localization.liftNatTrans_app]
  simp [Localization.Lifting.iso]

/-- The comparison of the derived functor of the identity with the identity, at an object in the
image of the localization. -/
theorem _root_.Stacks.CategoryTheory.Functor.mapDerivedCategoryIdIso_hom_app_Q (K : CochainComplex C₁ ℤ) :
    (𝟭 C₁).mapDerivedCategoryFactors.inv.app K ≫
        (Functor.mapDerivedCategoryIdIso _).hom.app (DerivedCategory.Q.obj K) =
      DerivedCategory.Q.map
        ((Functor.mapHomologicalComplexIdIso C₁ (ComplexShape.up ℤ)).hom.app K) := by
  rw [Functor.mapDerivedCategoryIdIso_hom_app, Iso.inv_hom_id_app_assoc]

end Comparisons

section Counit

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasDerivedCategory.{w₁} C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasDerivedCategory.{w₂} D]
  {L : C ⥤ D} {R : D ⥤ C} [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]

omit [HasDerivedCategory C] [HasDerivedCategory D] [PreservesFiniteLimits L]
  [PreservesFiniteColimits L] [PreservesFiniteLimits R] [PreservesFiniteColimits R] in
/-- The counit of an adjunction of exact functors, degreewise on cochain complexes, read
through the two comparisons for a composite and for the identity. -/
private theorem _root_.Stacks.CategoryTheory.counit_mapHomologicalComplex_key (adj : L ⊣ R) (K : CochainComplex D ℤ) :
    (Functor.mapHomologicalComplexCompIso (Iso.refl (R ⋙ L))
          (ComplexShape.up ℤ)).hom.app K ≫
        (NatTrans.mapHomologicalComplex adj.counit (ComplexShape.up ℤ)).app K ≫
        (Functor.mapHomologicalComplexIdIso D (ComplexShape.up ℤ)).hom.app K =
      ((Stacks.CategoryTheory.Adjunction.mapHomologicalComplex adj (ComplexShape.up ℤ))).counit.app K := by
  ext i
  simp [Stacks.CategoryTheory.Adjunction.mapHomologicalComplex]

/-- **The derived form of the counit of an adjunction of exact functors is the counit of the
derived adjunction.** -/
theorem _root_.Stacks.CategoryTheory.Adjunction.mapDerivedCategory_counit_eq (adj : L ⊣ R) :
    (Stacks.CategoryTheory.Functor.mapDerivedCategoryComp R L).inv ≫
        NatTrans.mapDerivedCategory adj.counit ≫
        (Functor.mapDerivedCategoryIdIso _).hom =
      (Stacks.CategoryTheory.Adjunction.mapDerivedCategory adj).counit := by
  refine Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso D (ComplexShape.up ℤ)) fun K => ?_
  rw [NatTrans.comp_app, NatTrans.comp_app, Stacks.CategoryTheory.Functor.mapDerivedCategoryComp_inv_app_Q,
    Stacks.CategoryTheory.NatTrans.mapDerivedCategory_app_Q,
    Stacks.CategoryTheory.Adjunction.mapDerivedCategory, Adjunction.localization_counit_app]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [Stacks.CategoryTheory.Functor.mapDerivedCategoryIdIso_hom_app_Q, ← Functor.map_comp, ← Functor.map_comp,
    Stacks.CategoryTheory.counit_mapHomologicalComplex_key]
  simp only [Iso.symm_inv]

/-- **Across the identification of Stacks 08FJ, precomposition with the counit of the derived
adjunction is the action of derived restriction on shifted morphisms.** -/
theorem _root_.Stacks.CategoryTheory.Adjunction.shiftedHomMapDerivedCategoryEquiv_counit (adj : L ⊣ R)
    (E F : DerivedCategory D) (n : ℤ) (x : E ⟶ F⟦n⟧) :
    (Stacks.CategoryTheory.Adjunction.shiftedHomMapDerivedCategoryEquiv adj (R.mapDerivedCategory.obj E) F n
        ((Stacks.CategoryTheory.Adjunction.mapDerivedCategory adj).counit.app E ≫ x)) =
      ShiftedHom.map x R.mapDerivedCategory := by
  simp [Stacks.CategoryTheory.Adjunction.shiftedHomMapDerivedCategoryEquiv, Stacks.ExtensionByZero.postcompAddEquiv,
    Adjunction.homEquiv_unit, ShiftedHom.map]

/-- The derived counit of an adjunction of exact functors, read at an object: the composite of
the comparison of the derived functor of a composite, the derived form of the counit, and the
comparison of the derived functor of the identity. -/
theorem _root_.Stacks.CategoryTheory.Adjunction.derivedCounit_app (adj : L ⊣ R) (E : DerivedCategory D) :
    (Stacks.CategoryTheory.Functor.mapDerivedCategoryComp R L).inv.app E ≫
        (NatTrans.mapDerivedCategory adj.counit).app E ≫
        (Functor.mapDerivedCategoryIdIso _).hom.app E =
      (Stacks.CategoryTheory.Adjunction.mapDerivedCategory adj).counit.app E := by
  simpa only [NatTrans.comp_app] using
    NatTrans.congr_app (Stacks.CategoryTheory.Adjunction.mapDerivedCategory_counit_eq adj) E

/-- **The restriction map of the Mayer–Vietoris sequence is the action of derived restriction on
shifted morphisms.** -/
theorem _root_.Stacks.CategoryTheory.Adjunction.shiftedHomMapDerivedCategoryEquiv_derivedCounit (adj : L ⊣ R)
    (E F : DerivedCategory D) (n : ℤ) (x : E ⟶ F⟦n⟧) :
    (Stacks.CategoryTheory.Adjunction.shiftedHomMapDerivedCategoryEquiv adj (R.mapDerivedCategory.obj E) F n
        ((Stacks.CategoryTheory.Functor.mapDerivedCategoryComp R L).inv.app E ≫
          (NatTrans.mapDerivedCategory adj.counit).app E ≫
          (Functor.mapDerivedCategoryIdIso _).hom.app E ≫ x)) =
      ShiftedHom.map x R.mapDerivedCategory := by
  have h := (Stacks.CategoryTheory.Adjunction.shiftedHomMapDerivedCategoryEquiv_counit adj E F n x)
  rwa [← Stacks.CategoryTheory.Adjunction.derivedCounit_app adj E, Category.assoc, Category.assoc] at h

/-- The inverse form of `Adjunction.shiftedHomMapDerivedCategoryEquiv_derivedCounit`. -/
theorem _root_.Stacks.CategoryTheory.Adjunction.shiftedHomMapDerivedCategoryEquiv_symm_map (adj : L ⊣ R)
    (E F : DerivedCategory D) (n : ℤ) (x : E ⟶ F⟦n⟧) :
    ((Stacks.CategoryTheory.Adjunction.shiftedHomMapDerivedCategoryEquiv adj (R.mapDerivedCategory.obj E) F n)).symm
        (ShiftedHom.map x R.mapDerivedCategory) =
      (Stacks.CategoryTheory.Functor.mapDerivedCategoryComp R L).inv.app E ≫
        (NatTrans.mapDerivedCategory adj.counit).app E ≫
        (Functor.mapDerivedCategoryIdIso _).hom.app E ≫ x :=
  (AddEquiv.symm_apply_eq _).2
    ((Stacks.CategoryTheory.Adjunction.shiftedHomMapDerivedCategoryEquiv_derivedCounit adj E F n x)).symm

end Counit

section Factor

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasDerivedCategory.{w₁} C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasDerivedCategory.{w₂} D]
  {CP : Type u₃} [Category.{v₃} CP] [Abelian CP] [HasDerivedCategory.{w₃} CP]
  {L : C ⥤ D} {R : D ⥤ C} [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
  {LP : CP ⥤ D} {RP : D ⥤ CP} [LP.Additive] [PreservesFiniteLimits LP]
  [PreservesFiniteColimits LP] [RP.Additive] [PreservesFiniteLimits RP]
  [PreservesFiniteColimits RP]

/-- **A comparison of left adjoints compatible with the counits stays compatible with the
derived counits.** -/
theorem _root_.Stacks.CategoryTheory.derivedComparison_comp_derivedCounit (adj : L ⊣ R) (adjP : LP ⊣ RP)
    (c : RP ⋙ LP ⟶ R ⋙ L) (hc : c ≫ adj.counit = adjP.counit) :
    ((Stacks.CategoryTheory.Functor.mapDerivedCategoryComp RP LP).inv ≫ NatTrans.mapDerivedCategory c ≫
          (Stacks.CategoryTheory.Functor.mapDerivedCategoryComp R L).hom) ≫
        ((Stacks.CategoryTheory.Functor.mapDerivedCategoryComp R L).inv ≫
          NatTrans.mapDerivedCategory adj.counit ≫
          (Functor.mapDerivedCategoryIdIso _).hom) =
      (Stacks.CategoryTheory.Functor.mapDerivedCategoryComp RP LP).inv ≫
        NatTrans.mapDerivedCategory adjP.counit ≫
        (Functor.mapDerivedCategoryIdIso _).hom := by
  rw [← hc, Stacks.CategoryTheory.NatTrans.mapDerivedCategory_comp]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- **The map out of the intersection term is the restriction to the intersection, on the
restrictions of a morphism of the ambient derived category.** -/
theorem _root_.Stacks.CategoryTheory.shiftedHomMapDerivedCategoryEquiv_comparison (adj : L ⊣ R) (adjP : LP ⊣ RP)
    (c : RP ⋙ LP ⟶ R ⋙ L) (hc : c ≫ adj.counit = adjP.counit)
    (E F : DerivedCategory D) (n : ℤ) (x : E ⟶ F⟦n⟧) :
    (Stacks.CategoryTheory.Adjunction.shiftedHomMapDerivedCategoryEquiv adjP (RP.mapDerivedCategory.obj E) F n
        (((Stacks.CategoryTheory.Functor.mapDerivedCategoryComp RP LP).inv.app E ≫
            (NatTrans.mapDerivedCategory c).app E ≫
            (Stacks.CategoryTheory.Functor.mapDerivedCategoryComp R L).hom.app E) ≫
          ((Stacks.CategoryTheory.Adjunction.shiftedHomMapDerivedCategoryEquiv adj (R.mapDerivedCategory.obj E) F n)).symm
            (ShiftedHom.map x R.mapDerivedCategory))) =
      ShiftedHom.map x RP.mapDerivedCategory := by
  have h := NatTrans.congr_app (Stacks.CategoryTheory.derivedComparison_comp_derivedCounit adj adjP c hc) E
  simp only [NatTrans.comp_app] at h
  rw [(Stacks.CategoryTheory.Adjunction.shiftedHomMapDerivedCategoryEquiv_symm_map adj E F n x),
    ← (Stacks.CategoryTheory.Adjunction.shiftedHomMapDerivedCategoryEquiv_derivedCounit adjP E F n x)]
  congr 1
  simpa only [Category.assoc] using h =≫ x

end Factor

section Sequence

variable {AX : Type*} [Category* AX] [Abelian AX] [HasDerivedCategory AX]
  {AU : Type*} [Category* AU] [Abelian AU] [HasDerivedCategory AU]
  {AV : Type*} [Category* AV] [Abelian AV] [HasDerivedCategory AV]
  {AP : Type*} [Category* AP] [Abelian AP] [HasDerivedCategory AP]
  {rU : AX ⥤ AU} {shriekU : AU ⥤ AX} {rV : AX ⥤ AV} {shriekV : AV ⥤ AX}
  {rP : AX ⥤ AP} {shriekP : AP ⥤ AX}
  [rU.Additive] [PreservesFiniteLimits rU] [PreservesFiniteColimits rU]
  [shriekU.Additive] [PreservesFiniteLimits shriekU] [PreservesFiniteColimits shriekU]
  [rV.Additive] [PreservesFiniteLimits rV] [PreservesFiniteColimits rV]
  [shriekV.Additive] [PreservesFiniteLimits shriekV] [PreservesFiniteColimits shriekV]
  [rP.Additive] [PreservesFiniteLimits rP] [PreservesFiniteColimits rP]
  [shriekP.Additive] [PreservesFiniteLimits shriekP] [PreservesFiniteColimits shriekP]

/-- Exactness is transported along three additive equivalences described pointwise. -/
private theorem _root_.Stacks.CategoryTheory.exact_of_conj_addEquiv {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Type*}
    [AddCommGroup X₁] [AddCommGroup X₂] [AddCommGroup X₃]
    [AddCommGroup Y₁] [AddCommGroup Y₂] [AddCommGroup Y₃]
    (e₁ : X₁ ≃+ Y₁) (e₂ : X₂ ≃+ Y₂) (e₃ : X₃ ≃+ Y₃)
    {g₁₂ : Y₁ →+ Y₂} {g₂₃ : Y₂ →+ Y₃} (H : Function.Exact g₁₂ g₂₃)
    {f₁₂ : X₁ → X₂} {f₂₃ : X₂ → X₃}
    (h₁₂ : ∀ x, g₁₂ (e₁ x) = e₂ (f₁₂ x)) (h₂₃ : ∀ x, g₂₃ (e₂ x) = e₃ (f₂₃ x)) :
    Function.Exact f₁₂ f₂₃ := by
  have hf₁₂ : f₁₂ = ⇑(e₂.symm.toAddMonoidHom.comp (g₁₂.comp e₁.toAddMonoidHom)) :=
    funext fun x => by simp [h₁₂]
  have hf₂₃ : f₂₃ = ⇑(e₃.symm.toAddMonoidHom.comp (g₂₃.comp e₂.toAddMonoidHom)) :=
    funext fun x => by simp [h₂₃]
  rw [hf₁₂, hf₂₃]
  exact Function.Exact.of_ladder_addEquiv_of_exact' e₁ e₂ e₃
    (AddMonoidHom.ext fun x => by simp) (AddMonoidHom.ext fun x => by simp) H

/-- **The pair of the two derived restrictions of a shifted morphism corresponds, under the two
identifications of Stacks 08FJ, to the pair of its composites with the two derived counits**:
the first map of the Mayer–Vietoris sequence is the pair of the two restrictions. -/
private theorem _root_.Stacks.CategoryTheory.shiftedHomRestriction_eq_restrictions (adjU : shriekU ⊣ rU) (adjV : shriekV ⊣ rV)
    (E F : DerivedCategory AX) (n : ℤ) (x : E ⟶ F⟦n⟧) :
    Stacks.CategoryTheory.Pretriangulated.shiftedHomRestriction
        ((Stacks.CategoryTheory.Functor.mapDerivedCategoryComp rU shriekU).inv.app E ≫
          (NatTrans.mapDerivedCategory adjU.counit).app E ≫
          (Functor.mapDerivedCategoryIdIso _).hom.app E)
        ((Stacks.CategoryTheory.Functor.mapDerivedCategoryComp rV shriekV).inv.app E ≫
          (NatTrans.mapDerivedCategory adjV.counit).app E ≫
          (Functor.mapDerivedCategoryIdIso _).hom.app E) F n x =
      (((Stacks.CategoryTheory.Adjunction.shiftedHomMapDerivedCategoryEquiv adjU (rU.mapDerivedCategory.obj E) F n)).symm
          (ShiftedHom.map x rU.mapDerivedCategory),
        ((Stacks.CategoryTheory.Adjunction.shiftedHomMapDerivedCategoryEquiv adjV (rV.mapDerivedCategory.obj E) F n)).symm
          (ShiftedHom.map x rV.mapDerivedCategory)) := by
  rw [Stacks.CategoryTheory.Pretriangulated.shiftedHomRestriction_apply, (Stacks.CategoryTheory.Adjunction.shiftedHomMapDerivedCategoryEquiv_symm_map adjU E F n x),
    (Stacks.CategoryTheory.Adjunction.shiftedHomMapDerivedCategoryEquiv_symm_map adjV E F n x)]
  simp only [Category.assoc]

/-- **The Mayer–Vietoris combination of the two derived comparisons corresponds, under the
identifications of Stacks 08FJ, to the difference of the two maps they induce**: the second map
of the Mayer–Vietoris sequence is that difference. -/
private theorem _root_.Stacks.CategoryTheory.shiftedHomDifference_eq_sub (adjU : shriekU ⊣ rU) (adjV : shriekV ⊣ rV)
    (adjP : shriekP ⊣ rP) (cO : rP ⋙ shriekP ⟶ rU ⋙ shriekU)
    (cE : rP ⋙ shriekP ⟶ rV ⋙ shriekV) (E F : DerivedCategory AX) (n : ℤ)
    (w : (rU.mapDerivedCategory.obj E ⟶ (rU.mapDerivedCategory.obj F)⟦n⟧) ×
      (rV.mapDerivedCategory.obj E ⟶ (rV.mapDerivedCategory.obj F)⟦n⟧)) :
    Stacks.CategoryTheory.Pretriangulated.shiftedHomDifference
        ((Stacks.CategoryTheory.Functor.mapDerivedCategoryComp rP shriekP).inv.app E ≫
          (NatTrans.mapDerivedCategory cO).app E ≫
          (Stacks.CategoryTheory.Functor.mapDerivedCategoryComp rU shriekU).hom.app E)
        (-((Stacks.CategoryTheory.Functor.mapDerivedCategoryComp rP shriekP).inv.app E ≫
          (NatTrans.mapDerivedCategory cE).app E ≫
          (Stacks.CategoryTheory.Functor.mapDerivedCategoryComp rV shriekV).hom.app E)) F n
        (((Stacks.CategoryTheory.Adjunction.shiftedHomMapDerivedCategoryEquiv adjU (rU.mapDerivedCategory.obj E) F n)).symm w.1,
          ((Stacks.CategoryTheory.Adjunction.shiftedHomMapDerivedCategoryEquiv adjV (rV.mapDerivedCategory.obj E) F n)).symm w.2) =
      ((Stacks.CategoryTheory.Adjunction.shiftedHomMapDerivedCategoryEquiv adjP (rP.mapDerivedCategory.obj E) F n)).symm
        (((Stacks.CategoryTheory.Adjunction.shiftedHomMapDerivedCategoryEquiv adjP (rP.mapDerivedCategory.obj E) F n))
            (((Stacks.CategoryTheory.Functor.mapDerivedCategoryComp rP shriekP).inv.app E ≫
                (NatTrans.mapDerivedCategory cO).app E ≫
                (Stacks.CategoryTheory.Functor.mapDerivedCategoryComp rU shriekU).hom.app E) ≫
              ((Stacks.CategoryTheory.Adjunction.shiftedHomMapDerivedCategoryEquiv adjU
                (rU.mapDerivedCategory.obj E) F n)).symm w.1) -
          ((Stacks.CategoryTheory.Adjunction.shiftedHomMapDerivedCategoryEquiv adjP (rP.mapDerivedCategory.obj E) F n))
            (((Stacks.CategoryTheory.Functor.mapDerivedCategoryComp rP shriekP).inv.app E ≫
                (NatTrans.mapDerivedCategory cE).app E ≫
                (Stacks.CategoryTheory.Functor.mapDerivedCategoryComp rV shriekV).hom.app E) ≫
              ((Stacks.CategoryTheory.Adjunction.shiftedHomMapDerivedCategoryEquiv adjV
                (rV.mapDerivedCategory.obj E) F n)).symm w.2)) := by
  rw [map_sub, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, Stacks.CategoryTheory.Pretriangulated.shiftedHomDifference_apply,
    Preadditive.neg_comp, ← sub_eq_add_neg]

/-- **The map on shifted morphism groups induced by a comparison of extensions by zero.**  For a
natural transformation `c : j_{P!}((-)|_P) ⟶ j_{U!}((-)|_U)`, this is the map
`Ext^n(E|_U, F|_U) ⟶ Ext^n(E|_P, F|_P)` obtained by precomposing with the derived form of `c`,
read through the two identifications of Stacks 08FJ.  When `c` is compatible with the counits
it carries the restriction of a morphism of `D(𝒪_X)` to `U` to its restriction to `P`, by
`CategoryTheory.comparisonShiftedHomMap_map`. -/
def _root_.Stacks.CategoryTheory.comparisonShiftedHomMap (adjU : shriekU ⊣ rU) (adjP : shriekP ⊣ rP)
    (c : rP ⋙ shriekP ⟶ rU ⋙ shriekU) (E F : DerivedCategory AX) (n : ℤ) :
    (rU.mapDerivedCategory.obj E ⟶ (rU.mapDerivedCategory.obj F)⟦n⟧) →+
      (rP.mapDerivedCategory.obj E ⟶ (rP.mapDerivedCategory.obj F)⟦n⟧) :=
  ((Stacks.CategoryTheory.Adjunction.shiftedHomMapDerivedCategoryEquiv adjP (rP.mapDerivedCategory.obj E) F n)).toAddMonoidHom.comp
    ((Stacks.CategoryTheory.Pretriangulated.shiftedHomPrecomp ((Stacks.CategoryTheory.Functor.mapDerivedCategoryComp rP shriekP).inv.app E ≫
        (NatTrans.mapDerivedCategory c).app E ≫
        (Stacks.CategoryTheory.Functor.mapDerivedCategoryComp rU shriekU).hom.app E) F n).comp
      ((Stacks.CategoryTheory.Adjunction.shiftedHomMapDerivedCategoryEquiv adjU
        (rU.mapDerivedCategory.obj E) F n)).symm.toAddMonoidHom)

/-- **A comparison compatible with the counits induces restriction to the intersection.**  The
map of `CategoryTheory.comparisonShiftedHomMap` carries the restriction of `x : E ⟶ F⟦n⟧` to `U`
to the restriction of `x` to `P`. -/
theorem _root_.Stacks.CategoryTheory.comparisonShiftedHomMap_map (adjU : shriekU ⊣ rU) (adjP : shriekP ⊣ rP)
    (c : rP ⋙ shriekP ⟶ rU ⋙ shriekU) (hc : c ≫ adjU.counit = adjP.counit)
    (E F : DerivedCategory AX) (n : ℤ) (x : E ⟶ F⟦n⟧) :
    Stacks.CategoryTheory.comparisonShiftedHomMap adjU adjP c E F n (ShiftedHom.map x rU.mapDerivedCategory) =
      ShiftedHom.map x rP.mapDerivedCategory :=
  Stacks.CategoryTheory.shiftedHomMapDerivedCategoryEquiv_comparison adjU adjP c hc E F n x

/-- **The connecting homomorphism of the Mayer–Vietoris sequence of a triangle.**  It is
composition with the third map `δ` of the Mayer–Vietoris triangle, read through the
identification of Stacks 08FJ over the intersection. -/
def _root_.Stacks.CategoryTheory.mayerVietorisShiftedHomBoundary (adjU : shriekU ⊣ rU) (adjV : shriekV ⊣ rV)
    (adjP : shriekP ⊣ rP) (cO : rP ⋙ shriekP ⟶ rU ⋙ shriekU)
    (cE : rP ⋙ shriekP ⟶ rV ⋙ shriekV) (E F : DerivedCategory AX)
    (δ : E ⟶ (shriekP.mapDerivedCategory.obj (rP.mapDerivedCategory.obj E))⟦(1 : ℤ)⟧) (n : ℤ) :
    (rP.mapDerivedCategory.obj E ⟶ (rP.mapDerivedCategory.obj F)⟦n⟧) →+ (E ⟶ F⟦n + 1⟧) :=
  (Stacks.CategoryTheory.Pretriangulated.biprodTriangleShiftedHomδ
      ((Stacks.CategoryTheory.Functor.mapDerivedCategoryComp rP shriekP).inv.app E ≫
        (NatTrans.mapDerivedCategory cO).app E ≫
        (Stacks.CategoryTheory.Functor.mapDerivedCategoryComp rU shriekU).hom.app E)
      (-((Stacks.CategoryTheory.Functor.mapDerivedCategoryComp rP shriekP).inv.app E ≫
        (NatTrans.mapDerivedCategory cE).app E ≫
        (Stacks.CategoryTheory.Functor.mapDerivedCategoryComp rV shriekV).hom.app E))
      ((Stacks.CategoryTheory.Functor.mapDerivedCategoryComp rU shriekU).inv.app E ≫
        (NatTrans.mapDerivedCategory adjU.counit).app E ≫
        (Functor.mapDerivedCategoryIdIso _).hom.app E)
      ((Stacks.CategoryTheory.Functor.mapDerivedCategoryComp rV shriekV).inv.app E ≫
        (NatTrans.mapDerivedCategory adjV.counit).app E ≫
        (Functor.mapDerivedCategoryIdIso _).hom.app E) δ F n (n + 1) rfl).comp
    ((Stacks.CategoryTheory.Adjunction.shiftedHomMapDerivedCategoryEquiv adjP
      (rP.mapDerivedCategory.obj E) F n)).symm.toAddMonoidHom

/-- **The connecting homomorphism is composition with `δ`.** -/
theorem _root_.Stacks.CategoryTheory.mayerVietorisShiftedHomBoundary_apply (adjU : shriekU ⊣ rU) (adjV : shriekV ⊣ rV)
    (adjP : shriekP ⊣ rP) (cO : rP ⋙ shriekP ⟶ rU ⋙ shriekU)
    (cE : rP ⋙ shriekP ⟶ rV ⋙ shriekV) (E F : DerivedCategory AX)
    (δ : E ⟶ (shriekP.mapDerivedCategory.obj (rP.mapDerivedCategory.obj E))⟦(1 : ℤ)⟧) (n : ℤ)
    (z : rP.mapDerivedCategory.obj E ⟶ (rP.mapDerivedCategory.obj F)⟦n⟧) :
    Stacks.CategoryTheory.mayerVietorisShiftedHomBoundary adjU adjV adjP cO cE E F δ n z =
      δ ≫ (((Stacks.CategoryTheory.Adjunction.shiftedHomMapDerivedCategoryEquiv adjP
            (rP.mapDerivedCategory.obj E) F n)).symm z)⟦(1 : ℤ)⟧' ≫
        (shiftFunctorAdd' (DerivedCategory AX) n 1 (n + 1) rfl).inv.app F :=
  Stacks.CategoryTheory.Pretriangulated.biprodTriangleShiftedHomδ_apply _ _ _ _ δ F n (n + 1) rfl _

/-- **The Mayer–Vietoris long exact sequence of a triangle of three exact adjunctions, with its
maps.**  The first map of the sequence is the pair of the actions of the two derived restrictions
on shifted morphisms; the second is the difference of two maps into the shifted morphisms over
the intersection, each of which carries the restriction of a morphism of the ambient derived
category to its restriction to the intersection; and the connecting map is the one attached to
the given triangle. -/
theorem _root_.Stacks.CategoryTheory.mayerVietoris_shiftedHom_longExactSequence_restrictions
    (adjU : shriekU ⊣ rU) (adjV : shriekV ⊣ rV) (adjP : shriekP ⊣ rP)
    (cO : rP ⋙ shriekP ⟶ rU ⋙ shriekU) (cE : rP ⋙ shriekP ⟶ rV ⋙ shriekV)
    (_hcO : cO ≫ adjU.counit = adjP.counit) (_hcE : cE ≫ adjV.counit = adjP.counit)
    (E F : DerivedCategory AX)
    (δ : E ⟶ (shriekP.mapDerivedCategory.obj (rP.mapDerivedCategory.obj E))⟦(1 : ℤ)⟧)
    (hT : Triangle.mk
        (biprod.lift
          ((Stacks.CategoryTheory.Functor.mapDerivedCategoryComp rP shriekP).inv.app E ≫
            (NatTrans.mapDerivedCategory cO).app E ≫
            (Stacks.CategoryTheory.Functor.mapDerivedCategoryComp rU shriekU).hom.app E)
          (-((Stacks.CategoryTheory.Functor.mapDerivedCategoryComp rP shriekP).inv.app E ≫
            (NatTrans.mapDerivedCategory cE).app E ≫
            (Stacks.CategoryTheory.Functor.mapDerivedCategoryComp rV shriekV).hom.app E)))
        (biprod.desc
          ((Stacks.CategoryTheory.Functor.mapDerivedCategoryComp rU shriekU).inv.app E ≫
            (NatTrans.mapDerivedCategory adjU.counit).app E ≫
            (Functor.mapDerivedCategoryIdIso _).hom.app E)
          ((Stacks.CategoryTheory.Functor.mapDerivedCategoryComp rV shriekV).inv.app E ≫
            (NatTrans.mapDerivedCategory adjV.counit).app E ≫
            (Functor.mapDerivedCategoryIdIso _).hom.app E)) δ ∈
      distTriang (DerivedCategory AX)) (n : ℤ) :
    Function.Exact
        (fun x : E ⟶ F⟦n⟧ =>
          (ShiftedHom.map x rU.mapDerivedCategory, ShiftedHom.map x rV.mapDerivedCategory))
        (fun w => Stacks.CategoryTheory.comparisonShiftedHomMap adjU adjP cO E F n w.1 -
          Stacks.CategoryTheory.comparisonShiftedHomMap adjV adjP cE E F n w.2) ∧
      Function.Exact
        (fun w : (rU.mapDerivedCategory.obj E ⟶ (rU.mapDerivedCategory.obj F)⟦n⟧) ×
            (rV.mapDerivedCategory.obj E ⟶ (rV.mapDerivedCategory.obj F)⟦n⟧) =>
          Stacks.CategoryTheory.comparisonShiftedHomMap adjU adjP cO E F n w.1 -
            Stacks.CategoryTheory.comparisonShiftedHomMap adjV adjP cE E F n w.2)
        (Stacks.CategoryTheory.mayerVietorisShiftedHomBoundary adjU adjV adjP cO cE E F δ n) ∧
      Function.Exact (Stacks.CategoryTheory.mayerVietorisShiftedHomBoundary adjU adjV adjP cO cE E F δ n)
        (fun x : E ⟶ F⟦n + 1⟧ =>
          (ShiftedHom.map x rU.mapDerivedCategory, ShiftedHom.map x rV.mapDerivedCategory)) := by
  let eUV (m : ℤ) := (AddEquiv.prodCongr
    ((Stacks.CategoryTheory.Adjunction.shiftedHomMapDerivedCategoryEquiv adjU (rU.mapDerivedCategory.obj E) F m))
    ((Stacks.CategoryTheory.Adjunction.shiftedHomMapDerivedCategoryEquiv adjV (rV.mapDerivedCategory.obj E) F m))).symm
  let eP := ((Stacks.CategoryTheory.Adjunction.shiftedHomMapDerivedCategoryEquiv adjP (rP.mapDerivedCategory.obj E) F n)).symm
  refine ⟨?_, ?_, ?_⟩
  · exact Stacks.CategoryTheory.exact_of_conj_addEquiv (AddEquiv.refl (E ⟶ F⟦n⟧)) (eUV n) eP
      (Stacks.CategoryTheory.Pretriangulated.exact_shiftedHomRestriction_shiftedHomDifference _ _ _ _ δ hT F n)
      (Stacks.CategoryTheory.shiftedHomRestriction_eq_restrictions adjU adjV E F n)
      (Stacks.CategoryTheory.shiftedHomDifference_eq_sub adjU adjV adjP cO cE E F n)
  · exact Stacks.CategoryTheory.exact_of_conj_addEquiv (eUV n) eP (AddEquiv.refl (E ⟶ F⟦n + 1⟧))
      (Stacks.CategoryTheory.Pretriangulated.exact_shiftedHomDifference_biprodTriangleShiftedHomδ _ _ _ _ δ hT F n (n + 1) rfl)
      (Stacks.CategoryTheory.shiftedHomDifference_eq_sub adjU adjV adjP cO cE E F n) (fun z => rfl)
  · exact Stacks.CategoryTheory.exact_of_conj_addEquiv eP (AddEquiv.refl (E ⟶ F⟦n + 1⟧)) (eUV (n + 1))
      (Stacks.CategoryTheory.Pretriangulated.exact_biprodTriangleShiftedHomδ_shiftedHomRestriction _ _ _ _ δ hT F n (n + 1) rfl)
      (fun z => rfl) (Stacks.CategoryTheory.shiftedHomRestriction_eq_restrictions adjU adjV E F (n + 1))

end Sequence

end CategoryTheory

namespace AlgebraicGeometry.Space

open CategoryTheory.Pretriangulated

universe u

attribute [local instance] HasDerivedCategory.standard Stacks.AlgebraicGeometry.Space.etaleModulePullback_additive
  Stacks.AlgebraicGeometry.Space.preservesFiniteLimits_etaleModulePullback Stacks.AlgebraicGeometry.Space.preservesFiniteColimits_etaleModulePullback

section Data

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {W : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} {V : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor W.obj} {fV : V ⟶ W.obj}
  (hsq : Stacks.AlgebraicGeometry.Space.IsElementaryDistinguishedSquare B S hS W.property Uo fV)
  [HasSheafify (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS W.obj W.property).J AddCommGrpCat.{u}]
  [(Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS W.obj W.property).J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {shriekU : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (Stacks.AlgebraicGeometry.Space.edsOpen B S hS hsq).obj (Stacks.AlgebraicGeometry.Space.edsOpen B S hS hsq).property ⥤
    Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS W.obj W.property}
  {shriekV : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (Stacks.AlgebraicGeometry.Space.edsEtale B S hS hsq).obj (Stacks.AlgebraicGeometry.Space.edsEtale B S hS hsq).property ⥤
    Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS W.obj W.property}
  {shriekP : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (Stacks.AlgebraicGeometry.Space.edsInter B S hS hsq).obj (Stacks.AlgebraicGeometry.Space.edsInter B S hS hsq).property ⥤
    Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS W.obj W.property}
  (adjU : shriekU ⊣ Stacks.AlgebraicGeometry.Space.etaleModulePullback.{u, u} B S hS (Stacks.AlgebraicGeometry.Space.edsOpenHom B S hS hsq)
    (Stacks.AlgebraicGeometry.Space.isEtale_edsOpenHom B S hS hsq))
  (adjV : shriekV ⊣ Stacks.AlgebraicGeometry.Space.etaleModulePullback.{u, u} B S hS (Stacks.AlgebraicGeometry.Space.edsEtaleHom B S hS hsq)
    (Stacks.AlgebraicGeometry.Space.isEtale_edsEtaleHom B S hS hsq))
  (adjP : shriekP ⊣ Stacks.AlgebraicGeometry.Space.etaleModulePullback.{u, u} B S hS (Stacks.AlgebraicGeometry.Space.edsInterHom B S hS hsq)
    (Stacks.AlgebraicGeometry.Space.isEtale_edsInterHom B S hS hsq))
  [shriekU.Additive] [PreservesFiniteLimits shriekU] [PreservesFiniteColimits shriekU]
  [shriekV.Additive] [PreservesFiniteLimits shriekV] [PreservesFiniteColimits shriekV]
  [shriekP.Additive] [PreservesFiniteLimits shriekP] [PreservesFiniteColimits shriekP]
include adjU adjV adjP in
/-- **The Mayer–Vietoris distinguished triangle of part (2) of Stacks 08GV, read at the
composites of the derived functors.**  Its first map is the pair of the derived forms of the two
comparisons of the square, and its second the sum of the two derived adjunction counits. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.exists_mem_distTriang_edsDerivedShriekMayerVietoris
    (E : DerivedCategory (Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS W.obj W.property)) :
    ∃ δ : E ⟶ (shriekP.mapDerivedCategory.obj
        ((Stacks.AlgebraicGeometry.Space.etaleModulePullback.{u, u} B S hS (Stacks.AlgebraicGeometry.Space.edsInterHom B S hS hsq)
          (Stacks.AlgebraicGeometry.Space.isEtale_edsInterHom B S hS hsq)).mapDerivedCategory.obj E))⟦(1 : ℤ)⟧,
      Triangle.mk
          (biprod.lift
            ((Stacks.CategoryTheory.Functor.mapDerivedCategoryComp (Stacks.AlgebraicGeometry.Space.etaleModulePullback.{u, u} B S hS
                  (Stacks.AlgebraicGeometry.Space.edsInterHom B S hS hsq) (Stacks.AlgebraicGeometry.Space.isEtale_edsInterHom B S hS hsq)) shriekP).inv.app E ≫
              (NatTrans.mapDerivedCategory
                (Stacks.AlgebraicGeometry.Space.edsShriekOpenComparison B S hS hsq adjU adjP)).app E ≫
              (Stacks.CategoryTheory.Functor.mapDerivedCategoryComp (Stacks.AlgebraicGeometry.Space.etaleModulePullback.{u, u} B S hS
                (Stacks.AlgebraicGeometry.Space.edsOpenHom B S hS hsq) (Stacks.AlgebraicGeometry.Space.isEtale_edsOpenHom B S hS hsq)) shriekU).hom.app E)
            (-((Stacks.CategoryTheory.Functor.mapDerivedCategoryComp (Stacks.AlgebraicGeometry.Space.etaleModulePullback.{u, u} B S hS
                  (Stacks.AlgebraicGeometry.Space.edsInterHom B S hS hsq) (Stacks.AlgebraicGeometry.Space.isEtale_edsInterHom B S hS hsq)) shriekP).inv.app E ≫
              (NatTrans.mapDerivedCategory
                (Stacks.AlgebraicGeometry.Space.edsShriekEtaleComparison B S hS hsq adjV adjP)).app E ≫
              (Stacks.CategoryTheory.Functor.mapDerivedCategoryComp (Stacks.AlgebraicGeometry.Space.etaleModulePullback.{u, u} B S hS
                (Stacks.AlgebraicGeometry.Space.edsEtaleHom B S hS hsq) (Stacks.AlgebraicGeometry.Space.isEtale_edsEtaleHom B S hS hsq)) shriekV).hom.app E)))
          (biprod.desc
            ((Stacks.CategoryTheory.Functor.mapDerivedCategoryComp (Stacks.AlgebraicGeometry.Space.etaleModulePullback.{u, u} B S hS
                  (Stacks.AlgebraicGeometry.Space.edsOpenHom B S hS hsq) (Stacks.AlgebraicGeometry.Space.isEtale_edsOpenHom B S hS hsq)) shriekU).inv.app E ≫
              (NatTrans.mapDerivedCategory adjU.counit).app E ≫
              (Functor.mapDerivedCategoryIdIso _).hom.app E)
            ((Stacks.CategoryTheory.Functor.mapDerivedCategoryComp (Stacks.AlgebraicGeometry.Space.etaleModulePullback.{u, u} B S hS
                  (Stacks.AlgebraicGeometry.Space.edsEtaleHom B S hS hsq) (Stacks.AlgebraicGeometry.Space.isEtale_edsEtaleHom B S hS hsq)) shriekV).inv.app E ≫
              (NatTrans.mapDerivedCategory adjV.counit).app E ≫
              (Functor.mapDerivedCategoryIdIso _).hom.app E)) δ ∈
        distTriang (DerivedCategory (Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS W.obj W.property)) := by
  obtain ⟨δ₀, hδ₀⟩ := Stacks.AlgebraicGeometry.Space.mem_distTriang_mayerVietoris B S hS hsq adjU adjV
    (Stacks.AlgebraicGeometry.Space.edsShriekOpenComparison B S hS hsq adjU adjP)
    (Stacks.AlgebraicGeometry.Space.edsShriekEtaleComparison B S hS hsq adjV adjP)
    (Stacks.AlgebraicGeometry.Space.zero_edsShriekMayerVietoris B S hS hsq adjU adjV adjP)
    (Stacks.AlgebraicGeometry.Space.shortExact_edsShriekMayerVietoris B S hS hsq adjU adjV adjP) E
  have hT := Stacks.CategoryTheory.mem_distTriang_biprod_of_iso
    ((Stacks.CategoryTheory.Functor.mapDerivedCategoryComp (Stacks.AlgebraicGeometry.Space.etaleModulePullback.{u, u} B S hS
      (Stacks.AlgebraicGeometry.Space.edsInterHom B S hS hsq) (Stacks.AlgebraicGeometry.Space.isEtale_edsInterHom B S hS hsq)) shriekP).app E)
    ((Stacks.CategoryTheory.Functor.mapDerivedCategoryComp (Stacks.AlgebraicGeometry.Space.etaleModulePullback.{u, u} B S hS
      (Stacks.AlgebraicGeometry.Space.edsOpenHom B S hS hsq) (Stacks.AlgebraicGeometry.Space.isEtale_edsOpenHom B S hS hsq)) shriekU).app E)
    ((Stacks.CategoryTheory.Functor.mapDerivedCategoryComp (Stacks.AlgebraicGeometry.Space.etaleModulePullback.{u, u} B S hS
      (Stacks.AlgebraicGeometry.Space.edsEtaleHom B S hS hsq) (Stacks.AlgebraicGeometry.Space.isEtale_edsEtaleHom B S hS hsq)) shriekV).app E)
    _ _ _ _ _ δ₀ hδ₀
  simp only [Iso.app_inv, Iso.app_hom, Preadditive.neg_comp, Preadditive.comp_neg] at hT
  exact ⟨_, hT⟩

end Data

section LowerShriek

attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify_addCommGrpCat
  Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective_addCommGrpCat

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {W : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} {V : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor W.obj} {fV : V ⟶ W.obj}
  (hsq : Stacks.AlgebraicGeometry.Space.IsElementaryDistinguishedSquare B S hS W.property Uo fV)
  (E F : DerivedCategory (Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS W.obj W.property))

/-- **Restriction to the intersection of an elementary distinguished square, out of its open
subspace, on shifted homomorphism groups.**  It is `CategoryTheory.comparisonShiftedHomMap` at
the comparison `AlgebraicGeometry.Space.edsShriekOpenComparison` attached to the factorization of
the morphism from the intersection through the open subspace, for the extension by zero
`AlgebraicGeometry.Space.etaleModuleLowerShriek`.  It carries the restriction to `U` of a
morphism of `D(𝒪_X)` to the restriction of that morphism to `P`, by
`AlgebraicGeometry.Space.edsDerivedHomRestrictionOpen_map`. -/
def _root_.Stacks.AlgebraicGeometry.Space.edsDerivedHomRestrictionOpen (n : ℤ) :
    ((Stacks.AlgebraicGeometry.Space.etaleModulePullback.{u, u} B S hS (Stacks.AlgebraicGeometry.Space.edsOpenHom B S hS hsq)
          (Stacks.AlgebraicGeometry.Space.isEtale_edsOpenHom B S hS hsq)).mapDerivedCategory.obj E ⟶
        ((Stacks.AlgebraicGeometry.Space.etaleModulePullback.{u, u} B S hS (Stacks.AlgebraicGeometry.Space.edsOpenHom B S hS hsq)
          (Stacks.AlgebraicGeometry.Space.isEtale_edsOpenHom B S hS hsq)).mapDerivedCategory.obj F)⟦n⟧) →+
      ((Stacks.AlgebraicGeometry.Space.etaleModulePullback.{u, u} B S hS (Stacks.AlgebraicGeometry.Space.edsInterHom B S hS hsq)
          (Stacks.AlgebraicGeometry.Space.isEtale_edsInterHom B S hS hsq)).mapDerivedCategory.obj E ⟶
        ((Stacks.AlgebraicGeometry.Space.etaleModulePullback.{u, u} B S hS (Stacks.AlgebraicGeometry.Space.edsInterHom B S hS hsq)
          (Stacks.AlgebraicGeometry.Space.isEtale_edsInterHom B S hS hsq)).mapDerivedCategory.obj F)⟦n⟧) :=
  Stacks.CategoryTheory.comparisonShiftedHomMap
    (Stacks.AlgebraicGeometry.Space.etaleModuleLowerShriekAdjunction B S hS (Stacks.AlgebraicGeometry.Space.edsOpenHom B S hS hsq)
      (Stacks.AlgebraicGeometry.Space.isEtale_edsOpenHom B S hS hsq))
    (Stacks.AlgebraicGeometry.Space.etaleModuleLowerShriekAdjunction B S hS (Stacks.AlgebraicGeometry.Space.edsInterHom B S hS hsq)
      (Stacks.AlgebraicGeometry.Space.isEtale_edsInterHom B S hS hsq))
    (Stacks.AlgebraicGeometry.Space.edsShriekOpenComparison B S hS hsq
      (Stacks.AlgebraicGeometry.Space.etaleModuleLowerShriekAdjunction B S hS (Stacks.AlgebraicGeometry.Space.edsOpenHom B S hS hsq)
        (Stacks.AlgebraicGeometry.Space.isEtale_edsOpenHom B S hS hsq))
      (Stacks.AlgebraicGeometry.Space.etaleModuleLowerShriekAdjunction B S hS (Stacks.AlgebraicGeometry.Space.edsInterHom B S hS hsq)
        (Stacks.AlgebraicGeometry.Space.isEtale_edsInterHom B S hS hsq))) E F n

/-- **Restriction to the intersection of an elementary distinguished square, out of its étale
algebraic space, on shifted homomorphism groups.**  It is
`CategoryTheory.comparisonShiftedHomMap` at the comparison
`AlgebraicGeometry.Space.edsShriekEtaleComparison` attached to the factorization of the morphism
from the intersection through the étale algebraic space.  It carries the restriction to `V` of a
morphism of `D(𝒪_X)` to the restriction of that morphism to `P`, by
`AlgebraicGeometry.Space.edsDerivedHomRestrictionEtale_map`. -/
def _root_.Stacks.AlgebraicGeometry.Space.edsDerivedHomRestrictionEtale (n : ℤ) :
    ((Stacks.AlgebraicGeometry.Space.etaleModulePullback.{u, u} B S hS (Stacks.AlgebraicGeometry.Space.edsEtaleHom B S hS hsq)
          (Stacks.AlgebraicGeometry.Space.isEtale_edsEtaleHom B S hS hsq)).mapDerivedCategory.obj E ⟶
        ((Stacks.AlgebraicGeometry.Space.etaleModulePullback.{u, u} B S hS (Stacks.AlgebraicGeometry.Space.edsEtaleHom B S hS hsq)
          (Stacks.AlgebraicGeometry.Space.isEtale_edsEtaleHom B S hS hsq)).mapDerivedCategory.obj F)⟦n⟧) →+
      ((Stacks.AlgebraicGeometry.Space.etaleModulePullback.{u, u} B S hS (Stacks.AlgebraicGeometry.Space.edsInterHom B S hS hsq)
          (Stacks.AlgebraicGeometry.Space.isEtale_edsInterHom B S hS hsq)).mapDerivedCategory.obj E ⟶
        ((Stacks.AlgebraicGeometry.Space.etaleModulePullback.{u, u} B S hS (Stacks.AlgebraicGeometry.Space.edsInterHom B S hS hsq)
          (Stacks.AlgebraicGeometry.Space.isEtale_edsInterHom B S hS hsq)).mapDerivedCategory.obj F)⟦n⟧) :=
  Stacks.CategoryTheory.comparisonShiftedHomMap
    (Stacks.AlgebraicGeometry.Space.etaleModuleLowerShriekAdjunction B S hS (Stacks.AlgebraicGeometry.Space.edsEtaleHom B S hS hsq)
      (Stacks.AlgebraicGeometry.Space.isEtale_edsEtaleHom B S hS hsq))
    (Stacks.AlgebraicGeometry.Space.etaleModuleLowerShriekAdjunction B S hS (Stacks.AlgebraicGeometry.Space.edsInterHom B S hS hsq)
      (Stacks.AlgebraicGeometry.Space.isEtale_edsInterHom B S hS hsq))
    (Stacks.AlgebraicGeometry.Space.edsShriekEtaleComparison B S hS hsq
      (Stacks.AlgebraicGeometry.Space.etaleModuleLowerShriekAdjunction B S hS (Stacks.AlgebraicGeometry.Space.edsEtaleHom B S hS hsq)
        (Stacks.AlgebraicGeometry.Space.isEtale_edsEtaleHom B S hS hsq))
      (Stacks.AlgebraicGeometry.Space.etaleModuleLowerShriekAdjunction B S hS (Stacks.AlgebraicGeometry.Space.edsInterHom B S hS hsq)
        (Stacks.AlgebraicGeometry.Space.isEtale_edsInterHom B S hS hsq))) E F n

/-- **The connecting homomorphism of the Mayer–Vietoris sequence of an elementary distinguished
square**, attached to a connecting morphism `δ` of the Mayer–Vietoris triangle of part (2) of
Stacks 08GV: composition with `δ`, read through the identification of Stacks 08FJ over the
intersection.  See `AlgebraicGeometry.Space.edsDerivedHomBoundary_apply`. -/
def _root_.Stacks.AlgebraicGeometry.Space.edsDerivedHomBoundary
    (δ : E ⟶ ((Stacks.AlgebraicGeometry.Space.etaleModuleLowerShriek B S hS (Stacks.AlgebraicGeometry.Space.edsInterHom B S hS hsq)
        (Stacks.AlgebraicGeometry.Space.isEtale_edsInterHom B S hS hsq)).mapDerivedCategory.obj
        ((Stacks.AlgebraicGeometry.Space.etaleModulePullback.{u, u} B S hS (Stacks.AlgebraicGeometry.Space.edsInterHom B S hS hsq)
          (Stacks.AlgebraicGeometry.Space.isEtale_edsInterHom B S hS hsq)).mapDerivedCategory.obj E))⟦(1 : ℤ)⟧) (n : ℤ) :
    ((Stacks.AlgebraicGeometry.Space.etaleModulePullback.{u, u} B S hS (Stacks.AlgebraicGeometry.Space.edsInterHom B S hS hsq)
          (Stacks.AlgebraicGeometry.Space.isEtale_edsInterHom B S hS hsq)).mapDerivedCategory.obj E ⟶
        ((Stacks.AlgebraicGeometry.Space.etaleModulePullback.{u, u} B S hS (Stacks.AlgebraicGeometry.Space.edsInterHom B S hS hsq)
          (Stacks.AlgebraicGeometry.Space.isEtale_edsInterHom B S hS hsq)).mapDerivedCategory.obj F)⟦n⟧) →+
      (E ⟶ F⟦n + 1⟧) :=
  Stacks.CategoryTheory.mayerVietorisShiftedHomBoundary
    (Stacks.AlgebraicGeometry.Space.etaleModuleLowerShriekAdjunction B S hS (Stacks.AlgebraicGeometry.Space.edsOpenHom B S hS hsq)
      (Stacks.AlgebraicGeometry.Space.isEtale_edsOpenHom B S hS hsq))
    (Stacks.AlgebraicGeometry.Space.etaleModuleLowerShriekAdjunction B S hS (Stacks.AlgebraicGeometry.Space.edsEtaleHom B S hS hsq)
      (Stacks.AlgebraicGeometry.Space.isEtale_edsEtaleHom B S hS hsq))
    (Stacks.AlgebraicGeometry.Space.etaleModuleLowerShriekAdjunction B S hS (Stacks.AlgebraicGeometry.Space.edsInterHom B S hS hsq)
      (Stacks.AlgebraicGeometry.Space.isEtale_edsInterHom B S hS hsq))
    (Stacks.AlgebraicGeometry.Space.edsShriekOpenComparison B S hS hsq
      (Stacks.AlgebraicGeometry.Space.etaleModuleLowerShriekAdjunction B S hS (Stacks.AlgebraicGeometry.Space.edsOpenHom B S hS hsq)
        (Stacks.AlgebraicGeometry.Space.isEtale_edsOpenHom B S hS hsq))
      (Stacks.AlgebraicGeometry.Space.etaleModuleLowerShriekAdjunction B S hS (Stacks.AlgebraicGeometry.Space.edsInterHom B S hS hsq)
        (Stacks.AlgebraicGeometry.Space.isEtale_edsInterHom B S hS hsq)))
    (Stacks.AlgebraicGeometry.Space.edsShriekEtaleComparison B S hS hsq
      (Stacks.AlgebraicGeometry.Space.etaleModuleLowerShriekAdjunction B S hS (Stacks.AlgebraicGeometry.Space.edsEtaleHom B S hS hsq)
        (Stacks.AlgebraicGeometry.Space.isEtale_edsEtaleHom B S hS hsq))
      (Stacks.AlgebraicGeometry.Space.etaleModuleLowerShriekAdjunction B S hS (Stacks.AlgebraicGeometry.Space.edsInterHom B S hS hsq)
        (Stacks.AlgebraicGeometry.Space.isEtale_edsInterHom B S hS hsq))) E F δ n

/-- **The map out of the open subspace is restriction to the intersection**: it carries the
restriction to `U` of a morphism of `D(𝒪_X)` to the restriction of that morphism to `P`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.edsDerivedHomRestrictionOpen_map (n : ℤ) (x : E ⟶ F⟦n⟧) :
    Stacks.AlgebraicGeometry.Space.edsDerivedHomRestrictionOpen B S hS hsq E F n
        (ShiftedHom.map x (Stacks.AlgebraicGeometry.Space.etaleModulePullback.{u, u} B S hS (Stacks.AlgebraicGeometry.Space.edsOpenHom B S hS hsq)
          (Stacks.AlgebraicGeometry.Space.isEtale_edsOpenHom B S hS hsq)).mapDerivedCategory) =
      ShiftedHom.map x (Stacks.AlgebraicGeometry.Space.etaleModulePullback.{u, u} B S hS (Stacks.AlgebraicGeometry.Space.edsInterHom B S hS hsq)
        (Stacks.AlgebraicGeometry.Space.isEtale_edsInterHom B S hS hsq)).mapDerivedCategory :=
  Stacks.CategoryTheory.comparisonShiftedHomMap_map _ _ _
    (Stacks.AlgebraicGeometry.Space.edsShriekOpenComparison_comp_counit B S hS hsq
      (Stacks.AlgebraicGeometry.Space.etaleModuleLowerShriekAdjunction B S hS (Stacks.AlgebraicGeometry.Space.edsOpenHom B S hS hsq)
        (Stacks.AlgebraicGeometry.Space.isEtale_edsOpenHom B S hS hsq))
      (Stacks.AlgebraicGeometry.Space.etaleModuleLowerShriekAdjunction B S hS (Stacks.AlgebraicGeometry.Space.edsInterHom B S hS hsq)
        (Stacks.AlgebraicGeometry.Space.isEtale_edsInterHom B S hS hsq))) E F n x

/-- **The map out of the étale algebraic space is restriction to the intersection**: it carries
the restriction to `V` of a morphism of `D(𝒪_X)` to the restriction of that morphism to `P`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.edsDerivedHomRestrictionEtale_map (n : ℤ) (x : E ⟶ F⟦n⟧) :
    Stacks.AlgebraicGeometry.Space.edsDerivedHomRestrictionEtale B S hS hsq E F n
        (ShiftedHom.map x (Stacks.AlgebraicGeometry.Space.etaleModulePullback.{u, u} B S hS (Stacks.AlgebraicGeometry.Space.edsEtaleHom B S hS hsq)
          (Stacks.AlgebraicGeometry.Space.isEtale_edsEtaleHom B S hS hsq)).mapDerivedCategory) =
      ShiftedHom.map x (Stacks.AlgebraicGeometry.Space.etaleModulePullback.{u, u} B S hS (Stacks.AlgebraicGeometry.Space.edsInterHom B S hS hsq)
        (Stacks.AlgebraicGeometry.Space.isEtale_edsInterHom B S hS hsq)).mapDerivedCategory :=
  Stacks.CategoryTheory.comparisonShiftedHomMap_map _ _ _
    (Stacks.AlgebraicGeometry.Space.edsShriekEtaleComparison_comp_counit B S hS hsq
      (Stacks.AlgebraicGeometry.Space.etaleModuleLowerShriekAdjunction B S hS (Stacks.AlgebraicGeometry.Space.edsEtaleHom B S hS hsq)
        (Stacks.AlgebraicGeometry.Space.isEtale_edsEtaleHom B S hS hsq))
      (Stacks.AlgebraicGeometry.Space.etaleModuleLowerShriekAdjunction B S hS (Stacks.AlgebraicGeometry.Space.edsInterHom B S hS hsq)
        (Stacks.AlgebraicGeometry.Space.isEtale_edsInterHom B S hS hsq))) E F n x

/-- **The connecting homomorphism is composition with `δ`.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.edsDerivedHomBoundary_apply
    (δ : E ⟶ ((Stacks.AlgebraicGeometry.Space.etaleModuleLowerShriek B S hS (Stacks.AlgebraicGeometry.Space.edsInterHom B S hS hsq)
        (Stacks.AlgebraicGeometry.Space.isEtale_edsInterHom B S hS hsq)).mapDerivedCategory.obj
        ((Stacks.AlgebraicGeometry.Space.etaleModulePullback.{u, u} B S hS (Stacks.AlgebraicGeometry.Space.edsInterHom B S hS hsq)
          (Stacks.AlgebraicGeometry.Space.isEtale_edsInterHom B S hS hsq)).mapDerivedCategory.obj E))⟦(1 : ℤ)⟧) (n : ℤ)
    (z : (Stacks.AlgebraicGeometry.Space.etaleModulePullback.{u, u} B S hS (Stacks.AlgebraicGeometry.Space.edsInterHom B S hS hsq)
        (Stacks.AlgebraicGeometry.Space.isEtale_edsInterHom B S hS hsq)).mapDerivedCategory.obj E ⟶
      ((Stacks.AlgebraicGeometry.Space.etaleModulePullback.{u, u} B S hS (Stacks.AlgebraicGeometry.Space.edsInterHom B S hS hsq)
        (Stacks.AlgebraicGeometry.Space.isEtale_edsInterHom B S hS hsq)).mapDerivedCategory.obj F)⟦n⟧) :
    Stacks.AlgebraicGeometry.Space.edsDerivedHomBoundary B S hS hsq E F δ n z =
      δ ≫ (((Stacks.CategoryTheory.Adjunction.shiftedHomMapDerivedCategoryEquiv (Stacks.AlgebraicGeometry.Space.etaleModuleLowerShriekAdjunction B S hS (Stacks.AlgebraicGeometry.Space.edsInterHom B S hS hsq)
              (Stacks.AlgebraicGeometry.Space.isEtale_edsInterHom B S hS hsq))
            ((Stacks.AlgebraicGeometry.Space.etaleModulePullback.{u, u} B S hS (Stacks.AlgebraicGeometry.Space.edsInterHom B S hS hsq)
              (Stacks.AlgebraicGeometry.Space.isEtale_edsInterHom B S hS hsq)).mapDerivedCategory.obj E) F n)).symm
          z)⟦(1 : ℤ)⟧' ≫
        (shiftFunctorAdd' (DerivedCategory (Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS W.obj W.property))
          n 1 (n + 1) rfl).inv.app F :=
  Stacks.CategoryTheory.mayerVietorisShiftedHomBoundary_apply _ _ _ _ _ E F δ n z

end LowerShriek

end AlgebraicGeometry.Space

end
