module

public import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.QuotientStackOfGroupoidPointEval
public import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.QuotientStackArrowSections

/-!
# The comparison through the source on the module attached to `(𝒢, α)`

Let `ℱ` be the quasi-coherent module on `[U/R]` built from a quasi-coherent module `(𝒢, α)` on a
groupoid `(U, R, s, t, c)` in algebraic spaces, and let `ψ : 𝒢 ≅ x^*ℱ|_{U_étale}` be the
isomorphism of step E4 of the proof of Stacks 06WT. Over an affine étale chart `V` of `R`, the
composite of `s^*ψ` with the comparison map `c_s` of the triangle through the source
(Stacks 076R), read in `ℱ(x(s ∘ v)) = Γ(V, (s ∘ v)^*𝒢)`, is the chart section along the point
`v` of `V`. This is the source half of the compatibility of `ψ` with the transitions.

## Main results

* `AlgebraicGeometry.Stack.pointEval_sourceComparison`: the identity above, for affine `V`
  carrying an affine chart diagram over `s`.

## References

* [Stacks Project, Tag 06WT](https://stacks.math.columbia.edu/tag/06WT)
* [Stacks Project, Tag 076R](https://stacks.math.columbia.edu/tag/076R)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe u

/-- Two additive maps out of a module which is the image of a base change, semilinear in the
same way, agree as soon as they agree on the images of `1 ⊗ m`. -/
theorem Stacks.eq_of_baseChange_surjective {R A M P Q : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [AddCommGroup M] [Module R M] [AddCommGroup P] [Module A P] [AddCommGroup Q]
    (BC : TensorProduct R A M →ₗ[A] P) (hBC : Function.Surjective BC) (L L' : P →+ Q)
    (act : A → Q → Q) (hL : ∀ a p, L (a • p) = act a (L p)) (hL' : ∀ a p, L' (a • p) = act a (L' p))
    (h : ∀ m, L (BC ((1 : A) ⊗ₜ[R] m)) = L' (BC ((1 : A) ⊗ₜ[R] m))) (p : P) : L p = L' p := by
  obtain ⟨t, rfl⟩ := hBC p
  induction t using TensorProduct.inductionOn with
  | tmul a m =>
    have e : a ⊗ₜ[R] m = a • ((1 : A) ⊗ₜ[R] m) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [e, map_smul, hL, hL', h]
  | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]

namespace AlgebraicGeometry.Stack

attribute [local instance] Stacks.AlgebraicGeometry.FibredSite.objModule

variable {C : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
  {B : Stacks.AlgebraicGeometry.AlgebraicSpaces C S hS} (G : Stacks.AlgebraicGeometry.GroupoidInAlgebraicSpaces C S hS B)
  (M : Stacks.AlgebraicGeometry.Space.QuasicoherentModule C S hS G)

/-- The affine point `(V, s ∘ v)` of `[U/_pR]` given by an affine étale chart `V` of `R`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Stack.affineArrowChartPoint (V : Stacks.AlgebraicGeometry.Space.SmallEtale C S hS G.arrows.obj)
    (hV : IsAffine ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver C S hS G.arrows.obj ⋙
      Stacks.AlgebraicGeometry.BigFppfOver.toScheme C S hS).obj V)) :
    Stacks.AlgebraicGeometry.Stack.AffineCategory C S hS (Stacks.CategoryTheory.presheafOfGroupoids
      (Stacks.AlgebraicGeometry.Stack.evaluationGroupoidFunctor G.toGroupoidInFunctors)).p :=
  ⟨Stacks.AlgebraicGeometry.Stack.arrowChartPoint G V, hV⟩

/-- **The source comparison on chart sections**: over a square `d'` of affine charts over `s`, the
section `c_s(s^*ψ(s^*x))` read in `Γ(V, (s ∘ v)^*𝒢)` is the chart section along `v` of `s^*x`. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.pointEval_sourceComparison_chartSection (V : Stacks.AlgebraicGeometry.Space.SmallEtale C S hS G.arrows.obj)
    (hV : IsAffine ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver C S hS G.arrows.obj ⋙
      Stacks.AlgebraicGeometry.BigFppfOver.toScheme C S hS).obj V)) (A : Stacks.AlgebraicGeometry.Space.AffineEtale C S hS G.objects.obj)
    (g : (Stacks.AlgebraicGeometry.Space.SmallEtale.toOver C S hS G.arrows.obj).obj V ⟶
      (Stacks.AlgebraicGeometry.Space.SmallEtale.toOver C S hS G.objects.obj).obj A.obj)
    (hg : V.obj.hom ≫ G.source.hom = yoneda.map g ≫
        A.obj.obj.hom) (x : M.F.obj.val.obj (op A.obj)) :
    Stacks.AlgebraicGeometry.Stack.pointEval G M (Stacks.AlgebraicGeometry.Stack.affineArrowChartPoint G V hV)
        ((Stacks.AlgebraicGeometry.Stack.quotientStackSourceComparison G (Stacks.AlgebraicGeometry.Stack.quotientStackModuleOfGroupoid G M)).val.app (op V)
          (Stacks.AlgebraicGeometry.Space.modulePullbackChartSection C S hS G.source _ ⟨V, A.obj, g, hg⟩
            ((Stacks.AlgebraicGeometry.Stack.quotientStackModuleOfGroupoidHom G M).val.app (op A.obj) x))) =
      Stacks.AlgebraicGeometry.Stack.arrowChartRestrict G M V
        (Stacks.AlgebraicGeometry.Space.modulePullbackChartSection C S hS G.source M.F.obj ⟨V, A.obj, g, hg⟩ x) := by
  have hc : (Stacks.AlgebraicGeometry.Stack.quotientStackSourceComparison G (Stacks.AlgebraicGeometry.Stack.quotientStackModuleOfGroupoid G M)).val.app (op V)
      (Stacks.AlgebraicGeometry.Space.modulePullbackChartSection C S hS G.source _ ⟨V, A.obj, g, hg⟩
        ((Stacks.AlgebraicGeometry.Stack.quotientStackModuleOfGroupoidHom G M).val.app (op A.obj) x)) =
      (Stacks.AlgebraicGeometry.Stack.quotientStackModuleOfGroupoid G M).val.map (Stacks.AlgebraicGeometry.Space.comparisonMorphism C S hS
        (Stacks.AlgebraicGeometry.Stack.fibredCategory C S hS G.arrows.obj).val.p (Stacks.AlgebraicGeometry.Stack.fibredCategory C S hS G.objects.obj).val.p
        (Stacks.StacksRepresentableCFG.EquivalenceOver.refl _)
        (Stacks.StacksRepresentableCFG.EquivalenceOver.refl _)
        (Stacks.AlgebraicGeometry.Stack.quotientStackSourceLeg G) (Stacks.AlgebraicGeometry.Stack.quotientStackSourceLeg G ⋙ Stacks.AlgebraicGeometry.Stack.quotientStackProj G)
        (Stacks.AlgebraicGeometry.Stack.quotientStackProj G) (Iso.refl _) G.source (Stacks.AlgebraicGeometry.Stack.quotientStackSourceChartIso G)
        ⟨V, A.obj, g, hg⟩).op ((Stacks.AlgebraicGeometry.Stack.quotientStackModuleOfGroupoidHom G M).val.app (op A.obj) x) :=
    Stacks.AlgebraicGeometry.Space.comparisonAlgebraicSpacesModules_chartSection (d := ⟨V, A.obj, g, hg⟩)
      (s := (Stacks.AlgebraicGeometry.Stack.quotientStackModuleOfGroupoidHom G M).val.app (op A.obj) x) ..
  rw [Stacks.AlgebraicGeometry.Stack.quotientStackSource_comparisonMorphism] at hc
  have h1 := Stacks.AlgebraicGeometry.Stack.pointEval_map_quotientStackModuleOfGroupoidHom G M (Stacks.AlgebraicGeometry.Stack.affineArrowChartPoint G V hV) A
    (Stacks.AlgebraicGeometry.Stack.chartDiagramPoint G G.source.hom V A.obj g hg) x
  have hk0 : yoneda.map g ≫ A.obj.obj.hom = yonedaEquiv.symm (Stacks.AlgebraicGeometry.Stack.arrowChartPoint G V).fiber :=
    hg.symm.trans (congrArg (fun f => f.hom) (Stacks.AlgebraicGeometry.Stack.chartArrowMap_source G V))
  have hk : ∀ f, f = g → yoneda.map f ≫ A.obj.obj.hom =
      yonedaEquiv.symm (Stacks.AlgebraicGeometry.Stack.arrowChartPoint G V).fiber := by
    rintro f rfl
    exact hk0
  have hk' := hk ((Stacks.AlgebraicGeometry.Stack.chartDiagramPoint G G.source.hom V A.obj g hg).base ≫ 𝟙 _) (Category.comp_id g)
  have hk'' := hk (𝟙 _ ≫ g) (Category.id_comp g)
  have h2 := Stacks.AlgebraicGeometry.Stack.pointSectionRestrict_pointChartSection G M
    (Stacks.AlgebraicGeometry.Stack.chartDiagramPoint G G.source.hom V A.obj g hg)
    (Stacks.AlgebraicGeometry.Stack.pointwiseArrow_chartDiagramPoint G G.source.hom V A.obj g hg) A.obj (𝟙 _)
    (Stacks.AlgebraicGeometry.Stack.chartPoint_comm G A.obj) hk' x
  have h3 := Stacks.AlgebraicGeometry.Stack.chartRestrict_compIso_transport (Stacks.AlgebraicGeometry.Stack.chartArrowMap G V) G.source (Stacks.AlgebraicGeometry.Stack.chartArrowMap_source G V)
    M.F.obj (Stacks.AlgebraicGeometry.Space.selfChart C S hS _) V A.obj (𝟙 _) g (Stacks.AlgebraicGeometry.Stack.chartArrowMap_comm G V) hg
    (Stacks.AlgebraicGeometry.Stack.pointChartDiagram G (Stacks.AlgebraicGeometry.Stack.arrowChartPoint G V) A.obj _ hk'').comm x _ rfl
  refine (congrArg (Stacks.AlgebraicGeometry.Stack.pointEval G M (Stacks.AlgebraicGeometry.Stack.affineArrowChartPoint G V hV)) hc).trans ?_
  refine h1.trans (h2.trans ?_)
  refine Eq.trans ?_ h3.symm
  exact Stacks.AlgebraicGeometry.Space.modulePullbackChartSection_congr C S hS (Stacks.AlgebraicGeometry.Stack.pointMap G (Stacks.AlgebraicGeometry.Stack.arrowChartPoint G V)) M.F.obj
    (U := Stacks.AlgebraicGeometry.Space.selfChart C S hS _) (V := A.obj)
    (g₁ := (Stacks.AlgebraicGeometry.Stack.chartDiagramPoint G G.source.hom V A.obj g hg).base ≫ 𝟙 _) (g₂ := 𝟙 _ ≫ g)
    (Stacks.AlgebraicGeometry.Stack.pointChartDiagram G (Stacks.AlgebraicGeometry.Stack.arrowChartPoint G V) A.obj _ hk').comm
    (Stacks.AlgebraicGeometry.Stack.pointChartDiagram G (Stacks.AlgebraicGeometry.Stack.arrowChartPoint G V) A.obj _ hk'').comm
    ((Category.comp_id g).trans (Category.id_comp g).symm) x

/-- A function on a chart `V` of `R`, read on the identity chart of `V`. -/
def _root_.Stacks.AlgebraicGeometry.Stack.arrowSelfScalar (V : Stacks.AlgebraicGeometry.Space.SmallEtale C S hS G.arrows.obj)
    (r : Stacks.AlgebraicGeometry.Space.chartRing C S hS G.arrows.obj G.arrows.property V) :
    Stacks.AlgebraicGeometry.Space.chartRing C S hS (Stacks.AlgebraicGeometry.Space.yonedaSpace C S hS (Stacks.AlgebraicGeometry.Stack.arrowChartPoint G V).base).obj
      (Stacks.AlgebraicGeometry.Space.yonedaSpace C S hS (Stacks.AlgebraicGeometry.Stack.arrowChartPoint G V).base).property
      (Stacks.AlgebraicGeometry.Space.selfChart C S hS (Stacks.AlgebraicGeometry.Stack.arrowChartPoint G V).base) := r

/-- A function on an affine chart `V` of `R`, read on the affine point `(V, s ∘ v)`. -/
def _root_.Stacks.AlgebraicGeometry.Stack.affineArrowScalar (V : Stacks.AlgebraicGeometry.Space.SmallEtale C S hS G.arrows.obj)
    (hV : IsAffine ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver C S hS G.arrows.obj ⋙
      Stacks.AlgebraicGeometry.BigFppfOver.toScheme C S hS).obj V))
    (r : Stacks.AlgebraicGeometry.Space.chartRing C S hS G.arrows.obj G.arrows.property V) :
    (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Stack.AffineCategory.siteKindRingedSite C S hS
      (Stacks.CategoryTheory.presheafOfGroupoids (Stacks.AlgebraicGeometry.Stack.evaluationGroupoidFunctor G.toGroupoidInFunctors)).p
      (Stacks.CategoryTheory.isFiberedInGroupoids_presheafOfGroupoids _) .fppf).chaotic.O).obj.obj
        (op (Stacks.AlgebraicGeometry.Stack.affineArrowChartPoint G V hV)) := r

/-- A function on a chart `V` of `R`, read on the point `(V, s ∘ v)` of `[U/_pR]`. -/
def _root_.Stacks.AlgebraicGeometry.Stack.pointArrowScalar (V : Stacks.AlgebraicGeometry.Space.SmallEtale C S hS G.arrows.obj)
    (r : Stacks.AlgebraicGeometry.Space.chartRing C S hS G.arrows.obj G.arrows.property V) :
    (Stacks.AlgebraicGeometry.FibredSite.ringStructureSheafCore C S hS (Stacks.CategoryTheory.presheafOfGroupoids
      (Stacks.AlgebraicGeometry.Stack.evaluationGroupoidFunctor G.toGroupoidInFunctors)).p
      (Stacks.CategoryTheory.isFiberedInGroupoids_presheafOfGroupoids _) .fppf).obj.obj (op (Stacks.AlgebraicGeometry.Stack.arrowChartPoint G V)) := r

/-- A section of `(x ∘ s)^*ℱ|_{R_étale}` over a chart `V` of `R`, read as a section of `ℱ`. -/
def _root_.Stacks.AlgebraicGeometry.Stack.arrowPointSection (V : Stacks.AlgebraicGeometry.Space.SmallEtale C S hS G.arrows.obj)
    (p : (Stacks.AlgebraicGeometry.Stack.quotientStackArrowRestriction G (Stacks.AlgebraicGeometry.Stack.quotientStackModuleOfGroupoid G M)).val.obj (op V)) :
    (Stacks.AlgebraicGeometry.Stack.quotientStackModuleOfGroupoid G M).val.obj
      (op ((Stacks.AlgebraicGeometry.Stack.pointwiseToQuotientStack G).obj (Stacks.AlgebraicGeometry.Stack.arrowChartPoint G V))) := p

/-- Evaluation at the affine point `(V, s ∘ v)` is linear over the functions on the chart `V` of
`R`. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.pointEval_arrow_smul (V : Stacks.AlgebraicGeometry.Space.SmallEtale C S hS G.arrows.obj)
    (hV : IsAffine ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver C S hS G.arrows.obj ⋙
      Stacks.AlgebraicGeometry.BigFppfOver.toScheme C S hS).obj V))
    (r : Stacks.AlgebraicGeometry.Space.chartRing C S hS G.arrows.obj G.arrows.property V)
    (p : (Stacks.AlgebraicGeometry.Stack.quotientStackArrowRestriction G (Stacks.AlgebraicGeometry.Stack.quotientStackModuleOfGroupoid G M)).val.obj (op V)) :
    Stacks.AlgebraicGeometry.Stack.pointEval G M (Stacks.AlgebraicGeometry.Stack.affineArrowChartPoint G V hV) (r • p) =
      Stacks.AlgebraicGeometry.Stack.arrowSelfScalar G V r • Stacks.AlgebraicGeometry.Stack.pointEval G M (Stacks.AlgebraicGeometry.Stack.affineArrowChartPoint G V hV) p := by
  have h3 := (((Stacks.AlgebraicGeometry.Stack.pointwiseRestriction G).objObjPreimageIso (Stacks.AlgebraicGeometry.Stack.pointwiseModule G M)).hom.val.app
    (op (Stacks.AlgebraicGeometry.Stack.arrowChartPoint G V))).hom.map_smul (Stacks.AlgebraicGeometry.Stack.pointArrowScalar G V r) p
  have h2 := ((Stacks.AlgebraicGeometry.Stack.pointwiseModuleAffineIso G M).hom.val.app
    (op (Stacks.AlgebraicGeometry.Stack.affineArrowChartPoint G V hV))).hom.map_smul (Stacks.AlgebraicGeometry.Stack.affineArrowScalar G V hV r)
    (((Stacks.AlgebraicGeometry.Stack.pointwiseRestriction G).objObjPreimageIso (Stacks.AlgebraicGeometry.Stack.pointwiseModule G M)).hom.val.app
      (op (Stacks.AlgebraicGeometry.Stack.arrowChartPoint G V)) p)
  have h4 := Stacks.AlgebraicGeometry.Stack.quotientStackSourceProj_chartStructureHom_apply G V r
  unfold Stacks.AlgebraicGeometry.Stack.pointEval
  refine (congrArg (fun c : Stacks.AlgebraicGeometry.FibredSite.objRing C S hS (Stacks.AlgebraicGeometry.Stack.quotientStack G).p
      ((Stacks.AlgebraicGeometry.Stack.pointwiseToQuotientStack G).obj (Stacks.AlgebraicGeometry.Stack.arrowChartPoint G V)) =>
    (Stacks.AlgebraicGeometry.Stack.pointwiseModuleAffineIso G M).hom.val.app
    (op (Stacks.AlgebraicGeometry.Stack.affineArrowChartPoint G V hV)) (((Stacks.AlgebraicGeometry.Stack.pointwiseRestriction G).objObjPreimageIso
      (Stacks.AlgebraicGeometry.Stack.pointwiseModule G M)).hom.val.app (op (Stacks.AlgebraicGeometry.Stack.arrowChartPoint G V))
        (c • Stacks.AlgebraicGeometry.Stack.arrowPointSection G M V p))) h4).trans ?_
  exact (congrArg _ h3).trans h2

/-- `arrowChartRestrict` is linear over the functions on the chart `V` of `R`. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.arrowChartRestrict_smul (V : Stacks.AlgebraicGeometry.Space.SmallEtale C S hS G.arrows.obj)
    (r : Stacks.AlgebraicGeometry.Space.chartRing C S hS G.arrows.obj G.arrows.property V)
    (z : ((Stacks.AlgebraicGeometry.Space.modulePullback C S hS G.source).obj M.F.obj).val.obj (op V)) :
    Stacks.AlgebraicGeometry.Stack.arrowChartRestrict G M V (r • z) = Stacks.AlgebraicGeometry.Stack.arrowSelfScalar G V r • Stacks.AlgebraicGeometry.Stack.arrowChartRestrict G M V z := by
  unfold Stacks.AlgebraicGeometry.Stack.arrowChartRestrict Stacks.AlgebraicGeometry.Stack.arrowRestrict
  refine (Stacks.AlgebraicGeometry.Stack.chartRestrict_smul (Stacks.AlgebraicGeometry.Stack.chartArrowMap G V)
    ((Stacks.AlgebraicGeometry.Space.modulePullback C S hS G.source).obj M.F.obj)
    ((Stacks.AlgebraicGeometry.Space.modulePullback C S hS (Stacks.AlgebraicGeometry.Stack.pointMap G (Stacks.AlgebraicGeometry.Stack.arrowChartPoint G V))).obj M.F.obj)
    (Stacks.CategoryTheory.comp₃ ((Stacks.AlgebraicGeometry.Space.modulePullbackCompIso C S hS (Stacks.AlgebraicGeometry.Stack.chartArrowMap G V) G.source).app M.F.obj).hom
      (Stacks.AlgebraicGeometry.Space.pullbackTransport M.F.obj (Stacks.AlgebraicGeometry.Stack.chartArrowMap_source G V)) (𝟙 _))
    ⟨Stacks.AlgebraicGeometry.Space.selfChart C S hS _, V, 𝟙 _, Stacks.AlgebraicGeometry.Stack.chartArrowMap_comm G V⟩ r z).trans ?_
  congr 1

/-- `arrowChartRestrict` is additive. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.arrowChartRestrict_add (V : Stacks.AlgebraicGeometry.Space.SmallEtale C S hS G.arrows.obj)
    (z z' : ((Stacks.AlgebraicGeometry.Space.modulePullback C S hS G.source).obj M.F.obj).val.obj (op V)) :
    Stacks.AlgebraicGeometry.Stack.arrowChartRestrict G M V (z + z') = Stacks.AlgebraicGeometry.Stack.arrowChartRestrict G M V z + Stacks.AlgebraicGeometry.Stack.arrowChartRestrict G M V z' :=
  Stacks.AlgebraicGeometry.Stack.chartRestrict_add (Stacks.AlgebraicGeometry.Stack.chartArrowMap G V) ((Stacks.AlgebraicGeometry.Space.modulePullback C S hS G.source).obj M.F.obj)
    ((Stacks.AlgebraicGeometry.Space.modulePullback C S hS (Stacks.AlgebraicGeometry.Stack.pointMap G (Stacks.AlgebraicGeometry.Stack.arrowChartPoint G V))).obj M.F.obj)
    (Stacks.CategoryTheory.comp₃ ((Stacks.AlgebraicGeometry.Space.modulePullbackCompIso C S hS (Stacks.AlgebraicGeometry.Stack.chartArrowMap G V) G.source).app M.F.obj).hom
      (Stacks.AlgebraicGeometry.Space.pullbackTransport M.F.obj (Stacks.AlgebraicGeometry.Stack.chartArrowMap_source G V)) (𝟙 _))
    ⟨Stacks.AlgebraicGeometry.Space.selfChart C S hS _, V, 𝟙 _, Stacks.AlgebraicGeometry.Stack.chartArrowMap_comm G V⟩ z z'

/-- Evaluation of sections of `ℱ` at an affine point is additive. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.pointEval_add (X : Stacks.AlgebraicGeometry.Stack.AffineCategory C S hS (Stacks.CategoryTheory.presheafOfGroupoids
      (Stacks.AlgebraicGeometry.Stack.evaluationGroupoidFunctor G.toGroupoidInFunctors)).p)
    (z z' : (Stacks.AlgebraicGeometry.Stack.quotientStackModuleOfGroupoid G M).val.obj
      (op ((Stacks.AlgebraicGeometry.Stack.pointwiseToQuotientStack G).obj X.obj))) :
    Stacks.AlgebraicGeometry.Stack.pointEval G M X (z + z') = Stacks.AlgebraicGeometry.Stack.pointEval G M X z + Stacks.AlgebraicGeometry.Stack.pointEval G M X z' := by
  have a1 := (((Stacks.AlgebraicGeometry.Stack.pointwiseRestriction G).objObjPreimageIso (Stacks.AlgebraicGeometry.Stack.pointwiseModule G M)).hom.val.app
    (op X.obj)).hom.map_add z z'
  have a2 := ((Stacks.AlgebraicGeometry.Stack.pointwiseModuleAffineIso G M).hom.val.app (op X)).hom.map_add
    (((Stacks.AlgebraicGeometry.Stack.pointwiseRestriction G).objObjPreimageIso (Stacks.AlgebraicGeometry.Stack.pointwiseModule G M)).hom.val.app (op X.obj) z)
    (((Stacks.AlgebraicGeometry.Stack.pointwiseRestriction G).objObjPreimageIso (Stacks.AlgebraicGeometry.Stack.pointwiseModule G M)).hom.val.app (op X.obj) z')
  unfold Stacks.AlgebraicGeometry.Stack.pointEval
  exact (congrArg _ a1).trans a2

/-- `z ↦ c_s(s^*ψ(z))` read in `Γ(V, (s ∘ v)^*𝒢)`, as an additive map. -/
def _root_.Stacks.AlgebraicGeometry.Stack.sourceComparisonEval (V : Stacks.AlgebraicGeometry.Space.SmallEtale C S hS G.arrows.obj)
    (hV : IsAffine ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver C S hS G.arrows.obj ⋙
      Stacks.AlgebraicGeometry.BigFppfOver.toScheme C S hS).obj V)) :
    ((Stacks.AlgebraicGeometry.Space.modulePullback C S hS G.source).obj M.F.obj).val.obj (op V) →+
      Stacks.AlgebraicGeometry.Stack.pointSections G M (Stacks.AlgebraicGeometry.Stack.arrowChartPoint G V) :=
  AddMonoidHom.mk' (fun z => Stacks.AlgebraicGeometry.Stack.pointEval G M (Stacks.AlgebraicGeometry.Stack.affineArrowChartPoint G V hV)
    ((Stacks.AlgebraicGeometry.Stack.quotientStackSourceComparison G (Stacks.AlgebraicGeometry.Stack.quotientStackModuleOfGroupoid G M)).val.app (op V)
      (((Stacks.AlgebraicGeometry.Space.modulePullback C S hS G.source).map (Stacks.AlgebraicGeometry.Stack.quotientStackModuleOfGroupoidHom G M)).val.app
        (op V) z))) (fun z z' => by
    rw [(((Stacks.AlgebraicGeometry.Space.modulePullback C S hS G.source).map
      (Stacks.AlgebraicGeometry.Stack.quotientStackModuleOfGroupoidHom G M)).val.app (op V)).hom.map_add z z',
      ((Stacks.AlgebraicGeometry.Stack.quotientStackSourceComparison G (Stacks.AlgebraicGeometry.Stack.quotientStackModuleOfGroupoid G M)).val.app
        (op V)).hom.map_add]
    exact Stacks.AlgebraicGeometry.Stack.pointEval_add G M _ _ _)

/-- `arrowChartRestrict` as an additive map. -/
def _root_.Stacks.AlgebraicGeometry.Stack.arrowChartRestrictHom (V : Stacks.AlgebraicGeometry.Space.SmallEtale C S hS G.arrows.obj) :
    ((Stacks.AlgebraicGeometry.Space.modulePullback C S hS G.source).obj M.F.obj).val.obj (op V) →+
      Stacks.AlgebraicGeometry.Stack.pointSections G M (Stacks.AlgebraicGeometry.Stack.arrowChartPoint G V) :=
  AddMonoidHom.mk' (Stacks.AlgebraicGeometry.Stack.arrowChartRestrict G M V) (Stacks.AlgebraicGeometry.Stack.arrowChartRestrict_add G M V)

/-- `sourceComparisonEval` unfolded. -/
private theorem _root_.Stacks.AlgebraicGeometry.Stack.sourceComparisonEval_apply (V : Stacks.AlgebraicGeometry.Space.SmallEtale C S hS G.arrows.obj)
    (hV : IsAffine ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver C S hS G.arrows.obj ⋙
      Stacks.AlgebraicGeometry.BigFppfOver.toScheme C S hS).obj V))
    (z : ((Stacks.AlgebraicGeometry.Space.modulePullback C S hS G.source).obj M.F.obj).val.obj (op V)) :
    Stacks.AlgebraicGeometry.Stack.sourceComparisonEval G M V hV z = Stacks.AlgebraicGeometry.Stack.pointEval G M (Stacks.AlgebraicGeometry.Stack.affineArrowChartPoint G V hV)
      ((Stacks.AlgebraicGeometry.Stack.quotientStackSourceComparison G (Stacks.AlgebraicGeometry.Stack.quotientStackModuleOfGroupoid G M)).val.app (op V)
        (((Stacks.AlgebraicGeometry.Space.modulePullback C S hS G.source).map (Stacks.AlgebraicGeometry.Stack.quotientStackModuleOfGroupoidHom G M)).val.app
          (op V) z)) := rfl

/-- **The source half of the compatibility with the transitions**: over an affine chart `V` of
`R` carrying an affine square over `s`, `c_s ∘ s^*ψ` read in `Γ(V, (s ∘ v)^*𝒢)` is the chart
section along the point `v` of `V`. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.pointEval_sourceComparison (V : Stacks.AlgebraicGeometry.Space.SmallEtale C S hS G.arrows.obj)
    (hV : IsAffine ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver C S hS G.arrows.obj ⋙
      Stacks.AlgebraicGeometry.BigFppfOver.toScheme C S hS).obj V)) (A : Stacks.AlgebraicGeometry.Space.AffineEtale C S hS G.objects.obj)
    (g : (Stacks.AlgebraicGeometry.Space.SmallEtale.toOver C S hS G.arrows.obj).obj V ⟶
      (Stacks.AlgebraicGeometry.Space.SmallEtale.toOver C S hS G.objects.obj).obj A.obj)
    (hg : V.obj.hom ≫ G.source.hom = yoneda.map g ≫ A.obj.obj.hom)
    (z : ((Stacks.AlgebraicGeometry.Space.modulePullback C S hS G.source).obj M.F.obj).val.obj (op V)) :
    Stacks.AlgebraicGeometry.Stack.sourceComparisonEval G M V hV z = Stacks.AlgebraicGeometry.Stack.arrowChartRestrict G M V z := by
  let := Stacks.AlgebraicGeometry.Space.chartDiagramAlgebra C S hS G.source ⟨V, A.obj, g, hg⟩
  have hb := Stacks.AlgebraicGeometry.Space.bijective_modulePullbackChartBaseChange_of_isQuasicoherentOnSite C S hS
    G.source M.F.obj M.F.property ⟨V, A.obj, g, hg⟩ hV A.property
  refine Stacks.eq_of_baseChange_surjective
    (Stacks.AlgebraicGeometry.Space.modulePullbackChartBaseChange C S hS G.source M.F.obj ⟨V, A.obj, g, hg⟩) hb.2
    (Stacks.AlgebraicGeometry.Stack.sourceComparisonEval G M V hV) (Stacks.AlgebraicGeometry.Stack.arrowChartRestrictHom G M V)
    (fun a q => Stacks.AlgebraicGeometry.Stack.arrowSelfScalar G V a • q) (fun a p => ?_) (fun a p => ?_) (fun m => ?_) z
  · rw [Stacks.AlgebraicGeometry.Stack.sourceComparisonEval_apply, (((Stacks.AlgebraicGeometry.Space.modulePullback C S hS G.source).map
      (Stacks.AlgebraicGeometry.Stack.quotientStackModuleOfGroupoidHom G M)).val.app (op V)).hom.map_smul a p,
      ((Stacks.AlgebraicGeometry.Stack.quotientStackSourceComparison G (Stacks.AlgebraicGeometry.Stack.quotientStackModuleOfGroupoid G M)).val.app
        (op V)).hom.map_smul]
    exact Stacks.AlgebraicGeometry.Stack.pointEval_arrow_smul G M V hV a _
  · exact Stacks.AlgebraicGeometry.Stack.arrowChartRestrict_smul G M V a p
  · have key : Stacks.AlgebraicGeometry.Space.modulePullbackChartBaseChange C S hS G.source M.F.obj ⟨V, A.obj, g, hg⟩
        ((1 : Stacks.AlgebraicGeometry.Space.chartRing C S hS G.arrows.obj G.arrows.property V) ⊗ₜ m) =
        Stacks.AlgebraicGeometry.Space.modulePullbackChartSection C S hS G.source M.F.obj ⟨V, A.obj, g, hg⟩ m :=
      (Stacks.AlgebraicGeometry.Space.modulePullbackChartBaseChange_tmul C S hS G.source M.F.obj _ 1 m).trans (one_smul _ _)
    rw [key, Stacks.AlgebraicGeometry.Stack.sourceComparisonEval_apply]
    have e := Stacks.AlgebraicGeometry.Space.modulePullbackChartSection_map C S hS G.source _
      (Stacks.AlgebraicGeometry.Stack.quotientStackModuleOfGroupoidHom G M) ⟨V, A.obj, g, hg⟩ m
    refine (congrArg (fun w => Stacks.AlgebraicGeometry.Stack.pointEval G M (Stacks.AlgebraicGeometry.Stack.affineArrowChartPoint G V hV)
      ((Stacks.AlgebraicGeometry.Stack.quotientStackSourceComparison G (Stacks.AlgebraicGeometry.Stack.quotientStackModuleOfGroupoid G M)).val.app (op V) w))
        e).trans ?_
    exact Stacks.AlgebraicGeometry.Stack.pointEval_sourceComparison_chartSection G M V hV A g hg m

end AlgebraicGeometry.Stack

end
