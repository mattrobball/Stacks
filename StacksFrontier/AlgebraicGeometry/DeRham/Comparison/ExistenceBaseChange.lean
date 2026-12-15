module

public import StacksFrontier.AlgebraicGeometry.DeRham.Comparison.Existence
public import StacksFrontier.AlgebraicGeometry.DeRham.Comparison.PresentationMapsChartSquares
public import StacksFrontier.AlgebraicGeometry.DeRham.Comparison.Rule
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.DiagonalConormal
public import StacksFrontier.AlgebraicGeometry.NaiveCotangentDeterminant.PullbackIso

/-!
# The maps of Section 0FL7 are compatible with base change; Stacks Tag 0FLA

For a commutative square `b ≫ f = f' ≫ a` of locally quasi-finite syntomic morphisms which
induces an open immersion of `Y'` into `X' ×_X Y`, the glued maps
`AlgebraicGeometry.Scheme.Hom.chartGarelMaps` of `f` and of `f'` satisfy condition (0H9E) of
Section 0FL7, through the identification `b^*det(NL_{Y/X}) ≅ det(NL_{Y'/X'})`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.chartGarelMaps_isCompatible`: condition (0H9E).
* `AlgebraicGeometry.GarelRule.existsUnique_isNormalized_isMultiplicative_isCompatible`:
  Stacks Tag 0FLA, the existence and uniqueness of the rule of maps of Section 0FL7.
-/

namespace Stacks
@[expose] public noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite
open scoped _root_.TensorProduct

universe u

namespace AlgebraicGeometry.Scheme.Hom
open scoped _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme _root_.AlgebraicGeometry.Scheme.Hom

variable {X Y : AlgebraicGeometry.Scheme.{u}} (f : Y ⟶ X) (hf : Syntomic f)

attribute [local instance] isQuasicoherent_relativeDifferentialForms

/-- A morphism of sheaves of modules on sections over an open, in the two spellings. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Modules.Hom.app_eq_val_app {Z : AlgebraicGeometry.Scheme.{u}}
    {M N : Z.Modules} (φ : M ⟶ N) (U : Z.Opens) (x : Γ(M, U)) :
    φ.app U x = φ.val.app (op U) x :=
  rfl

section BaseChange

variable {X' Y' : AlgebraicGeometry.Scheme.{u}} {f' : Y' ⟶ X'} {a : X' ⟶ X} {b : Y' ⟶ Y} (w : b ≫ f = f' ≫ a)
  [AlgebraicGeometry.IsOpenImmersion (pullback.lift b f' w)] (hf' : Syntomic f')

/-- **`detNLPullbackIso` on the pullback of a section over a chart**: over a chart `(U', V')` of
`f'` lying over a chart `(U, V)` of `f`, the pullback of a section of `det(NL_{Y/X})` over `V`,
carried by `detNLPullbackIso`, is the base change map of determinants. -/
theorem detNLSectionsEquiv_detNLPullbackIso_hom_pullbackSection (c : (chartIndex f).ι)
    (c' : (chartIndex f').ι) (hU : c'.val.1.val ≤ a ⁻¹ᵁ c.val.1.val) (hV : c'.val.2.val ≤
        b ⁻¹ᵁ c.val.2.val)
    (hsq : (_root_.Stacks.AlgebraicGeometry.Scheme.Hom.IsGoodChartSquare f) w c.property c'.property hU hV) (l : Γ((detNL f hf), c.val.2.val)) :
    (detNLSectionsEquiv f' hf' c' ((detNLPullbackIso w hf hf').hom.val.app (op c'.val.2.val)
        (Scheme.Modules.pullbackSection b ((detNL f hf)) c.val.2.val c'.val.2.val hV l))) =
      detNLSquareMap w hf hf' c c' hU hV hsq ((detNLSectionsEquiv f hf c l)) := by
  refine Eq.trans ?_ (detNLSectionsEquiv_homEquiv_detNLPullbackIso_hom w hf hf'
    (c' := c') (c := c) ⟨hU, hV, hsq⟩ l)
  refine congrArg ((detNLSectionsEquiv f' hf' c')) ?_
  refine (PresheafOfModules.naturality_apply (detNLPullbackIso w hf hf').hom.val
    (homOfLE hV).op _).trans ?_
  rw [Adjunction.homEquiv_unit]
  rfl

open Stacks.PullbackTensorCoherence in
/-- **The base change arrow of Lemma 0H9G on a square of presented charts**, on the pullback of a
local pure tensor. -/
theorem chartTwistedEquiv_twistedPullbackFormsBaseChange_tmul
    (c : {c : (chartIndex f).ι // (ChartPresented f) c})
    (c' : {c' : (chartIndex f').ι // (ChartPresented f') c'}) (hU : c'.val.val.1.val ≤
        a ⁻¹ᵁ c.val.val.1.val)
    (hV : c'.val.val.2.val ≤
        b ⁻¹ᵁ c.val.val.2.val) (hsq : (_root_.Stacks.AlgebraicGeometry.Scheme.Hom.IsGoodChartSquare f) w c.val.property c'.val.property hU
        hV) (p : ℕ)
    (s : Γ((pullbackForms f p), c.val.val.2.val)) (l : Γ((detNL f hf), c.val.val.2.val)) :
    letI := (chartAlgebra f c.val.property)
    letI := (chartAlgebra f' c'.val.property)
    letI := (chartAlgebra a hU)
    letI := (chartAlgebra b hV)
    letI := squareAlgebra f' a hU c'.val.property
    haveI := isScalarTower_squareAlgebra_left hU c'.val.property
    haveI := (_root_.Stacks.AlgebraicGeometry.Scheme.Hom.isScalarTower_squareAlgebra_right f) w c.val.property hU hV c'.val.property
    (chartTwistedEquiv f' hf' c' p
        ((twistedPullbackFormsBaseChange ((detNL f hf)) w (detNLPullbackIso w hf hf').hom p).val.app
          (op c'.val.val.2.val)
              (Scheme.Modules.pullbackSection b ((twistedPullbackForms f ((detNL f hf)) p))
            c.val.val.2.val c'.val.val.2.val hV
                ((twistedPullbackFormsTmul f ((detNL f hf)) p c.val.val.2.val s l))))) =
      TensorProduct.map (ExteriorAlgebra.powMapₛₗ p
          (algebraMap Γ(Y, c.val.val.2.val) Γ(Y', c'.val.val.2.val))
          (Stacks.DeRham.formsBaseChangeMapₛₗ Γ(X, c.val.val.1.val) Γ(Y, c.val.val.2.val)
              Γ(X', c'.val.val.1.val)
            Γ(Y', c'.val.val.2.val)))
        (detNLSquareMap w hf hf' c.val c'.val hU hV hsq)
        ((chartTwistedEquiv f hf c p
            ((twistedPullbackFormsTmul f ((detNL f hf)) p c.val.val.2.val s l)))) := by
  let := (chartAlgebra f c.val.property)
  let := (chartAlgebra f' c'.val.property)
  let := (chartAlgebra a hU)
  let := (chartAlgebra b hV)
  let := squareAlgebra f' a hU c'.val.property
  have := isScalarTower_squareAlgebra_left hU c'.val.property
  have := (_root_.Stacks.AlgebraicGeometry.Scheme.Hom.isScalarTower_squareAlgebra_right f) w c.val.property hU hV c'.val.property
  refine (congrArg ((chartTwistedEquiv f' hf' c' p)) (PresheafOfModules.naturality_apply
    (twistedPullbackFormsBaseChange ((detNL f hf)) w (detNLPullbackIso w hf hf').hom p).val
    (homOfLE hV).op _)).trans ?_
  refine (congrArg (fun z => (chartTwistedEquiv f' hf' c' p
    (((twistedPullbackForms f' ((detNL f' hf')) p)).val.map (homOfLE hV).op z)))
    (twistedPullbackFormsBaseChange_pullbackUnit_tmul ((detNL f hf)) w
      (detNLPullbackIso w hf hf').hom p c.val.val.2.val s l)).trans ?_
  refine (congrArg ((chartTwistedEquiv f' hf' c' p)) (tmul_restrict (homOfLE hV).op _ _)).trans ?_
  refine (congrArg (fun z => (chartTwistedEquiv f' hf' c' p
    ((twistedPullbackFormsTmul f' ((detNL f' hf')) p c'.val.val.2.val z
      (((detNL f' hf')).val.map (homOfLE hV).op ((detNLPullbackIso w hf hf').hom.val.app
        (op (b ⁻¹ᵁ c.val.val.2.val))
            (Stacks.RingedSpace.pullbackUnit b.toLRSHom.toShHom ((detNL f hf))
          (op c.val.val.2.val) l)))))))
    (PresheafOfModules.naturality_apply (pullbackFormsBaseChange w p).val
      (homOfLE hV).op _).symm).trans ?_
  refine (congrArg (fun z => (chartTwistedEquiv f' hf' c' p
    ((twistedPullbackFormsTmul f' ((detNL f' hf')) p c'.val.val.2.val
      ((pullbackFormsBaseChange w p).val.app (op c'.val.val.2.val)
        (Scheme.Modules.pullbackSection b ((pullbackForms f p)) c.val.val.2.val c'.val.val.2.val
            hV s)) z))))
    (PresheafOfModules.naturality_apply (detNLPullbackIso w hf hf').hom.val
      (homOfLE hV).op _).symm).trans ?_
  refine ((chartTwistedEquiv_tmul f' hf' c' p _ _)).trans ?_
  refine Eq.trans ?_ (congrArg _ ((chartTwistedEquiv_tmul f hf c p s l))).symm
  refine Eq.trans ?_ (TensorProduct.map_tmul _ _ _ _).symm
  refine congrArg₂ (· ⊗ₜ ·) ?_ ?_
  · refine (congrArg
      (Scheme.pullbackFormsSectionsEquiv c'.val.val.2.property f' c'.val.val.1.property
      c'.val.property p)
      (Scheme.Modules.Hom.app_eq_val_app (pullbackFormsBaseChange w p) c'.val.val.2.val
          _).symm).trans ?_
    exact Scheme.pullbackFormsSectionsEquiv_pullbackFormsBaseChange_formsBaseChangeMapₛₗ
      c.val.val.2.property f c.val.val.1.property c.val.property b c'.val.val.2.property w
      c'.val.val.1.property c'.val.property hU hV p s
  · exact detNLSectionsEquiv_detNLPullbackIso_hom_pullbackSection f hf w hf' c.val c'.val hU hV
      hsq l

/-- **The base change arrow of Lemma 0H9G on a square of presented charts** is the base change
map of pulled back forms tensored with the base change map of determinants. -/
theorem chartTwistedEquiv_twistedPullbackFormsBaseChange
    (c : {c : (chartIndex f).ι // (ChartPresented f) c})
    (c' : {c' : (chartIndex f').ι // (ChartPresented f') c'}) (hU : c'.val.val.1.val ≤
        a ⁻¹ᵁ c.val.val.1.val)
    (hV : c'.val.val.2.val ≤
        b ⁻¹ᵁ c.val.val.2.val) (hsq : (_root_.Stacks.AlgebraicGeometry.Scheme.Hom.IsGoodChartSquare f) w c.val.property c'.val.property hU
        hV) (p : ℕ)
    (x : Γ((twistedPullbackForms f ((detNL f hf)) p), c.val.val.2.val)) :
    letI := (chartAlgebra f c.val.property)
    letI := (chartAlgebra f' c'.val.property)
    letI := (chartAlgebra a hU)
    letI := (chartAlgebra b hV)
    letI := squareAlgebra f' a hU c'.val.property
    haveI := isScalarTower_squareAlgebra_left hU c'.val.property
    haveI := (_root_.Stacks.AlgebraicGeometry.Scheme.Hom.isScalarTower_squareAlgebra_right f) w c.val.property hU hV c'.val.property
    (chartTwistedEquiv f' hf' c' p
        ((twistedPullbackFormsBaseChange ((detNL f hf)) w (detNLPullbackIso w hf hf').hom p).val.app
          (op c'.val.val.2.val)
              (Scheme.Modules.pullbackSection b ((twistedPullbackForms f ((detNL f hf)) p))
            c.val.val.2.val c'.val.val.2.val hV x))) =
      TensorProduct.map (ExteriorAlgebra.powMapₛₗ p
          (algebraMap Γ(Y, c.val.val.2.val) Γ(Y', c'.val.val.2.val))
          (Stacks.DeRham.formsBaseChangeMapₛₗ Γ(X, c.val.val.1.val) Γ(Y, c.val.val.2.val)
              Γ(X', c'.val.val.1.val)
            Γ(Y', c'.val.val.2.val)))
        (detNLSquareMap w hf hf' c.val c'.val hU hV hsq)
        ((chartTwistedEquiv f hf c p x)) := by
  let := (chartAlgebra f c.val.property)
  let := (chartAlgebra f' c'.val.property)
  let := (chartAlgebra a hU)
  let := (chartAlgebra b hV)
  let := squareAlgebra f' a hU c'.val.property
  have := isScalarTower_squareAlgebra_left hU c'.val.property
  have := (_root_.Stacks.AlgebraicGeometry.Scheme.Hom.isScalarTower_squareAlgebra_right f) w c.val.property hU hV c'.val.property
  suffices H : ∀ z, (chartTwistedEquiv f' hf' c' p
        ((twistedPullbackFormsBaseChange ((detNL f hf)) w (detNLPullbackIso w hf hf').hom p).val.app
          (op c'.val.val.2.val)
              (Scheme.Modules.pullbackSection b ((twistedPullbackForms f ((detNL f hf)) p))
            c.val.val.2.val c'.val.val.2.val hV
                (((twistedSectionsEquiv f c.val.val.2.property ((detNL f hf)) p)).symm z)))) =
      TensorProduct.map (ExteriorAlgebra.powMapₛₗ p
          (algebraMap Γ(Y, c.val.val.2.val) Γ(Y', c'.val.val.2.val))
          (Stacks.DeRham.formsBaseChangeMapₛₗ Γ(X, c.val.val.1.val) Γ(Y, c.val.val.2.val)
              Γ(X', c'.val.val.1.val)
            Γ(Y', c'.val.val.2.val)))
        (detNLSquareMap w hf hf' c.val c'.val hU hV hsq)
        ((chartTwistedEquiv f hf c p
            (((twistedSectionsEquiv f c.val.val.2.property ((detNL f hf)) p)).symm z))) by
    have hx := H ((twistedSectionsEquiv f c.val.val.2.property ((detNL f hf)) p x))
    simpa only [LinearEquiv.symm_apply_apply] using hx
  intro z
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' =>
    refine (congrArg (fun y => (chartTwistedEquiv f' hf' c' p
        ((twistedPullbackFormsBaseChange ((detNL f hf)) w (detNLPullbackIso w hf hf').hom p).val.app
          (op c'.val.val.2.val)
              (Scheme.Modules.pullbackSection b ((twistedPullbackForms f ((detNL f hf)) p))
            c.val.val.2.val c'.val.val.2.val hV y)))) (map_add _ _ _)).trans ?_
    refine (congrArg (fun y => (chartTwistedEquiv f' hf' c' p
        ((twistedPullbackFormsBaseChange ((detNL f hf)) w (detNLPullbackIso w hf hf').hom p).val.app
          (op c'.val.val.2.val) y)))
      (Stacks.Conormal.pullbackSection_add b _ _ _ hV _ _)).trans ?_
    refine (congrArg ((chartTwistedEquiv f' hf' c' p)) (map_add _ _ _)).trans ?_
    refine (map_add _ _ _).trans ?_
    refine (congrArg₂ (· + ·) hz hz').trans ?_
    simp only [map_add]
  | tmul s l =>
    refine (congrArg (fun y => (chartTwistedEquiv f' hf' c' p
        ((twistedPullbackFormsBaseChange ((detNL f hf)) w (detNLPullbackIso w hf hf').hom p).val.app
          (op c'.val.val.2.val)
              (Scheme.Modules.pullbackSection b ((twistedPullbackForms f ((detNL f hf)) p))
            c.val.val.2.val c'.val.val.2.val hV y))))
      ((twistedSectionsEquiv_symm_tmul f c.val.val.2.property ((detNL f hf)) p s l))).trans ?_
    refine (chartTwistedEquiv_twistedPullbackFormsBaseChange_tmul f hf w hf' c c' hU hV hsq p s
      l).trans ?_
    exact congrArg (fun y => TensorProduct.map (ExteriorAlgebra.powMapₛₗ p
          (algebraMap Γ(Y, c.val.val.2.val) Γ(Y', c'.val.val.2.val))
          (Stacks.DeRham.formsBaseChangeMapₛₗ Γ(X, c.val.val.1.val) Γ(Y, c.val.val.2.val)
              Γ(X', c'.val.val.1.val)
            Γ(Y', c'.val.val.2.val)))
        (detNLSquareMap w hf hf' c.val c'.val hU hV hsq)
        ((chartTwistedEquiv f hf c p y)))
      ((twistedSectionsEquiv_symm_tmul f c.val.val.2.property ((detNL f hf)) p s l)).symm

/-- A restriction map of a sheaf of modules on sections, in the two spellings. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Modules.presheaf_map_eq_val_map {Z : AlgebraicGeometry.Scheme.{u}}
    (M : Z.Modules) {U V : Z.Opens} (i : V ⟶ U) (x : Γ(M, U)) :
    M.presheaf.map i.op x = M.val.map i.op x :=
  rfl

variable [AlgebraicGeometry.LocallyQuasiFinite f] [AlgebraicGeometry.LocallyQuasiFinite f']

omit [AlgebraicGeometry.LocallyQuasiFinite f] in
/-- **Presented charts of `f'` over a presented chart of `f`, near each point**: on them the maps
of Remark 0FL9 are compatible with the base change maps of forms and of determinants. -/
theorem exists_chartOver_chartGarelMap (c : {c : (chartIndex f).ι // (ChartPresented f) c}) (p : ℕ)
    (z : {z : Y' // z ∈ b ⁻¹ᵁ c.val.val.2.val}) :
    ∃ (c' : {c' : (chartIndex f').ι // (ChartPresented f') c'})
      (hU : c'.val.val.1.val ≤ a ⁻¹ᵁ c.val.val.1.val) (hV : c'.val.val.2.val ≤
          b ⁻¹ᵁ c.val.val.2.val)
      (hsq : (_root_.Stacks.AlgebraicGeometry.Scheme.Hom.IsGoodChartSquare f) w c.val.property c'.val.property hU hV),
      z.val ∈ c'.val.val.2.val ∧ c'.val.val.2.val ≤ b ⁻¹ᵁ c.val.val.2.val ∧
      letI := (chartAlgebra f c.val.property)
      letI := (chartAlgebra f' c'.val.property)
      letI := (chartAlgebra a hU)
      letI := (chartAlgebra b hV)
      letI := squareAlgebra f' a hU c'.val.property
      haveI := isScalarTower_squareAlgebra_left hU c'.val.property
      haveI := (_root_.Stacks.AlgebraicGeometry.Scheme.Hom.isScalarTower_squareAlgebra_right f) w c.val.property hU hV c'.val.property
      ∀ ω : ⋀[Γ(Y, c.val.val.2.val)]^p Ω[Γ(Y, c.val.val.2.val)⁄ℤ],
        (chartGarelMap f' hf' c' p (ExteriorAlgebra.powMapₛₗ p
            (algebraMap Γ(Y, c.val.val.2.val) Γ(Y', c'.val.val.2.val))
            (Stacks.DeRham.kaehlerMapₛₗ _ _) ω)) =
          TensorProduct.map (ExteriorAlgebra.powMapₛₗ p
              (algebraMap Γ(Y, c.val.val.2.val) Γ(Y', c'.val.val.2.val))
              (Stacks.DeRham.formsBaseChangeMapₛₗ Γ(X, c.val.val.1.val) Γ(Y, c.val.val.2.val)
                Γ(X', c'.val.val.1.val) Γ(Y', c'.val.val.2.val)))
            (detNLSquareMap w hf hf' c.val c'.val hU hV hsq) ((chartGarelMap f hf c p ω)) := by
  have h := exists_chartOver_presentationDetNLMap w hf hf' c.val c.property z.property z.property
  obtain ⟨c', hU, hV, hsq, hm, hl, hP, hid⟩ := h
  have := (isRelativeGlobalCompleteIntersection_chartPresentation f' ⟨c', hP⟩)
  exact ⟨⟨c', hP⟩, hU, hV, hsq, hm, hl,
    fun ω => hid ((chartPresentation f c)).2 ((chartPresentation f' ⟨c', hP⟩)).2 p ω⟩

/-- **The glued maps satisfy condition (0H9E)**: for a commutative square `b ≫ f = f' ≫ a` of
locally quasi-finite syntomic morphisms which induces an open immersion of `Y'` into
`X' ×_X Y`, the maps of `f` and of `f'` are compatible as in Lemma 0H9G through the
identification `b^*det(NL_{Y/X}) ≅ det(NL_{Y'/X'})` of Discriminants, Section 0FKB. -/
theorem chartGarelMaps_isCompatible :
    GarelMaps.IsCompatible w (detNLPullbackIso w hf hf').hom ((chartGarelMaps f hf))
      ((chartGarelMaps f' hf')) := by
  refine GarelMaps.isCompatible_of_isBasis w _ _ _
    ((chartIndex f).isBasis_of_refines (ChartPresented f)
      (fun c _ hy => (exists_refines_chartPresented f hf c hy)) (fun c => c.val.val.2.val)
          (fun _ => rfl))
    (fun _ _ => Set.univ) (fun _ _ _ => Submodule.span_univ) ?_
  rintro p _ ⟨c, rfl⟩ η -
  beta_reduce
  have hex := (_root_.Stacks.AlgebraicGeometry.Scheme.Hom.exists_chartOver_chartGarelMap f) hf w hf' c p
  choose κ hU hV hsq hmem hle hid using hex
  refine Stacks.BasisRestriction.moduleSheafSection_ext_of_cover _ (fun z =>
      (κ z).val.val.2.val) hle
    (fun y hy => ⟨⟨y, hy⟩, hmem ⟨y, hy⟩⟩) _ _ fun z => ?_
  refine ((chartTwistedEquiv f' hf' (κ z) p)).injective ?_
  refine (congrArg ((chartTwistedEquiv f' hf' (κ z) p)) (PresheafOfModules.naturality_apply
    (twistedPullbackFormsBaseChange ((detNL f hf)) w (detNLPullbackIso w hf hf').hom p).val
    (homOfLE (hle z)).op _).symm).trans ?_
  refine (chartTwistedEquiv_twistedPullbackFormsBaseChange f hf w hf' c (κ z) (hU z) (hV z)
    (hsq z) p _).trans ?_
  refine (congrArg _ ((chartTwistedEquiv_chartGarelMaps_app f hf p c η))).trans ?_
  refine Eq.trans ?_ (congrArg ((chartTwistedEquiv f' hf' (κ z) p))
    (PresheafOfModules.naturality_apply ((chartGarelMaps f' hf' p)).val (homOfLE (hle z)).op _))
  refine Eq.trans ?_ (congrArg (fun y => (chartTwistedEquiv f' hf' (κ z) p
    (((chartGarelMaps f' hf' p)).val.app (op (κ z).val.val.2.val) y)))
    ((Scheme.absoluteFormsMap_app_pullbackSection (b := b) (hb := hV z) p η).trans
      (Scheme.Modules.presheaf_map_eq_val_map _ (homOfLE (hle z)) _)))
  refine Eq.trans ?_ ((chartTwistedEquiv_chartGarelMaps_app f' hf' p (κ z) _)).symm
  refine Eq.trans ?_ (congrArg ((chartGarelMap f' hf' (κ z) p))
    (?e : _ = (let := chartAlgebra b (hV z)
      ExteriorAlgebra.powMapₛₗ p (algebraMap Γ(Y, c.val.val.2.val) Γ(Y', (κ z).val.val.2.val))
        (Stacks.DeRham.kaehlerMapₛₗ Γ(Y, c.val.val.2.val) Γ(Y', (κ z).val.val.2.val))
        (Scheme.absoluteFormsSectionsEquiv Y c.val.val.2.property p η)))).symm
  case e =>
    exact Scheme.absoluteFormsSectionsEquiv_absoluteFormsMap_pullbackSection_kaehlerMapₛₗ
      c.val.val.2.property b (κ z).val.val.2.property (hV z) p η
  exact (hid z _).symm

end BaseChange

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.GarelRule
open scoped _root_.AlgebraicGeometry

open _root_.CategoryTheory.MonoidalCategory Scheme.Hom _root_.AlgebraicGeometry.Scheme.Hom

attribute [local instance] Stacks.PullbackGradedAlgebra.monoidalCategory
  Stacks.AlgebraicGeometry.PullbackSectionMul.schemeTensorStrict

/-- **The rule of Stacks Tag 0FLA**: to a locally quasi-finite syntomic morphism it assigns the
maps glued from the maps of Remark 0FL9 on presented charts. -/
def chartRule : GarelRule.{u} := fun _ _ f hf hq =>
  haveI := hq
  (chartGarelMaps f hf)

/-- The rule `chartRule` satisfies (0H9C). -/
theorem chartRule_isNormalized : chartRule.{u}.IsNormalized := fun _ _ f hf hq =>
  have := hq
  (chartGarelMaps_isNormalized f) hf

/-- The rule `chartRule` satisfies (0H9D). -/
theorem chartRule_isMultiplicative : chartRule.{u}.IsMultiplicative := fun _ _ f hf hq =>
  have := hq
  (chartGarelMaps_isMultiplicative f) hf

/-- The rule `chartRule` satisfies (0H9E). -/
theorem chartRule_isCompatible : chartRule.{u}.IsCompatible :=
  fun _ _ _ _ f _ _ _ w _ hf hq hf' hq' =>
    have := hq
    have := hq'
    (_root_.Stacks.AlgebraicGeometry.Scheme.Hom.chartGarelMaps_isCompatible f) hf w hf'

/-- There exists a unique rule that to every locally quasi-finite syntomic morphism of schemes
`f : Y ⟶ X` assigns `𝒪_Y`-module maps
`c^p_{Y/X} : Ω^p_{Y/ℤ} ⟶ f^*Ω^p_{X/ℤ} ⊗_{𝒪_Y} det(NL_{Y/X})` for `p ≥ 0` satisfying (0H9C),
(0H9D) and (0H9E). In particular, the composition of `c^p_{Y/X}` with
`f^*Ω^p_{X/ℤ} ⟶ Ω^p_{Y/ℤ}` is multiplication by `δ(NL_{Y/X})`. -/
@[stacks 0FLA "the unique rule c^p_{Y/X} satisfying 0H9C, 0H9D and 0H9E, and its composition \
with f^*Ω^p_{X/Z} → Ω^p_{Y/Z} is multiplication by δ(NL_{Y/X})"]
theorem existsUnique_isNormalized_isMultiplicative_isCompatible :
    (∃! c : GarelRule.{u}, c.IsNormalized ∧ c.IsMultiplicative ∧ c.IsCompatible) ∧
      ∀ c : GarelRule.{u}, c.IsNormalized → c.IsMultiplicative → c.IsCompatible →
        ∀ ⦃X Y : AlgebraicGeometry.Scheme.{u}⦄ (f : Y ⟶ X) (hf : Syntomic f) (hq : AlgebraicGeometry.LocallyQuasiFinite f) (p : ℕ),
          (absoluteFormsMap f p) ≫ c f hf hq p =
            (ρ_ ((pullbackForms f p))).inv ≫ ((pullbackForms f p) ◁
              Scheme.Modules.globalSectionHom ((detNL f hf)) (haveI := hq; (deltaNL f hf))) :=
  ⟨⟨chartRule, ⟨chartRule_isNormalized, chartRule_isMultiplicative, chartRule_isCompatible⟩,
      fun _ ⟨h₁, h₂, h₃⟩ => eq_of_isNormalized_of_isMultiplicative_of_isCompatible h₁ h₂ h₃
        chartRule_isNormalized chartRule_isMultiplicative chartRule_isCompatible⟩,
    fun _ h₁ h₂ _ _ _ f hf hq p => GarelMaps.absoluteFormsMap_comp (h₁ f hf hq) (h₂ f hf hq) p⟩

end AlgebraicGeometry.GarelRule

end
end Stacks
