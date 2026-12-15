module

public import StacksFrontier.AlgebraicGeometry.Descent.PullbackSectionsSheaf.UnitComparison
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.PresentationDescentUnit
public import StacksFrontier.AlgebraicGeometry.Spaces.RelativeProjTwistDescent.ChartModuleTensorPullback

/-!
# The module attached to the structure sheaf of a scheme chart, and descent of a unit

Let `U` be an object of the big fppf site over `S`.  Stacks 03DX (2) attaches to a quasi-coherent
module `M` on the scheme underlying `U` an `𝒪`-module `M_{yoneda U}` on the representable
algebraic space `yoneda.obj U`,
`AlgebraicGeometry.Space.representedQuasicoherentSchemeEquivalence`. This file identifies the
module attached to the structure sheaf,

`(𝒪_U)_{yoneda U} ≅ 𝒪_{yoneda U}`,

and descends, along a presentation, a morphism out of the structure sheaf attached to a morphism
`u : 𝒪_U ⟶ K` on the scheme of the presentation, given the compatibility of that identification
with inverse images along the two projections.  This is the unit companion of
`AlgebraicGeometry.Space.presentationDescendedMul`.

## Main definitions

* `Stacks.SheafOfModules.pullbackUnitIsoTransport`: the identification `f^*𝒪 ≅ 𝒪` of a morphism of
  ringed topoi, read through an identification of the pullback of modules with another functor.
* `AlgebraicGeometry.Space.quasicoherentUnitObj`: the structure sheaf of the scheme underlying
  `U`, as a quasi-coherent module.
* `AlgebraicGeometry.Space.representedQuasicoherentSchemeUnitIso`: **the module attached to the
  structure sheaf is the structure sheaf.**
* `AlgebraicGeometry.Space.quasicoherentPullbackUnitIso`: `g^*𝒪_U ≅ 𝒪_V` for a morphism of the
  site, as an isomorphism of quasi-coherent modules.
* `AlgebraicGeometry.Space.RepresentedC3UnitCompat`: the compatibility of the identification above
  with inverse images along a morphism of the site.
* `AlgebraicGeometry.Space.representedUnitChartHom`: the morphism `𝒪_{yoneda U} ⟶ K_{yoneda U}`
  attached to `u : 𝒪_U ⟶ K`.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 084D](https://stacks.math.columbia.edu/tag/084D)
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Stacks.SheafOfModules

universe w w' v u₁ v' u'

variable {X : AlgebraicGeometry.RingedSite.{u₁, v, w}}
    {Y : AlgebraicGeometry.RingedSite.{u', v', w'}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
  (f : Stacks.Sheaves.RingedToposModules.RingedToposHom X Y)
  {L : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O) ⥤
    _root_.SheafOfModules.{w} (Tensor.ringSheaf X.O)}
  (α : f.pullbackModules ≅ L)

/-- The identification `f^*𝒪_Y ≅ 𝒪_X` of a morphism of ringed topoi
(`Stacks.Sheaves.RingedToposModules.pullbackModulesObjUnitIso`), read through an identification
`α` of the pullback of modules along `f` with a functor `L`: `L 𝒪_Y ≅ 𝒪_X`.  It is the unit
companion of `Stacks.SheafOfModules.pullbackTensorIsoTransport`. -/
def pullbackUnitIsoTransport :
    L.obj (_root_.SheafOfModules.unit (Tensor.ringSheaf Y.O)) ≅
      _root_.SheafOfModules.unit (Tensor.ringSheaf X.O) :=
  α.symm.app _ ≪≫ (Stacks.Sheaves.RingedToposModules.pullbackModulesObjUnitIso f).symm

end Stacks.SheafOfModules

universe u

namespace AlgebraicGeometry.Space

section Abstract

/-- The abstract shape of `AlgebraicGeometry.Space.transitionCommutes_representedUnitChartHom`,
at variables. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.transition_unit_of_readings {CU CV : Type*} [Category CU] [Category CV]
    (Pt Ps : CU ⥤ CV) {A1 AK I : CU} {IR Rt1 Rs1 RtK RsK AR1 : CV}
    (Uh : A1 ⟶ I) (Ui : I ⟶ A1) (hU : Ui ≫ Uh = 𝟙 I) (au : A1 ⟶ AK)
    (uIt : Pt.obj I ≅ IR) (uIs : Ps.obj I ≅ IR)
    (ct1 : Pt.obj A1 ⟶ Rt1) (cs1 : Ps.obj A1 ≅ Rs1) (ctK : Pt.obj AK ⟶ RtK)
    (csK : Ps.obj AK ≅ RsK) (UR : AR1 ≅ IR)
    (apt : Rt1 ⟶ AR1) (aps : Rs1 ⟶ AR1) (aps' : AR1 ⟶ Rs1) (hps : aps ≫ aps' = 𝟙 Rs1)
    (at' : Rt1 ⟶ RtK) (as' : Rs1 ⟶ RsK) (aκ : RtK ⟶ RsK)
    (hbt : Pt.map Uh ≫ uIt.hom = ct1 ≫ apt ≫ UR.hom)
    (hbs : Ps.map Uh ≫ uIs.hom = cs1.hom ≫ aps ≫ UR.hom)
    (nt : Pt.map au ≫ ctK = ct1 ≫ at')
    (ns : Ps.map au ≫ csK.hom = cs1.hom ≫ as')
    (hm : apt ≫ aps' ≫ as' = at' ≫ aκ) :
    (uIt.hom ≫ uIs.inv) ≫ Ps.map (Ui ≫ au) = Pt.map (Ui ≫ au) ≫ ctK ≫ aκ ≫ csK.inv := by
  have e1 : uIt.hom = Pt.map Ui ≫ ct1 ≫ apt ≫ UR.hom := by
    rw [← hbt, ← Pt.map_comp_assoc, hU, Pt.map_id, Category.id_comp]
  have e2' : uIs.hom = Ps.map Ui ≫ cs1.hom ≫ aps ≫ UR.hom := by
    rw [← hbs, ← Ps.map_comp_assoc, hU, Ps.map_id, Category.id_comp]
  have e2 : uIs.inv ≫ Ps.map Ui = UR.inv ≫ aps' ≫ cs1.inv := by
    rw [Iso.inv_comp_eq, e2']
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [reassoc_of% hps, Iso.hom_inv_id, Category.comp_id]
  have ns' : cs1.inv ≫ Ps.map au = as' ≫ csK.inv := by
    rw [Iso.inv_comp_eq, ← reassoc_of% ns, Iso.hom_inv_id, Category.comp_id]
  rw [Ps.map_comp, Pt.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% e2, e1]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [ns', reassoc_of% hm, reassoc_of% nt]

/-- A functor carries an equation `p⁻¹ ≫ a ≫ k = q⁻¹ ≫ b` to the equation of the images used in
`AlgebraicGeometry.Space.transitionCommutes_representedUnitChartHom`. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.map_comp_eq_of_unit_inv_comp_eq {E D : Type*} [Category E] [Category D]
    (G : E ⥤ D) {Pt Ps I Kt Ks : E} (pt : Pt ≅ I) (ps : Ps ≅ I) (mt : Pt ⟶ Kt) (ms : Ps ⟶ Ks)
    (κ : Kt ⟶ Ks) (hm : pt.inv ≫ mt ≫ κ = ps.inv ≫ ms) :
    G.map pt.hom ≫ G.map ps.inv ≫ G.map ms = G.map mt ≫ G.map κ := by
  rw [← G.map_comp, ← G.map_comp, ← G.map_comp, ← hm, Iso.hom_inv_id_assoc]

end Abstract

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The structure sheaf of the scheme underlying an object `U` of the big fppf site over `S`, as
a quasi-coherent module. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.quasicoherentUnitObj (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS) :
    (SheafOfModules.isQuasicoherent
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U).ringCatSheaf).FullSubcategory :=
  ⟨SheafOfModules.unit ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U).ringCatSheaf, inferInstance⟩

/-- **The module attached to the structure sheaf of a scheme is the structure sheaf.**  For an
object `U` of the big fppf site over `S`, `(𝒪_U)_{yoneda U} ≅ 𝒪_{yoneda U}` on the small étale
site of `yoneda.obj U`, where `(-)_{yoneda U}` is Stacks 03DX (2),
`AlgebraicGeometry.Space.representedQuasicoherentSchemeEquivalence`.  Its first factor is the
identification `ε^*𝒪 ≅ 𝒪` of the associated module (Stacks 03LU at `ε`), read through
`AlgebraicGeometry.SmallEtale.pullbackModulesToZariskiIso` and carried by the comparison of
Stacks 04M0; its second is the identification `f^*𝒪 ≅ 𝒪` at the inverse of that comparison, read
through `Stacks.SheafOfModules.pullbackModulesReindexIso`.  It is the unit companion of
`AlgebraicGeometry.Space.representedQuasicoherentSchemeTensorIso`. -/
def _root_.Stacks.AlgebraicGeometry.Space.representedQuasicoherentSchemeUnitIso (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS) :
    ((Stacks.AlgebraicGeometry.Space.representedQuasicoherentSchemeEquivalence B S hS U).functor.obj
        (Stacks.AlgebraicGeometry.Space.quasicoherentUnitObj B S hS U)).obj ≅
      SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.representedStructureRingSheaf B S hS U) :=
  (Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS U).functor.mapIso
      (Stacks.SheafOfModules.pullbackUnitIsoTransport
        (Stacks.AlgebraicGeometry.SmallEtale.toZariskiRingedToposModulesHom
          (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U) U.left.property)
        (Stacks.AlgebraicGeometry.SmallEtale.pullbackModulesToZariskiIso
          (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U) U.left.property)) ≪≫
    Stacks.SheafOfModules.pullbackUnitIsoTransport
      (Stacks.SheafOfModules.reindexRingedToposModulesHom
        (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj U)) (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U)
        (Stacks.AlgebraicGeometry.Space.representedSchemeCommRingStructureSheaf B S hS U))
      (Stacks.SheafOfModules.pullbackModulesReindexIso (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj U))
        (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U)
        (Stacks.AlgebraicGeometry.Space.representedSchemeCommRingStructureSheaf B S hS U))

/-- **Stacks 03LU for the inverse image along a morphism of the site**: for `g : V ⟶ U`,
`g^*𝒪_U ≅ 𝒪_V` (`AlgebraicGeometry.Scheme.Modules.pullbackUnitIso` of the underlying morphism
of schemes), as an isomorphism of quasi-coherent modules. -/
def _root_.Stacks.AlgebraicGeometry.Space.quasicoherentPullbackUnitIso {V U : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (g : V ⟶ U) :
    Stacks.AlgebraicGeometry.Space.quasicoherentPullbackObj B S hS g (Stacks.AlgebraicGeometry.Space.quasicoherentUnitObj B S hS U) ≅
      Stacks.AlgebraicGeometry.Space.quasicoherentUnitObj B S hS V :=
  ObjectProperty.isoMk _
    (Stacks.AlgebraicGeometry.Scheme.Modules.pullbackUnitIso ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map g))

/-- **The identification of Stacks 03DX (2) of the module attached to the structure sheaf is
compatible with inverse images.**  For a morphism `g : V ⟶ U` of the big fppf site, the square

`g^*((𝒪_U)_{yoneda U}) ≅ g^*𝒪_{yoneda U} ≅ 𝒪_{yoneda V}`

and

`g^*((𝒪_U)_{yoneda U}) ≅ (g^*𝒪_U)_{yoneda V} ≅ (𝒪_V)_{yoneda V} ≅ 𝒪_{yoneda V}`

commutes; the first uses `AlgebraicGeometry.Space.representedQuasicoherentSchemeUnitIso` on `U`
and Stacks 03LU for the morphism of algebraic spaces, the second the identification
`AlgebraicGeometry.Space.modulePullbackRepresentedQuasicoherentIso`, Stacks 03LU on schemes
(`AlgebraicGeometry.Space.quasicoherentPullbackUnitIso`) and
`AlgebraicGeometry.Space.representedQuasicoherentSchemeUnitIso` on `V`.  It is the unit companion
of `AlgebraicGeometry.Space.RepresentedC3TensorCompat`. -/
def _root_.Stacks.AlgebraicGeometry.Space.RepresentedC3UnitCompat {V U : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (g : V ⟶ U) : Prop :=
  (Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g)).map
      (Stacks.AlgebraicGeometry.Space.representedQuasicoherentSchemeUnitIso B S hS U).hom ≫
    (Stacks.AlgebraicGeometry.Space.modulePullbackUnitIso B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g)).hom =
  (Stacks.AlgebraicGeometry.Space.modulePullbackRepresentedQuasicoherentIso B S hS g (Stacks.AlgebraicGeometry.Space.quasicoherentUnitObj B S hS U)).hom ≫
    ((Stacks.AlgebraicGeometry.Space.representedQuasicoherentSchemeEquivalence B S hS V).functor.map
      (Stacks.AlgebraicGeometry.Space.quasicoherentPullbackUnitIso B S hS g).hom).hom ≫
    (Stacks.AlgebraicGeometry.Space.representedQuasicoherentSchemeUnitIso B S hS V).hom

/-- The morphism `𝒪_{yoneda U} ⟶ K_{yoneda U}` attached to a morphism `u : 𝒪_U ⟶ K` of
quasi-coherent modules on the scheme underlying `U`: the inverse of the identification
`(𝒪_U)_{yoneda U} ≅ 𝒪_{yoneda U}` followed by `u_{yoneda U}`. -/
def _root_.Stacks.AlgebraicGeometry.Space.representedUnitChartHom {U : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
    {K : (SheafOfModules.isQuasicoherent
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U).ringCatSheaf).FullSubcategory}
    (u : Stacks.AlgebraicGeometry.Space.quasicoherentUnitObj B S hS U ⟶ K) :
    SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.representedStructureRingSheaf B S hS U) ⟶
      ((Stacks.AlgebraicGeometry.Space.representedQuasicoherentSchemeEquivalence B S hS U).functor.obj K).obj :=
  (Stacks.AlgebraicGeometry.Space.representedQuasicoherentSchemeUnitIso B S hS U).inv ≫
    ((Stacks.AlgebraicGeometry.Space.representedQuasicoherentSchemeEquivalence B S hS U).functor.map u).hom

section Concrete

variable {R U : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (t s : R ⟶ U)
  {K : (SheafOfModules.isQuasicoherent
    ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U).ringCatSheaf).FullSubcategory}
  (κ : Stacks.AlgebraicGeometry.Space.quasicoherentPullbackObj B S hS t K ⟶ Stacks.AlgebraicGeometry.Space.quasicoherentPullbackObj B S hS s K)
  (u : Stacks.AlgebraicGeometry.Space.quasicoherentUnitObj B S hS U ⟶ K)

/-- `AlgebraicGeometry.Space.transitionCommutes_representedUnitChartHom` with the attached
transition and the attached morphism written out. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.representedUnitChartHom_transition_unfolded
    (hbt : Stacks.AlgebraicGeometry.Space.RepresentedC3UnitCompat B S hS t) (hbs : Stacks.AlgebraicGeometry.Space.RepresentedC3UnitCompat B S hS s)
    (hm : (Stacks.AlgebraicGeometry.Space.quasicoherentPullbackUnitIso B S hS t).inv ≫ Stacks.AlgebraicGeometry.Space.quasicoherentPullbackMap B S hS t u ≫ κ =
      (Stacks.AlgebraicGeometry.Space.quasicoherentPullbackUnitIso B S hS s).inv ≫ Stacks.AlgebraicGeometry.Space.quasicoherentPullbackMap B S hS s u) :
    ((Stacks.AlgebraicGeometry.Space.modulePullbackUnitIso B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS t)).hom ≫
        (Stacks.AlgebraicGeometry.Space.modulePullbackUnitIso B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS s)).inv) ≫
      (Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS s)).map
        ((Stacks.AlgebraicGeometry.Space.representedQuasicoherentSchemeUnitIso B S hS U).inv ≫
          ((Stacks.AlgebraicGeometry.Space.representedQuasicoherentSchemeEquivalence B S hS U).functor.map u).hom) =
    (Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS t)).map
        ((Stacks.AlgebraicGeometry.Space.representedQuasicoherentSchemeUnitIso B S hS U).inv ≫
          ((Stacks.AlgebraicGeometry.Space.representedQuasicoherentSchemeEquivalence B S hS U).functor.map u).hom) ≫
      (Stacks.AlgebraicGeometry.Space.modulePullbackRepresentedQuasicoherentIso B S hS t K).hom ≫
        ((Stacks.AlgebraicGeometry.Space.representedQuasicoherentSchemeEquivalence B S hS R).functor.map κ).hom ≫
        (Stacks.AlgebraicGeometry.Space.modulePullbackRepresentedQuasicoherentIso B S hS s K).inv :=
  Stacks.AlgebraicGeometry.Space.transition_unit_of_readings
    (CU := Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (yoneda.obj U)
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U))
    (CV := Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (yoneda.obj R)
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS R))
    (Pt := Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS t))
    (Ps := Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS s))
    (Uh := (Stacks.AlgebraicGeometry.Space.representedQuasicoherentSchemeUnitIso B S hS U).hom)
    (Ui := (Stacks.AlgebraicGeometry.Space.representedQuasicoherentSchemeUnitIso B S hS U).inv)
    (Stacks.AlgebraicGeometry.Space.representedQuasicoherentSchemeUnitIso B S hS U).inv_hom_id
    (au := ((Stacks.AlgebraicGeometry.Space.representedQuasicoherentSchemeEquivalence B S hS U).functor.map u).hom)
    (uIt := Stacks.AlgebraicGeometry.Space.modulePullbackUnitIso B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS t))
    (uIs := Stacks.AlgebraicGeometry.Space.modulePullbackUnitIso B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS s))
    (ct1 := (Stacks.AlgebraicGeometry.Space.modulePullbackRepresentedQuasicoherentIso B S hS t
      (Stacks.AlgebraicGeometry.Space.quasicoherentUnitObj B S hS U)).hom)
    (cs1 := Stacks.AlgebraicGeometry.Space.modulePullbackRepresentedQuasicoherentIso B S hS s (Stacks.AlgebraicGeometry.Space.quasicoherentUnitObj B S hS U))
    (ctK := (Stacks.AlgebraicGeometry.Space.modulePullbackRepresentedQuasicoherentIso B S hS t K).hom)
    (csK := Stacks.AlgebraicGeometry.Space.modulePullbackRepresentedQuasicoherentIso B S hS s K)
    (UR := Stacks.AlgebraicGeometry.Space.representedQuasicoherentSchemeUnitIso B S hS R)
    (apt := ((Stacks.AlgebraicGeometry.Space.representedQuasicoherentSchemeEquivalence B S hS R).functor.map
      (Stacks.AlgebraicGeometry.Space.quasicoherentPullbackUnitIso B S hS t).hom).hom)
    (aps := ((Stacks.AlgebraicGeometry.Space.representedQuasicoherentSchemeEquivalence B S hS R).functor.map
      (Stacks.AlgebraicGeometry.Space.quasicoherentPullbackUnitIso B S hS s).hom).hom)
    (aps' := ((Stacks.AlgebraicGeometry.Space.representedQuasicoherentSchemeEquivalence B S hS R).functor.map
      (Stacks.AlgebraicGeometry.Space.quasicoherentPullbackUnitIso B S hS s).inv).hom)
    (congrArg (fun x => x.hom)
      ((Stacks.AlgebraicGeometry.Space.representedQuasicoherentSchemeEquivalence B S hS R).functor.mapIso
        (Stacks.AlgebraicGeometry.Space.quasicoherentPullbackUnitIso B S hS s)).hom_inv_id)
    (at' := ((Stacks.AlgebraicGeometry.Space.representedQuasicoherentSchemeEquivalence B S hS R).functor.map
      (Stacks.AlgebraicGeometry.Space.quasicoherentPullbackMap B S hS t u)).hom)
    (as' := ((Stacks.AlgebraicGeometry.Space.representedQuasicoherentSchemeEquivalence B S hS R).functor.map
      (Stacks.AlgebraicGeometry.Space.quasicoherentPullbackMap B S hS s u)).hom)
    (aκ := ((Stacks.AlgebraicGeometry.Space.representedQuasicoherentSchemeEquivalence B S hS R).functor.map κ).hom)
    hbt hbs
    (Stacks.AlgebraicGeometry.Space.modulePullbackRepresentedQuasicoherentIso_naturality B S hS t u)
    (Stacks.AlgebraicGeometry.Space.modulePullbackRepresentedQuasicoherentIso_naturality B S hS s u)
    (congrArg (fun x => x.hom)
      (Stacks.AlgebraicGeometry.Space.map_comp_eq_of_unit_inv_comp_eq (Stacks.AlgebraicGeometry.Space.representedQuasicoherentSchemeEquivalence B S hS R).functor
        (Stacks.AlgebraicGeometry.Space.quasicoherentPullbackUnitIso B S hS t) (Stacks.AlgebraicGeometry.Space.quasicoherentPullbackUnitIso B S hS s)
        (Stacks.AlgebraicGeometry.Space.quasicoherentPullbackMap B S hS t u) (Stacks.AlgebraicGeometry.Space.quasicoherentPullbackMap B S hS s u) κ hm))

end Concrete

/-- **The attached morphism out of the structure sheaf carries the identification of Stacks 03LU
to the attached transition.**  Let `t s : R ⟶ U` be morphisms of the big fppf site, `(K, κ)` a
quasi-coherent module on the scheme of `U` with `κ : t^*K ⟶ s^*K`, and `u : 𝒪_U ⟶ K` a morphism
carrying `t^*𝒪_U ≅ 𝒪_R ≅ s^*𝒪_U` to `κ`.  If the identification of Stacks 03DX (2) of the
structure sheaf is compatible with inverse images along `t` and `s`, then
`𝒪_{yoneda U} ≅ (𝒪_U)^a ⟶ K^a` carries `t^*𝒪 ≅ 𝒪 ≅ s^*𝒪` (Stacks 03LU for the represented
morphisms) to `κ^a`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.transitionCommutes_representedUnitChartHom {R U : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (t s : R ⟶ U)
    {K : (SheafOfModules.isQuasicoherent
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U).ringCatSheaf).FullSubcategory}
    (κ : Stacks.AlgebraicGeometry.Space.quasicoherentPullbackObj B S hS t K ⟶ Stacks.AlgebraicGeometry.Space.quasicoherentPullbackObj B S hS s K)
    (u : Stacks.AlgebraicGeometry.Space.quasicoherentUnitObj B S hS U ⟶ K)
    (hbt : Stacks.AlgebraicGeometry.Space.RepresentedC3UnitCompat B S hS t) (hbs : Stacks.AlgebraicGeometry.Space.RepresentedC3UnitCompat B S hS s)
    (hm : (Stacks.AlgebraicGeometry.Space.quasicoherentPullbackUnitIso B S hS t).inv ≫ Stacks.AlgebraicGeometry.Space.quasicoherentPullbackMap B S hS t u ≫ κ =
      (Stacks.AlgebraicGeometry.Space.quasicoherentPullbackUnitIso B S hS s).inv ≫ Stacks.AlgebraicGeometry.Space.quasicoherentPullbackMap B S hS s u) :
    Stacks.AlgebraicGeometry.Space.TransitionCommutes B S hS
      ((Stacks.AlgebraicGeometry.Space.modulePullbackUnitIso B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS t)).hom ≫
        (Stacks.AlgebraicGeometry.Space.modulePullbackUnitIso B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS s)).inv)
      (Stacks.AlgebraicGeometry.Space.representedSchemeTransition B S hS t s K κ) (Stacks.AlgebraicGeometry.Space.representedUnitChartHom B S hS u) := by
  unfold Stacks.AlgebraicGeometry.Space.TransitionCommutes
  exact Stacks.AlgebraicGeometry.Space.representedUnitChartHom_transition_unfolded B S hS t s κ u hbt hbs hm

section Descent

attribute [local irreducible] CategoryTheory.yoneda

variable {B S hS} {X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}
  (P : Stacks.AlgebraicGeometry.Space.Presentation B S hS X.obj X.property)
  {K : (SheafOfModules.isQuasicoherent
    ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj P.U).ringCatSheaf).FullSubcategory}
  (κ : Stacks.AlgebraicGeometry.Space.quasicoherentPullbackObj B S hS P.target K ⟶ Stacks.AlgebraicGeometry.Space.quasicoherentPullbackObj B S hS P.source K)
  (hc : Stacks.AlgebraicGeometry.Space.PresentationSchemeCocycle P K κ) (hu : Stacks.AlgebraicGeometry.Space.PresentationSchemeUnit P K κ)
  (ν : Stacks.AlgebraicGeometry.Space.quasicoherentUnitObj B S hS P.U ⟶ K)
  (hbt : Stacks.AlgebraicGeometry.Space.RepresentedC3UnitCompat B S hS P.target)
  (hbs : Stacks.AlgebraicGeometry.Space.RepresentedC3UnitCompat B S hS P.source)
  (hm : (Stacks.AlgebraicGeometry.Space.quasicoherentPullbackUnitIso B S hS P.target).inv ≫
      Stacks.AlgebraicGeometry.Space.quasicoherentPullbackMap B S hS P.target ν ≫ κ =
    (Stacks.AlgebraicGeometry.Space.quasicoherentPullbackUnitIso B S hS P.source).inv ≫
      Stacks.AlgebraicGeometry.Space.quasicoherentPullbackMap B S hS P.source ν)

include hbt hbs hm in
/-- The attached morphism out of the structure sheaf at a presentation satisfies the hypothesis
of `AlgebraicGeometry.Space.existsUnique_presentationDescendedUnitHom`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.transitionCommutes_presentationUnitChartHom :
    Stacks.AlgebraicGeometry.Space.TransitionCommutes B S hS (U := (Stacks.AlgebraicGeometry.Space.presentationGroupoid P).objects)
      (V := (Stacks.AlgebraicGeometry.Space.presentationGroupoid P).arrows) (a := (Stacks.AlgebraicGeometry.Space.presentationGroupoid P).target)
      (b := (Stacks.AlgebraicGeometry.Space.presentationGroupoid P).source)
      ((Stacks.AlgebraicGeometry.Space.modulePullbackUnitIso B S hS (Stacks.AlgebraicGeometry.Space.presentationGroupoid P).target).hom ≫
        (Stacks.AlgebraicGeometry.Space.modulePullbackUnitIso B S hS (Stacks.AlgebraicGeometry.Space.presentationGroupoid P).source).inv)
      (Stacks.AlgebraicGeometry.Space.presentationSchemeTransition P K κ) (Stacks.AlgebraicGeometry.Space.representedUnitChartHom B S hS ν) := by
  exact Stacks.AlgebraicGeometry.Space.transitionCommutes_representedUnitChartHom B S hS P.target P.source κ ν hbt hbs hm

/-- **The descended unit**: the morphism `𝒪_X ⟶ D(K)` of `𝒪_X`-modules whose inverse image along
the atlas is `𝒪_U ≅ (𝒪_U)^a ⟶ K^a`, through Stacks 03LU and the chart identification. -/
def _root_.Stacks.AlgebraicGeometry.Space.presentationDescendedUnit :
    SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X) ⟶
      (Stacks.AlgebraicGeometry.Space.presentationDescendedModule P K κ hc hu).obj :=
  Stacks.AlgebraicGeometry.Space.presentationDescendedUnitHom P κ hc hu (Stacks.AlgebraicGeometry.Space.representedUnitChartHom B S hS ν)
    (Stacks.AlgebraicGeometry.Space.transitionCommutes_presentationUnitChartHom P κ ν hbt hbs hm)

/-- **The inverse image along the atlas of the descended unit is the attached morphism**, through
Stacks 03LU and the chart identification. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.presentationDescendedUnit_spec :
    (Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.presentationAtlas P)).map
        (Stacks.AlgebraicGeometry.Space.presentationDescendedUnit P κ hc hu ν hbt hbs hm) ≫
        (Stacks.AlgebraicGeometry.Space.presentationDescendedModuleChartIso P K κ hc hu).hom =
      (Stacks.AlgebraicGeometry.Space.modulePullbackUnitIso B S hS (Stacks.AlgebraicGeometry.Space.presentationAtlas P)).hom ≫
        Stacks.AlgebraicGeometry.Space.representedUnitChartHom B S hS ν :=
  Stacks.AlgebraicGeometry.Space.presentationDescendedUnitHom_spec P κ hc hu (Stacks.AlgebraicGeometry.Space.representedUnitChartHom B S hS ν)
    (Stacks.AlgebraicGeometry.Space.transitionCommutes_presentationUnitChartHom P κ ν hbt hbs hm)

/-- **The descended unit is unique**: a morphism `𝒪_X ⟶ D(K)` whose inverse image along the atlas
is the attached morphism is the descended unit. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.presentationDescendedUnit_unique
    (ψ : SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X) ⟶
      (Stacks.AlgebraicGeometry.Space.presentationDescendedModule P K κ hc hu).obj)
    (hψ : (Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.presentationAtlas P)).map ψ ≫
        (Stacks.AlgebraicGeometry.Space.presentationDescendedModuleChartIso P K κ hc hu).hom =
      (Stacks.AlgebraicGeometry.Space.modulePullbackUnitIso B S hS (Stacks.AlgebraicGeometry.Space.presentationAtlas P)).hom ≫
        Stacks.AlgebraicGeometry.Space.representedUnitChartHom B S hS ν) :
    ψ = Stacks.AlgebraicGeometry.Space.presentationDescendedUnit P κ hc hu ν hbt hbs hm :=
  Stacks.AlgebraicGeometry.Space.presentationDescendedUnitHom_unique P κ hc hu (Stacks.AlgebraicGeometry.Space.representedUnitChartHom B S hS ν)
    (Stacks.AlgebraicGeometry.Space.transitionCommutes_presentationUnitChartHom P κ ν hbt hbs hm) ψ hψ

end Descent

end AlgebraicGeometry.Space

end
