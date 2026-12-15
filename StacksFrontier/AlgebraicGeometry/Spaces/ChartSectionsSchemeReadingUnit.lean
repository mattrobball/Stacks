module

public import StacksFrontier.AlgebraicGeometry.Spaces.ChartSectionsSchemeReading
public import StacksFrontier.AlgebraicGeometry.Spaces.ChartSchemeRestrictionSectionsUnit
public import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedZariskiPullbackSection

/-!
# θ on the structure sheaf

For a chart `W` of an algebraic space `Y`, the identification
`AlgebraicGeometry.Space.chartSectionsReadingEquiv` of the sections of a module over `W` with the
global sections of its scheme reading at `W` is, for `𝒪_Y` and under
`schemeReadingChartIso ≪≫ restrictToChartSchemeUnitIso`, the identity on functions:

* `AlgebraicGeometry.Space.chartSectionsReadingEquiv_unit_one`: `1 ↦ 1`;
* `AlgebraicGeometry.Space.chartSectionsReadingEquiv_unit_apply`: `r ↦ r` for every function `r`
  on `W`.

The unit case is a chase through the four factors of the composite (the étale pullback
comparison, the identity-chart identification, the transport along
`restrictToChartScheme_eq_atIdEtaleChart`, and the unit identification); the transport is handled
by heterogeneous equality of sheafification units over the two equal Zariski presheaves.  The
general case follows from the unit case by the linearity of θ over the functions on the chart
(`AlgebraicGeometry.Space.chartSectionsReadingEquiv_smul`).

The steps that compare sections of the reading with sections over the top chart are elaborated
with `AlgebraicGeometry.Space.representedSmallEtaleEquivalence` locally irreducible: the sections
of the inverse images involved are sealed, and none of those comparisons needs the construction of
the equivalence, which the unifier otherwise unfolds while it compares the charts.
-/

attribute [local instance] Stacks.AlgebraicGeometry.Space.moduleChartSections

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace Stacks.SheafOfModules.SheafificationUnit

variable {C : Type*} [Category C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Sheafifying a morphism of presheaves of modules, on a sheafification unit. -/
theorem sheafification_map_toSheafify {P Q : PresheafOfModules.{u} R.obj} (f : P ⟶ Q)
    (U : Cᵒᵖ) (m : P.obj U) :
    ((PresheafOfModules.sheafification (𝟙 R.obj)).map f).val.app U
        ((CategoryTheory.toSheafify J P.presheaf).app U m) =
      (CategoryTheory.toSheafify J Q.presheaf).app U (f.app U m) :=
  (congrArg (fun φ => φ.app U m)
    ((PresheafOfModules.sheafificationAdjunction (J := J) (𝟙 R.obj)).unit.naturality f)).symm

/-- The counit of the sheafification of presheaves of modules, on a sheafification unit. -/
theorem counitApp_toSheafify (M : _root_.SheafOfModules.{u} R) (U : Cᵒᵖ) (m : M.val.obj U) :
    (EpiMono.counitApp (J := J) M).val.app U
        ((CategoryTheory.toSheafify J M.val.presheaf).app U m) = m :=
  congrArg (fun φ => φ.app U m)
    ((PresheafOfModules.sheafificationAdjunction (J := J) (𝟙 R.obj)).right_triangle_components M)

end Stacks.SheafOfModules.SheafificationUnit

namespace Stacks.SheafOfModules.SheafificationUnit

/-- The restriction maps of the unit sheaf of modules carry `1` to `1`. -/
theorem unit_val_map_one {C : Type*} [Category C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} {U V : Cᵒᵖ} (f : U ⟶ V) :
    (_root_.SheafOfModules.unit R).val.map f (1 : R.obj.obj U) = (1 : R.obj.obj V) :=
  map_one (R.obj.map f).hom

end Stacks.SheafOfModules.SheafificationUnit

namespace AlgebraicGeometry.Space

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section IsoPushforward

variable {F : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S hS F)
  (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS F hF) (U : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS F)
  [HasSheafify (Opens.grothendieckTopology (Stacks.AlgebraicGeometry.Space.chartScheme U)) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology (Stacks.AlgebraicGeometry.Space.chartScheme U)).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(Stacks.AlgebraicGeometry.Space.openChartFunctor B S hS F U).IsContinuous
    (Opens.grothendieckTopology ↥(Stacks.AlgebraicGeometry.Space.chartScheme U)) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS F)]

/-- The inverse of the direct-image identification of the chart restriction is the
sheafification unit of the universe-lifted section. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.restrictToChartSchemeIsoPushforward_inv_app (O : (Stacks.AlgebraicGeometry.Space.chartScheme U).Opens)
    (b : M.val.obj (op ((Stacks.AlgebraicGeometry.Space.openChartFunctor B S hS F U).obj O))) :
    (Stacks.AlgebraicGeometry.Space.restrictToChartSchemeIsoPushforward B S hS hF U M).inv.val.app (op O) b =
      (CategoryTheory.toSheafify (Opens.grothendieckTopology (Stacks.AlgebraicGeometry.Space.chartScheme U))
        ((PresheafOfModules.pushforward
          (Stacks.AlgebraicGeometry.Space.chartSchemeRestrictionRingHom B S hS F U)).obj
            (Stacks.SheafOfModules.uliftForPresentation M).val).presheaf).app (op O) (ULift.up b) :=
  ((Stacks.AlgebraicGeometry.sectionsLinearEquivOfIso (Stacks.AlgebraicGeometry.Space.restrictToChartSchemeIsoPushforward B S hS hF U M)
      O).symm_apply_eq.mpr
    (Stacks.AlgebraicGeometry.Space.sectionsLinearEquivOfIso_restrictToChartSchemeIsoPushforward_toSheafify B S hS hF M U O
      (ULift.up b)).symm)

omit [(Stacks.AlgebraicGeometry.Space.openChartFunctor B S hS F U).IsContinuous
    (Opens.grothendieckTopology ↥(Stacks.AlgebraicGeometry.Space.chartScheme U)) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS F)] in
/-- **The identification of the chart restriction of `𝒪` with `𝒪` carries the sheafification
unit of `1` to `1`.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.restrictToChartSchemeUnitIso_hom_toSheafify_one :
    (Stacks.AlgebraicGeometry.Space.restrictToChartSchemeUnitIso B S hS F hF U).hom.val.app (op ⊤)
        ((CategoryTheory.toSheafify (Opens.grothendieckTopology (Stacks.AlgebraicGeometry.Space.chartScheme U))
          ((PresheafOfModules.pushforward (Stacks.AlgebraicGeometry.Space.chartSchemeRestrictionRingHom B S hS F U)).obj
            (Stacks.SheafOfModules.uliftForPresentation (SheafOfModules.unit
              ((Stacks.SheafOfModules.Tensor.ringSheaf
                (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS F hF).O)))).val).presheaf).app
          (op ⊤) (ULift.up (1 : ((Stacks.SheafOfModules.Tensor.ringSheaf
            (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS F hF).O)).obj.obj
              (op ((Stacks.AlgebraicGeometry.Space.openChartFunctor B S hS F U).obj ⊤))))) = (1 : Γ(Stacks.AlgebraicGeometry.Space.chartScheme U, ⊤)) := by
  have : IsIso (Stacks.AlgebraicGeometry.Space.chartSchemeRestrictionRingHom B S hS F U) :=
    inferInstanceAs (IsIso (Functor.whiskerRight
      (Scheme.restrictFunctorΓ (X := Stacks.AlgebraicGeometry.Space.chartScheme U)).inv
      (forget₂ CommRingCat.{u} RingCat.{u})))
  let φ := (PresheafOfModules.pushforward (Stacks.AlgebraicGeometry.Space.chartSchemeRestrictionRingHom B S hS F U)).map
      ((SheafOfModules.forget _).mapIso
        (Stacks.SheafOfModules.uliftForPresentationSelfIso.{u + 1, u, u, u} (SheafOfModules.unit
          ((Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS F hF).O))))).hom ≫
    (Stacks.PresheafOfModules.pushforwardUnitIso (Stacks.AlgebraicGeometry.Space.chartSchemeRestrictionRingHom B S hS F U)).hom
  have hφ : φ.app (op ⊤) (ULift.up (1 : ((Stacks.SheafOfModules.Tensor.ringSheaf
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS F hF).O)).obj.obj
        (op ((Stacks.AlgebraicGeometry.Space.openChartFunctor B S hS F U).obj ⊤)))) =
      (1 : (Stacks.AlgebraicGeometry.Space.chartScheme U).ringCatSheaf.obj.obj (op ⊤)) :=
    map_one
      ((asIso (Stacks.AlgebraicGeometry.Space.chartSchemeRestrictionRingHom B S hS F U)).app (op ⊤)).ringCatIsoToRingEquiv.symm
  refine Eq.trans (?_ : _ = (Stacks.SheafOfModules.EpiMono.counitApp
      (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.chartScheme U).ringCatSheaf)).val.app (op ⊤)
      (((PresheafOfModules.sheafification (𝟙 (Stacks.AlgebraicGeometry.Space.chartScheme U).ringCatSheaf.obj)).map φ).val.app
        (op ⊤) ((CategoryTheory.toSheafify (Opens.grothendieckTopology (Stacks.AlgebraicGeometry.Space.chartScheme U))
          ((PresheafOfModules.pushforward (Stacks.AlgebraicGeometry.Space.chartSchemeRestrictionRingHom B S hS F U)).obj
            (Stacks.SheafOfModules.uliftForPresentation (SheafOfModules.unit
              ((Stacks.SheafOfModules.Tensor.ringSheaf
                (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS F hF).O)))).val).presheaf).app
          (op ⊤) (ULift.up (1 : ((Stacks.SheafOfModules.Tensor.ringSheaf
            (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS F hF).O)).obj.obj
              (op ((Stacks.AlgebraicGeometry.Space.openChartFunctor B S hS F U).obj ⊤))))))) ?_
  · rfl
  refine (congrArg (fun z => (Stacks.SheafOfModules.EpiMono.counitApp
      (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.chartScheme U).ringCatSheaf)).val.app (op ⊤) z)
    ((Stacks.SheafOfModules.SheafificationUnit.sheafification_map_toSheafify φ (op ⊤) _).trans
      (congrArg (fun w => (CategoryTheory.toSheafify (Opens.grothendieckTopology (Stacks.AlgebraicGeometry.Space.chartScheme U))
        (PresheafOfModules.unit (Stacks.AlgebraicGeometry.Space.chartScheme U).ringCatSheaf.obj).presheaf).app (op ⊤) w)
          hφ))).trans ?_
  exact Stacks.SheafOfModules.SheafificationUnit.counitApp_toSheafify
    (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.chartScheme U).ringCatSheaf) (op ⊤) _

end IsoPushforward

section IdChart

attribute [local irreducible] Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence

variable (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
  [HasSheafify (Opens.grothendieckTopology (Stacks.AlgebraicGeometry.Space.chartScheme (Stacks.AlgebraicGeometry.Space.idEtaleChart B S hS U))) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology (Stacks.AlgebraicGeometry.Space.chartScheme (Stacks.AlgebraicGeometry.Space.idEtaleChart B S hS U))).WEqualsLocallyBijective
    AddCommGrpCat.{u}]

/-- A section over the top chart, read as a universe-lifted section over the top open chart of
the identity chart. -/
def _root_.Stacks.AlgebraicGeometry.Space.readingIdChartLift
    (Q : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (yoneda.obj U) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U))
    (z : Q.val.obj (op ((Stacks.AlgebraicGeometry.Space.selfOpensFunctor B S hS U).obj ⊤))) :
    ((PresheafOfModules.pushforward
      (Stacks.AlgebraicGeometry.Space.chartSchemeRestrictionRingHom B S hS (yoneda.obj U) (Stacks.AlgebraicGeometry.Space.idEtaleChart B S hS U))).obj
        (Stacks.SheafOfModules.uliftForPresentation Q).val).presheaf.obj (op ⊤) :=
  ULift.up (Q.val.map (eqToHom (Stacks.AlgebraicGeometry.Space.selfOpensFunctor_obj B S hS U ⊤).symm).op z)

/-- The inverse of the identification of the restriction to the identity chart with the Zariski
restriction, on global sections. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.restrictToChartSchemeIdEtaleChartIso_inv_app_top
    (Q : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (yoneda.obj U) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U))
    (z : Q.val.obj (op ((Stacks.AlgebraicGeometry.Space.selfOpensFunctor B S hS U).obj ⊤))) :
    (Stacks.AlgebraicGeometry.Space.restrictToChartSchemeIdEtaleChartIso B S hS U Q).inv.val.app (op ⊤) z =
      (CategoryTheory.toSheafify (Opens.grothendieckTopology (Stacks.AlgebraicGeometry.Space.chartScheme (Stacks.AlgebraicGeometry.Space.idEtaleChart B S hS U)))
        ((PresheafOfModules.pushforward
          (Stacks.AlgebraicGeometry.Space.chartSchemeRestrictionRingHom B S hS (yoneda.obj U) (Stacks.AlgebraicGeometry.Space.idEtaleChart B S hS U))).obj
            (Stacks.SheafOfModules.uliftForPresentation Q).val).presheaf).app (op ⊤)
        (Stacks.AlgebraicGeometry.Space.readingIdChartLift U Q z) :=
  Stacks.AlgebraicGeometry.Space.restrictToChartSchemeIsoPushforward_inv_app (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U)
    Q (Stacks.AlgebraicGeometry.Space.idEtaleChart B S hS U) ⊤ (Q.val.map (eqToHom (Stacks.AlgebraicGeometry.Space.selfOpensFunctor_obj B S hS U ⊤).symm).op z)

end IdChart

section ZariskiSheafify

variable (X : Scheme.{u})
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]

omit [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- A transport along an equality of presheaves of modules, after Zariski sheafification, on a
sheafification unit. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.eqToHom_zariskiSheafify_toSheafify {P₁ P₂ : PresheafOfModules.{u} X.ringCatSheaf.obj}
    (h : P₁ = P₂) (O : X.Opens) (m₁ : P₁.obj (op O)) (m₂ : P₂.obj (op O)) (hm : HEq m₁ m₂) :
    (eqToHom (congrArg (Stacks.AlgebraicGeometry.Space.zariskiSheafify X) h)).val.app (op O)
        ((CategoryTheory.toSheafify (Opens.grothendieckTopology X) P₁.presheaf).app (op O) m₁) =
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P₂.presheaf).app (op O) m₂ := by
  subst h
  cases hm
  rfl

omit [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- A transport along an equality of sheaves of modules is, on sections, any heterogeneously equal
section. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.eqToHom_val_app_of_heq {M₁ M₂ : SheafOfModules.{u} X.ringCatSheaf} (h : M₁ = M₂)
    (O : X.Opens) (x₁ : M₁.val.obj (op O)) (x₂ : M₂.val.obj (op O)) (hx : HEq x₁ x₂) :
    (eqToHom h).val.app (op O) x₁ = x₂ := by
  subst h
  cases hx
  rfl

omit [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- Sheafification units of heterogeneously equal sections of equal presheaves are
heterogeneously equal. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.toSheafify_heq {P₁ P₂ : PresheafOfModules.{u} X.ringCatSheaf.obj} (h : P₁ = P₂)
    (O : X.Opens) (m₁ : P₁.obj (op O)) (m₂ : P₂.obj (op O)) (hm : HEq m₁ m₂) :
    HEq ((CategoryTheory.toSheafify (Opens.grothendieckTopology X) P₁.presheaf).app (op O) m₁)
      ((CategoryTheory.toSheafify (Opens.grothendieckTopology X) P₂.presheaf).app (op O) m₂) := by
  subst h
  cases hm
  rfl

end ZariskiSheafify


attribute [local irreducible] Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence in
/-- The reading of an isomorphism of modules on `yoneda.obj T`, on global sections, undoes its
inverse at the top chart. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.restrictModule_mapIso_inverse_mapIso_hom_app_top (T : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    {P P' : SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.representedStructureRingSheaf B S hS T)} (φ : P ≅ P')
    (z : P'.val.obj (op (Stacks.AlgebraicGeometry.Space.readingTopChart T))) :
    ((Stacks.AlgebraicGeometry.SmallEtale.restrictModule (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)
        T.left.property).mapIso
      ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS T).inverse.mapIso φ)).hom.app ⊤
        (φ.inv.val.app (op (Stacks.AlgebraicGeometry.Space.readingTopChart T)) z) = z :=
  (Stacks.AlgebraicGeometry.Space.readingTopSectionsAddEquiv_naturality T φ.hom
      (φ.inv.val.app (op (Stacks.AlgebraicGeometry.Space.readingTopChart T)) z)).symm.trans
    (congrArg (fun m : P' ⟶ P' => m.val.app (op (Stacks.AlgebraicGeometry.Space.readingTopChart T)) z) φ.inv_hom_id)


attribute [local irreducible] Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence in
/-- θ, unfolded. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartSectionsReadingEquiv_eq_inv {Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}
    (N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS Y.obj Y.property) (W : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj) (x : N.val.obj
        (op W)) :
    Stacks.AlgebraicGeometry.Space.chartSectionsReadingEquiv N W x =
      (Stacks.AlgebraicGeometry.Space.chartEtaleComparison N W).inv.val.app (op (Stacks.AlgebraicGeometry.Space.readingTopChart (Stacks.AlgebraicGeometry.Space.chartFppfObject B S hS Y W)))
        (Stacks.AlgebraicGeometry.Space.chartEtaleTopSection N W x) :=
  rfl

attribute [local irreducible] Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence in
/-- `restrictModule_mapIso_inverse_mapIso_hom_app_top` for modules on the chart space of a
chart. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.restrictModule_mapIso_inverse_mapIso_hom_app_top_chart {Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}
    (W : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj)
    {P P' : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS Y W).obj (Stacks.AlgebraicGeometry.Space.chartSpace B S hS Y W).property}
    (φ : P ≅ P') (z : P'.val.obj (op (Stacks.AlgebraicGeometry.Space.readingTopChart (Stacks.AlgebraicGeometry.Space.chartFppfObject B S hS Y W)))) :
    ((Stacks.AlgebraicGeometry.SmallEtale.restrictModule (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj (Stacks.AlgebraicGeometry.Space.chartFppfObject B S hS Y W))
        (Stacks.AlgebraicGeometry.Space.chartFppfObject B S hS Y W).left.property).mapIso
      ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS (Stacks.AlgebraicGeometry.Space.chartFppfObject B S hS Y W)).inverse.mapIso
        φ)).hom.app ⊤
        (φ.inv.val.app (op (Stacks.AlgebraicGeometry.Space.readingTopChart (Stacks.AlgebraicGeometry.Space.chartFppfObject B S hS Y W))) z) = z :=
  Stacks.AlgebraicGeometry.Space.restrictModule_mapIso_inverse_mapIso_hom_app_top (Stacks.AlgebraicGeometry.Space.chartFppfObject B S hS Y W) φ z

/-- Four composed isomorphisms of modules on a scheme, the first two together, on a section. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.scheme_modules_iso_trans₂₂_hom_app_eq {X : Scheme.{u}} {M₁ M₂ M₃ M₄ M₅ : X.Modules}
    (e₁ : M₁ ≅ M₂) (e₂ : M₂ ≅ M₃) (e₃ : M₃ ≅ M₄) (e₄ : M₄ ≅ M₅) (U : X.Opens) (y : Γ(M₁, U))
    {y₂ : Γ(M₃, U)} {y₃ : Γ(M₄, U)} {y₄ : Γ(M₅, U)}
    (h₁₂ : (e₁ ≪≫ e₂).hom.app U y = y₂) (h₃ : e₃.hom.val.app (op U) y₂ = y₃)
    (h₄ : e₄.hom.val.app (op U) y₃ = y₄) :
    ((e₁ ≪≫ e₂ ≪≫ e₃) ≪≫ e₄).hom.app U y = y₄ := by
  subst h₁₂ h₃ h₄
  rfl

/-- Two composed isomorphisms of modules on a scheme, on a section, step by step. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.scheme_modules_iso_trans₂_hom_app_eq {X : Scheme.{u}} {M₁ M₂ M₃ : X.Modules}
    (e₁ : M₁ ≅ M₂) (e₂ : M₂ ≅ M₃) (U : X.Opens) (y : Γ(M₁, U))
    {y₁ : Γ(M₂, U)} {y₂ : Γ(M₃, U)}
    (h₁ : e₁.hom.app U y = y₁) (h₂ : e₂.hom.val.app (op U) y₁ = y₂) :
    (e₁ ≪≫ e₂).hom.app U y = y₂ := by
  subst h₁ h₂
  rfl

/-- Three composed isomorphisms of modules on a scheme, on a section, step by step. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.scheme_modules_iso_trans₃_hom_app_eq {X : Scheme.{u}} {M₁ M₂ M₃ M₄ : X.Modules}
    (e₁ : M₁ ≅ M₂) (e₂ : M₂ ≅ M₃) (e₃ : M₃ ≅ M₄) (U : X.Opens) (y : Γ(M₁, U))
    {y₁ : Γ(M₂, U)} {y₂ : Γ(M₃, U)} {y₃ : Γ(M₄, U)}
    (h₁ : e₁.hom.app U y = y₁) (h₂ : e₂.hom.val.app (op U) y₁ = y₂)
    (h₃ : e₃.hom.val.app (op U) y₂ = y₃) :
    (e₁ ≪≫ e₂ ≪≫ e₃).hom.app U y = y₃ := by
  subst h₁ h₂ h₃
  rfl

/-- A morphism of modules on a scheme into `𝒪` which sends a section to `1` sends its multiple by a
function to that function. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.scheme_modules_hom_app_smul_of_eq_one {X : Scheme.{u}} {M : X.Modules}
    (φ : M ⟶ SheafOfModules.unit X.ringCatSheaf) (c : Γ(X, ⊤)) (y : Γ(M, ⊤))
    (hy : φ.app ⊤ y = (1 : Γ(X, ⊤))) : φ.app ⊤ (c • y) = c :=
  (Scheme.Modules.Hom.app_smul φ c y).trans (by rw [hy]; exact mul_one c)

section Unit

variable {Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}

attribute [local irreducible] Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence in
/-- The first two factors of `schemeReadingChartIso`, on the global section of the reading which
comes from a section over the top chart: the sheafification unit of its lift to the identity
chart. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.schemeReadingChartIso_firstTwo_app_etaleTop (N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS Y.obj Y.property)
    (W : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj)
    [HasSheafify (Opens.grothendieckTopology (Stacks.AlgebraicGeometry.Space.chartScheme W)) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology (Stacks.AlgebraicGeometry.Space.chartScheme W)).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (z : ((Stacks.AlgebraicGeometry.Space.etaleModulePullback B S hS (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Y W)
      (Stacks.AlgebraicGeometry.Space.isEtale_chartToSpace B S hS Y W)).obj N).val.obj
        (op (Stacks.AlgebraicGeometry.Space.readingTopChart (Stacks.AlgebraicGeometry.Space.chartFppfObject B S hS Y W)))) :
    (((Stacks.AlgebraicGeometry.SmallEtale.restrictModule (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj (Stacks.AlgebraicGeometry.Space.chartFppfObject B S hS Y W))
        (Stacks.AlgebraicGeometry.Space.chartFppfObject B S hS Y W).left.property).mapIso
      ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS (Stacks.AlgebraicGeometry.Space.chartFppfObject B S hS Y W)).inverse.mapIso
        ((Stacks.AlgebraicGeometry.Space.modulePullbackIsoEtaleModulePullback B S hS (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Y W)
          (Stacks.AlgebraicGeometry.Space.isEtale_chartToSpace B S hS Y W)).app N))) ≪≫
      (Stacks.AlgebraicGeometry.Space.restrictToChartSchemeIdEtaleChartIso B S hS (Stacks.AlgebraicGeometry.Space.chartFppfObject B S hS Y W)
        ((Stacks.AlgebraicGeometry.Space.etaleModulePullback B S hS (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Y W)
          (Stacks.AlgebraicGeometry.Space.isEtale_chartToSpace B S hS Y W)).obj N)).symm).hom.app ⊤
        ((Stacks.AlgebraicGeometry.Space.chartEtaleComparison N W).inv.val.app
          (op (Stacks.AlgebraicGeometry.Space.readingTopChart (Stacks.AlgebraicGeometry.Space.chartFppfObject B S hS Y W))) z) =
      (CategoryTheory.toSheafify (Opens.grothendieckTopology (Stacks.AlgebraicGeometry.Space.chartScheme
          (Stacks.AlgebraicGeometry.Space.idEtaleChart B S hS (Stacks.AlgebraicGeometry.Space.chartFppfObject B S hS Y W))))
        ((PresheafOfModules.pushforward (Stacks.AlgebraicGeometry.Space.chartSchemeRestrictionRingHom B S hS
            (yoneda.obj (Stacks.AlgebraicGeometry.Space.chartFppfObject B S hS Y W))
            (Stacks.AlgebraicGeometry.Space.idEtaleChart B S hS (Stacks.AlgebraicGeometry.Space.chartFppfObject B S hS Y W)))).obj
          (Stacks.SheafOfModules.uliftForPresentation
            ((Stacks.AlgebraicGeometry.Space.etaleModulePullback B S hS (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Y W)
            (Stacks.AlgebraicGeometry.Space.isEtale_chartToSpace B S hS Y W)).obj N)).val).presheaf).app (op ⊤)
        (Stacks.AlgebraicGeometry.Space.readingIdChartLift (Stacks.AlgebraicGeometry.Space.chartFppfObject B S hS Y W) ((Stacks.AlgebraicGeometry.Space.etaleModulePullback B S hS
          (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Y W) (Stacks.AlgebraicGeometry.Space.isEtale_chartToSpace B S hS Y W)).obj N) z) := by
  refine Stacks.AlgebraicGeometry.Space.scheme_modules_iso_trans₂_hom_app_eq _ _ ⊤ _ (y₁ := ?y₁) ?h₁ ?h₂
  case h₁ =>
    exact Stacks.AlgebraicGeometry.Space.restrictModule_mapIso_inverse_mapIso_hom_app_top_chart W
      ((Stacks.AlgebraicGeometry.Space.modulePullbackIsoEtaleModulePullback B S hS (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Y W)
        (Stacks.AlgebraicGeometry.Space.isEtale_chartToSpace B S hS Y W)).app N) z
  case h₂ =>
    exact Stacks.AlgebraicGeometry.Space.restrictToChartSchemeIdEtaleChartIso_inv_app_top (Stacks.AlgebraicGeometry.Space.chartFppfObject B S hS Y W)
      ((Stacks.AlgebraicGeometry.Space.etaleModulePullback B S hS (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Y W)
        (Stacks.AlgebraicGeometry.Space.isEtale_chartToSpace B S hS Y W)).obj N) z

/-- The unit section over the top chart, restricted to the top open chart. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.etale_unit_top_one (W : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj) :
    ((Stacks.AlgebraicGeometry.Space.etaleModulePullback B S hS (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Y W)
        (Stacks.AlgebraicGeometry.Space.isEtale_chartToSpace B S hS Y W)).obj (SheafOfModules.unit
          ((Stacks.SheafOfModules.Tensor.ringSheaf
            (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS Y.obj Y.property).O)))).val.map
        (eqToHom (Stacks.AlgebraicGeometry.Space.selfOpensFunctor_obj B S hS (Stacks.AlgebraicGeometry.Space.chartFppfObject B S hS Y W) ⊤).symm).op
        (Stacks.AlgebraicGeometry.Space.chartEtaleTopSection _ W (1 : (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Y).obj.obj (op W))) =
      (1 : ((Stacks.SheafOfModules.Tensor.ringSheaf
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS Y.obj Y.property).O)).obj.obj
        (op ((Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Y W)
          (Stacks.AlgebraicGeometry.Space.isEtale_chartToSpace B S hS Y W)).obj
          ((Stacks.AlgebraicGeometry.Space.openChartFunctor B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS Y W).obj
            (Stacks.AlgebraicGeometry.Space.idEtaleChart B S hS (Stacks.AlgebraicGeometry.Space.chartFppfObject B S hS Y W))).obj ⊤)))) :=
  (congrArg (fun z => ((Stacks.AlgebraicGeometry.Space.etaleModulePullback B S hS (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Y W)
        (Stacks.AlgebraicGeometry.Space.isEtale_chartToSpace B S hS Y W)).obj (SheafOfModules.unit
          ((Stacks.SheafOfModules.Tensor.ringSheaf
            (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS Y.obj Y.property).O)))).val.map
        (eqToHom (Stacks.AlgebraicGeometry.Space.selfOpensFunctor_obj B S hS (Stacks.AlgebraicGeometry.Space.chartFppfObject B S hS Y W) ⊤).symm).op z)
      (Stacks.SheafOfModules.SheafificationUnit.unit_val_map_one
        (Stacks.AlgebraicGeometry.Space.readingTopChartPostcomp W).op)).trans
    (Stacks.SheafOfModules.SheafificationUnit.unit_val_map_one _)

/-- The presheaf of the restriction of the étale pullback to the identity chart of the chart space
is the presheaf of the restriction to the chart. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartZariskiPresheaf_etale_eq (N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS Y.obj Y.property)
    (W : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj) :
    (PresheafOfModules.pushforward (Stacks.AlgebraicGeometry.Space.chartSchemeRestrictionRingHom B S hS
        (yoneda.obj (Stacks.AlgebraicGeometry.Space.chartFppfObject B S hS Y W))
        (Stacks.AlgebraicGeometry.Space.idEtaleChart B S hS (Stacks.AlgebraicGeometry.Space.chartFppfObject B S hS Y W)))).obj
      (Stacks.SheafOfModules.uliftForPresentation.{u + 1, u, u, u, u}
        ((Stacks.AlgebraicGeometry.Space.etaleModulePullback B S hS (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Y W)
        (Stacks.AlgebraicGeometry.Space.isEtale_chartToSpace B S hS Y W)).obj N)).val =
    (PresheafOfModules.pushforward (Stacks.AlgebraicGeometry.Space.chartSchemeRestrictionRingHom B S hS Y.obj W)).obj
      (Stacks.SheafOfModules.uliftForPresentation.{u + 1, u, u, u, u} N).val :=
  Stacks.AlgebraicGeometry.Space.chartZariskiPresheafOf_etalePresheafPullback B S hS Y W
    (Stacks.SheafOfModules.uliftForPresentation.{u + 1, u, u, u, u} N).val

/-- Lifted unit sections over equal charts are heterogeneously equal. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.ulift_one_heq {A A' : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj} (h : A = A') :
    HEq (ULift.up.{u} (1 : ((Stacks.SheafOfModules.Tensor.ringSheaf
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS Y.obj Y.property).O)).obj.obj (op A)))
      (ULift.up.{u} (1 : ((Stacks.SheafOfModules.Tensor.ringSheaf
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS Y.obj Y.property).O)).obj.obj (op A'))) := by
  subst h
  rfl

/-- The top Zariski open of the identity chart of the chart space, pushed to `Y`, is the top
Zariski open of the chart. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.smallEtalePostcomp_obj_openChartFunctor_idEtaleChart_top (W : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj) :
    (Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Y W) (Stacks.AlgebraicGeometry.Space.isEtale_chartToSpace B S hS Y W)).obj
      ((Stacks.AlgebraicGeometry.Space.openChartFunctor B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS Y W).obj
        (Stacks.AlgebraicGeometry.Space.idEtaleChart B S hS (Stacks.AlgebraicGeometry.Space.chartFppfObject B S hS Y W))).obj ⊤) =
      (Stacks.AlgebraicGeometry.Space.openChartFunctor B S hS Y.obj W).obj ⊤ :=
  Functor.congr_obj (Stacks.AlgebraicGeometry.Space.openChartFunctor_idEtaleChart_comp_smallEtalePostcomp B S hS Y W) ⊤

attribute [local irreducible] Stacks.AlgebraicGeometry.Space.openChart Stacks.AlgebraicGeometry.Space.openSub
  Stacks.AlgebraicGeometry.Space.idEtaleChart in
/-- The lift of the unit section is heterogeneously the lifted unit section. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.readingIdChartLift_one_heq (W : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj) :
    HEq (Stacks.AlgebraicGeometry.Space.readingIdChartLift (Stacks.AlgebraicGeometry.Space.chartFppfObject B S hS Y W) ((Stacks.AlgebraicGeometry.Space.etaleModulePullback B S hS
        (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Y W) (Stacks.AlgebraicGeometry.Space.isEtale_chartToSpace B S hS Y W)).obj
          (SheafOfModules.unit ((Stacks.SheafOfModules.Tensor.ringSheaf
            (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS Y.obj Y.property).O))))
        (Stacks.AlgebraicGeometry.Space.chartEtaleTopSection _ W (1 : (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Y).obj.obj (op W))))
      (ULift.up.{u} (1 : ((Stacks.SheafOfModules.Tensor.ringSheaf
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS Y.obj Y.property).O)).obj.obj
          (op ((Stacks.AlgebraicGeometry.Space.openChartFunctor B S hS Y.obj W).obj ⊤)))) :=
  (heq_of_eq (congrArg ULift.up (Stacks.AlgebraicGeometry.Space.etale_unit_top_one W))).trans
    (Stacks.AlgebraicGeometry.Space.ulift_one_heq (Stacks.AlgebraicGeometry.Space.smallEtalePostcomp_obj_openChartFunctor_idEtaleChart_top W))

/-- The transport along `restrictToChartScheme_eq_atIdEtaleChart`, for `𝒪`, carries the
sheafification unit of the lifted unit section over the identity chart to the sheafification unit
of the lifted unit section over the chart. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.eqToHom_restrictToChartScheme_eq_atIdEtaleChart_unit_toSheafify (W : Stacks.AlgebraicGeometry.Space.SmallEtale B S
    hS Y.obj)
    [HasSheafify (Opens.grothendieckTopology (Stacks.AlgebraicGeometry.Space.chartScheme W)) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology (Stacks.AlgebraicGeometry.Space.chartScheme W)).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    (eqToHom (Stacks.AlgebraicGeometry.Space.restrictToChartScheme_eq_atIdEtaleChart B S hS Y W (SheafOfModules.unit
        ((Stacks.SheafOfModules.Tensor.ringSheaf
          (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS Y.obj Y.property).O)))).symm).val.app
        (op ⊤)
      ((CategoryTheory.toSheafify (Opens.grothendieckTopology (Stacks.AlgebraicGeometry.Space.chartScheme
          (Stacks.AlgebraicGeometry.Space.idEtaleChart B S hS (Stacks.AlgebraicGeometry.Space.chartFppfObject B S hS Y W))))
        ((PresheafOfModules.pushforward (Stacks.AlgebraicGeometry.Space.chartSchemeRestrictionRingHom B S hS
            (yoneda.obj (Stacks.AlgebraicGeometry.Space.chartFppfObject B S hS Y W))
            (Stacks.AlgebraicGeometry.Space.idEtaleChart B S hS (Stacks.AlgebraicGeometry.Space.chartFppfObject B S hS Y W)))).obj
          (Stacks.SheafOfModules.uliftForPresentation
            ((Stacks.AlgebraicGeometry.Space.etaleModulePullback B S hS (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Y W)
            (Stacks.AlgebraicGeometry.Space.isEtale_chartToSpace B S hS Y W)).obj (SheafOfModules.unit
              ((Stacks.SheafOfModules.Tensor.ringSheaf
                (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS Y.obj Y.property).O))))).val).presheaf).app
        (op ⊤)
        (Stacks.AlgebraicGeometry.Space.readingIdChartLift (Stacks.AlgebraicGeometry.Space.chartFppfObject B S hS Y W) ((Stacks.AlgebraicGeometry.Space.etaleModulePullback B S hS
          (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Y W) (Stacks.AlgebraicGeometry.Space.isEtale_chartToSpace B S hS Y W)).obj (SheafOfModules.unit
            ((Stacks.SheafOfModules.Tensor.ringSheaf
                (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS Y.obj Y.property).O))))
          (Stacks.AlgebraicGeometry.Space.chartEtaleTopSection _ W (1 : (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Y).obj.obj (op W))))) =
      (CategoryTheory.toSheafify (Opens.grothendieckTopology (Stacks.AlgebraicGeometry.Space.chartScheme W))
        ((PresheafOfModules.pushforward (Stacks.AlgebraicGeometry.Space.chartSchemeRestrictionRingHom B S hS Y.obj W)).obj
          (Stacks.SheafOfModules.uliftForPresentation (SheafOfModules.unit
            ((Stacks.SheafOfModules.Tensor.ringSheaf
              (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS Y.obj Y.property).O)))).val).presheaf).app
        (op ⊤) (ULift.up (1 : ((Stacks.SheafOfModules.Tensor.ringSheaf
          (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS Y.obj Y.property).O)).obj.obj
            (op ((Stacks.AlgebraicGeometry.Space.openChartFunctor B S hS Y.obj W).obj ⊤)))) :=
  Stacks.AlgebraicGeometry.Space.eqToHom_val_app_of_heq (Stacks.AlgebraicGeometry.Space.chartScheme W)
    (Stacks.AlgebraicGeometry.Space.restrictToChartScheme_eq_atIdEtaleChart B S hS Y W _).symm ⊤ _ _
    (Stacks.AlgebraicGeometry.Space.toSheafify_heq (Stacks.AlgebraicGeometry.Space.chartScheme W) (Stacks.AlgebraicGeometry.Space.chartZariskiPresheaf_etale_eq _ W) ⊤ _ _
      (Stacks.AlgebraicGeometry.Space.readingIdChartLift_one_heq W))

attribute [local irreducible] Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence in
/-- `chartSectionsReadingEquiv_unit_one`, at the unfolded θ. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.schemeReadingChartIso_unitIso_etaleTop_one (W : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj) :
    (Stacks.AlgebraicGeometry.Space.schemeReadingChartIso (SheafOfModules.unit ((Stacks.SheafOfModules.Tensor.ringSheaf
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS Y.obj Y.property).O))) W ≪≫
      Stacks.AlgebraicGeometry.Space.restrictToChartSchemeUnitIso B S hS Y.obj Y.property W).hom.app ⊤
        ((Stacks.AlgebraicGeometry.Space.chartEtaleComparison _ W).inv.val.app (op (Stacks.AlgebraicGeometry.Space.readingTopChart (Stacks.AlgebraicGeometry.Space.chartFppfObject B S hS Y W)))
          (Stacks.AlgebraicGeometry.Space.chartEtaleTopSection _ W (1 : (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Y).obj.obj (op W)))) =
      (1 : Γ(Stacks.AlgebraicGeometry.Space.chartScheme W, ⊤)) := by
  let : HasSheafify (Opens.grothendieckTopology (Stacks.AlgebraicGeometry.Space.chartScheme W)) AddCommGrpCat.{u} :=
    hasSheafifyEssentiallySmallSite _ _
  let : (Opens.grothendieckTopology (Stacks.AlgebraicGeometry.Space.chartScheme W)).WEqualsLocallyBijective AddCommGrpCat.{u} :=
    GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall _
  refine Stacks.AlgebraicGeometry.Space.scheme_modules_iso_trans₂₂_hom_app_eq _ _ _ _ ⊤ _ (y₂ := ?y₂) (y₃ := ?y₃) ?h₁₂ ?h₃ ?h₄
  case h₁₂ => exact Stacks.AlgebraicGeometry.Space.schemeReadingChartIso_firstTwo_app_etaleTop _ W _
  case h₄ =>
    exact Stacks.AlgebraicGeometry.Space.restrictToChartSchemeUnitIso_hom_toSheafify_one (B := B) (S := S) (hS := hS) (F := Y.obj)
      (hF := Y.property) (U := W)
  case h₃ =>
    exact Stacks.AlgebraicGeometry.Space.eqToHom_restrictToChartScheme_eq_atIdEtaleChart_unit_toSheafify W

attribute [local irreducible] Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence in
/-- **θ carries the unit to the unit**: the reading of the unit section of `𝒪` on a chart,
under the identification of the reading of `𝒪` with `𝒪`, is `1`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartSectionsReadingEquiv_unit_one (W : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj)
    (o : (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Y).obj.obj (op W)) (ho : o = 1) :
    (Stacks.AlgebraicGeometry.Space.schemeReadingChartIso (SheafOfModules.unit ((Stacks.SheafOfModules.Tensor.ringSheaf
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS Y.obj Y.property).O))) W ≪≫
      Stacks.AlgebraicGeometry.Space.restrictToChartSchemeUnitIso B S hS Y.obj Y.property W).hom.app ⊤
        (Stacks.AlgebraicGeometry.Space.chartSectionsReadingEquiv (SheafOfModules.unit ((Stacks.SheafOfModules.Tensor.ringSheaf
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS Y.obj Y.property).O))) W o) = (1 : Γ(Stacks.AlgebraicGeometry.Space.chartScheme W, ⊤)) := by
  subst ho
  exact (congrArg _ (Stacks.AlgebraicGeometry.Space.chartSectionsReadingEquiv_eq_inv _ W _)).trans
    (Stacks.AlgebraicGeometry.Space.schemeReadingChartIso_unitIso_etaleTop_one W)

/-- θ on `𝒪`, on a function times the unit section, read through the identification of the
reading of `𝒪` with `𝒪`, is that function. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartSectionsReadingEquiv_unit_smul (W : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj)
    (c : Γ(Stacks.AlgebraicGeometry.Space.chartScheme W, ⊤)) (o : (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Y).obj.obj (op W)) (ho : o = 1) :
    (Stacks.AlgebraicGeometry.Space.schemeReadingChartIso (SheafOfModules.unit ((Stacks.SheafOfModules.Tensor.ringSheaf
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS Y.obj Y.property).O))) W ≪≫
      Stacks.AlgebraicGeometry.Space.restrictToChartSchemeUnitIso B S hS Y.obj Y.property W).hom.app ⊤
        (Stacks.AlgebraicGeometry.Space.chartSectionsReadingEquiv (SheafOfModules.unit ((Stacks.SheafOfModules.Tensor.ringSheaf
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS Y.obj Y.property).O))) W
      (HSMul.hSMul (α := Γ(Stacks.AlgebraicGeometry.Space.chartScheme W, ⊤))
        (β := (SheafOfModules.unit ((Stacks.SheafOfModules.Tensor.ringSheaf
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS Y.obj Y.property).O))).val.obj (op W)) c o)) = c := by
  refine (congrArg _ (Stacks.AlgebraicGeometry.Space.chartSectionsReadingEquiv_smul (SheafOfModules.unit _) W c _)).trans ?_
  have h := Stacks.AlgebraicGeometry.Space.scheme_modules_hom_app_smul_of_eq_one
    (X := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS Y.obj).obj W)) _ c _
    (Stacks.AlgebraicGeometry.Space.chartSectionsReadingEquiv_unit_one W o ho)
  with_reducible exact h

/-- **θ on `𝒪` is the identity**: every function on a chart, read through θ and the
identification of the reading of `𝒪` with `𝒪`, is itself. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartSectionsReadingEquiv_unit_apply (W : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj)
    (r : (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Y).obj.obj (op W)) :
    (Stacks.AlgebraicGeometry.Space.schemeReadingChartIso (SheafOfModules.unit ((Stacks.SheafOfModules.Tensor.ringSheaf
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS Y.obj Y.property).O))) W ≪≫
      Stacks.AlgebraicGeometry.Space.restrictToChartSchemeUnitIso B S hS Y.obj Y.property W).hom.app ⊤
        (Stacks.AlgebraicGeometry.Space.chartSectionsReadingEquiv (SheafOfModules.unit ((Stacks.SheafOfModules.Tensor.ringSheaf
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS Y.obj Y.property).O))) W r) = r := by
  have h : r = HSMul.hSMul (α := Γ(Stacks.AlgebraicGeometry.Space.chartScheme W, ⊤)) (β := (SheafOfModules.unit
      ((Stacks.SheafOfModules.Tensor.ringSheaf
          (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS Y.obj Y.property).O))).val.obj
        (op W)) r (1 : (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Y).obj.obj (op W)) := (mul_one r).symm
  exact (congrArg _ (congrArg (Stacks.AlgebraicGeometry.Space.chartSectionsReadingEquiv _ W) h)).trans
    (Stacks.AlgebraicGeometry.Space.chartSectionsReadingEquiv_unit_smul W r 1 rfl)

end Unit

end AlgebraicGeometry.Space

end
