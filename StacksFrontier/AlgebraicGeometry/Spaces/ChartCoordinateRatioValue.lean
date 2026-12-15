module

public import StacksFrontier.AlgebraicGeometry.Spaces.ProjectiveCompletionChartCoordinateValue

/-!
# The coordinates of a chart of an inverse image as values of a ratio, in general

Let `ι : U ⟶ P`, `π : P ⟶ X` be morphisms of algebraic spaces, `τ : π^*𝓕 ⟶ 𝓛`, and
`q : (π ∘ ι)^*ℰ ⟶ 𝒪_U` the ratio of `ι^*(π^*σ_E ≫ τ)` and `ι^*(π^*σ_O ≫ τ)` for `σ_E : ℰ ⟶ 𝓕` and
`σ_O : 𝒪_X ⟶ 𝓕`. For a chart diagram `U_c ⟶ V` over `π ∘ ι`, if the inverse images to `U_c` of the
`π^*σ ≫ τ` read on the scheme of `U_c` as `g^*σ_V` followed by the pulled-back tautological
quotient along a morphism `f : U_c ⟶ 𝐏(𝓕|_V)` over `g : U_c ⟶ V`, with a common identification of
the targets, then the value of `q` on the inverse image of a section `x` of `ℰ` over `V` is the
value on `g^*x` of the coordinate morphism `c_f` of `f` for a split datum of `𝓕|_V`
(`Stacks.RelativeProj.UnitSplitting.splitCoordMap`). This is the core of Stacks 0ERW (proof),
stated over arbitrary data so that the projective completion instantiates it syntactically.

The unit compatibility of `AlgebraicGeometry.Space.chartSectionsReadingEquiv` at `V` and at `U_c`
is taken as hypotheses `hbV`, `hbU`.

## Implementation notes

The sections of an inverse image of modules over the top chart of a represented object are, by
definition, the global sections of its reading, but checking that by unfolding is expensive: the
sections of an inverse image are those of a sealed sheafification. As in
`StacksFrontier.AlgebraicGeometry.Spaces.ChartSectionsSchemeReading`, such sections are carried to
the global sections of the reading only through `AlgebraicGeometry.Space.readingTopSectionsAddEquiv`
and its characterisations, which make that identification once, for a variable module. The proofs
pass the spelling of the chart with source the represented object
(`AlgebraicGeometry.Space.representedAlgebraicSpace`) explicitly to the lemmas about inverse
images, so that it is never compared with the spelling with source
`AlgebraicGeometry.Space.chartSpace` inside an inverse image, which would unfold the inverse
image.

The two lemmas that apply `AlgebraicGeometry.Space.schemeReadingModulePullbackIso` to values of
`AlgebraicGeometry.Space.chartSectionsReadingEquiv` make
`AlgebraicGeometry.Space.representedSmallEtaleEquivalence` locally irreducible. The open `⊤` of
the global sections `Γ(-, ⊤)` in the type of `chartSectionsReadingEquiv` is an open of the
underlying space, and that of `AlgebraicGeometry.Scheme.Modules.Hom.app` is a `Scheme.Opens`; at
a reading of an inverse image, matching the two otherwise unfolds the reading through that
equivalence.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local implicit_reducible] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite

/-- Two morphisms to `𝒪_T` agree if `ζ.hom ≫ γ' = 𝟙` for an isomorphism `ζ : 𝒪_T ≅ P` and `γ`
sends the image `p` of `1` to `1`. -/
theorem _root_.Stacks.RelativeProj.eq_of_app_top_eq_one_of_iso {T : Scheme.{u}} {P : T.Modules}
    (ζ : Stacks.AlgebraicGeometry.Scheme.unitModule T ≅ P) (γ γ' : P ⟶ Stacks.AlgebraicGeometry.Scheme.unitModule T) (p : Γ(P, ⊤))
    (hp : ζ.hom.app ⊤ (1 : Γ(T, ⊤)) = p) (hγ' : ζ.hom ≫ γ' = 𝟙 _)
    (h : γ.app ⊤ p = (1 : Γ(T, ⊤))) : γ = γ' := by
  subst hp
  refine Stacks.RelativeProj.eq_of_iso_hom_comp_app_top_one ζ γ γ' ?_
  refine h.trans ?_
  rw [hγ']
  rfl

/-- `Stacks.RelativeProj.eq_of_app_top_eq_one_of_iso` with the value of `γ` given as `o` and
`o = 1` separately. -/
theorem _root_.Stacks.RelativeProj.eq_of_app_top_eq_of_eq_one_of_iso {T : Scheme.{u}}
    {P : T.Modules} (ζ : Stacks.AlgebraicGeometry.Scheme.unitModule T ≅ P) (γ γ' : P ⟶ Stacks.AlgebraicGeometry.Scheme.unitModule T)
    (p : Γ(P, ⊤)) (o : Γ(Stacks.AlgebraicGeometry.Scheme.unitModule T, ⊤))
    (hp : ζ.hom.app ⊤ (1 : Γ(T, ⊤)) = p) (hγ' : ζ.hom ≫ γ' = 𝟙 _) (h : γ.app ⊤ p = o)
    (ho : o = (1 : Γ(T, ⊤))) : γ = γ' :=
  Stacks.RelativeProj.eq_of_app_top_eq_one_of_iso ζ γ γ' p hp hγ' (h.trans ho)

/-- For `UV : R ≅ 𝒪_Y`, the isomorphism `𝒪_T ≅ g^*𝒪_Y ≅ g^*R` followed by `g^*UV.hom` and
`g^*𝒪_Y ≅ 𝒪_T` is the identity of `𝒪_T`. -/
theorem _root_.Stacks.RelativeProj.pullbackUnitIso_symm_trans_mapIso_hom_comp {T Y : Scheme.{u}}
    (g : T ⟶ Y) {R : Y.Modules} (UV : R ≅ Stacks.AlgebraicGeometry.Scheme.unitModule Y) :
    ((Stacks.AlgebraicGeometry.Scheme.Modules.pullbackUnitIso g).symm ≪≫ (Scheme.Modules.pullback g).mapIso UV.symm).hom ≫
      (Scheme.Modules.pullback g).map UV.hom ≫ (Stacks.AlgebraicGeometry.Scheme.Modules.pullbackUnitIso g).hom = 𝟙 _ := by
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  rw [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp,
    Iso.inv_hom_id]

/-- For `UV : R ≅ 𝒪_Y` with `UV.inv` sending `1` to `r`, the isomorphism `𝒪_T ≅ g^*𝒪_Y ≅ g^*R`
sends `1` to the pullback `g^*r` of `r`. -/
theorem _root_.Stacks.RelativeProj.pullbackUnitIso_symm_trans_mapIso_hom_app_one {T Y : Scheme.{u}}
    (g : T ⟶ Y) {R : Y.Modules} (UV : R ≅ Stacks.AlgebraicGeometry.Scheme.unitModule Y) (r : Γ(R, ⊤))
    (hr : UV.inv.app ⊤ (1 : Γ(Y, ⊤)) = r) :
    ((Stacks.AlgebraicGeometry.Scheme.Modules.pullbackUnitIso g).symm ≪≫ (Scheme.Modules.pullback g).mapIso UV.symm).hom.app
        ⊤ (1 : Γ(T, ⊤)) = Stacks.AlgebraicGeometry.pullbackSectionHom g R ⊤ ⊤ le_top r :=
  (Stacks.RelativeProj.pullbackUnitIso_inv_comp_map_app_top_one g UV.inv).trans
    (congrArg (fun z => Stacks.AlgebraicGeometry.pullbackSectionHom g R ⊤ ⊤ le_top z) hr)

/-- A section of `𝒪_Y` over an étale chart equal to `1`, as a function on the scheme of the
chart. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.eq_chartScheme_one_of_eq_one {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} {W : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj}
    {a : (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Y)).val.obj (op W)}
    (h : a = (1 : (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Y).obj.obj (op W))) :
    @Eq Γ(Stacks.AlgebraicGeometry.Scheme.unitModule (Stacks.AlgebraicGeometry.Space.chartScheme W), ⊤) a (1 : Γ(Stacks.AlgebraicGeometry.Space.chartScheme W, ⊤)) :=
  h

/-- An equation of functions on the scheme of an étale chart, read as an equation of sections of
`𝒪_Y` over the chart. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.eq_etale_of_eq_chartScheme {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} {W : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj}
    {a b : Γ(Stacks.AlgebraicGeometry.Scheme.unitModule ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj
      ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS Y.obj).obj W)), ⊤)} (h : a = b) :
    @Eq ((SheafOfModules.unit (Stacks.SheafOfModules.Tensor.ringSheaf
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS Y.obj Y.property).O)).val.obj (op W)) a b :=
  h

section RepresentedSpelling

/-! ### `θ` on chart sections of inverse images, in the spelling of the represented chart

The composite `U_c ⟶ U ⟶ X` has two spellings, with source `chartSpace U U_c` or with source
`representedAlgebraicSpace (chartFppfObject U U_c)`; the readings along a composite use the
second. These are the statements of
`AlgebraicGeometry.Space.chartSectionsReadingEquiv_modulePullbackChartSection` and
`AlgebraicGeometry.Space.modulePullbackChartSection_value_eq_reading` in the second spelling. -/

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {Y Z : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (f : Y ⟶ Z) (N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS Z.obj Z.property)
  (hN : (Stacks.SheafOfModules.IsQuasicoherentOnSite N)) (d : Stacks.AlgebraicGeometry.Space.ChartDiagram B S hS Y.obj Z.obj f.hom)
  (w : Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS d.g ≫ Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Z d.V =
    @CategoryStruct.comp _ _
      (Stacks.AlgebraicGeometry.Space.representedAlgebraicSpace B S hS ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS Y.obj).obj d.U)) Y Z
      (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Y d.U) f)

omit d in
/-- **θ is natural in the module**, with the reading of the morphism spelled with source the
represented chart (`AlgebraicGeometry.Space.chartSectionsReadingEquiv_naturality`). -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartSectionsReadingEquiv_naturality_rep {N₁ N₂ : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS Y.obj Y.property}
    (φ : N₁ ⟶ N₂) (W : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj) (x : N₁.val.obj (op W)) :
    Stacks.AlgebraicGeometry.Space.chartSectionsReadingEquiv N₂ W (φ.val.app (op W) x) =
      (Stacks.AlgebraicGeometry.Space.schemeReadingMap (T := (Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS Y.obj).obj W)
        (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Y W) φ).app ⊤ (Stacks.AlgebraicGeometry.Space.chartSectionsReadingEquiv N₁ W x) :=
  Stacks.AlgebraicGeometry.Space.chartSectionsReadingEquiv_naturality φ W x

attribute [local irreducible] Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence in
/-- The reading of the inverse image along `f` of a section `x` of `N` over `V`, transported by
`schemeReadingModulePullbackIso`, is the inverse image of `x` along the composite `U_c ⟶ Y ⟶ Z`
with source the represented chart, read as a global section of the reading through
`AlgebraicGeometry.Space.readingTopSectionsAddEquiv`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.schemeReadingModulePullbackIso_hom_chartSectionsReadingEquiv_rep
    (x : N.val.obj (op d.V)) :
    (Stacks.AlgebraicGeometry.Space.schemeReadingModulePullbackIso f N (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Y d.U)).hom.app ⊤
        (Stacks.AlgebraicGeometry.Space.chartSectionsReadingEquiv ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS f).obj N) d.U
          (Stacks.AlgebraicGeometry.Space.modulePullbackChartSection B S hS f N d x)) =
      Stacks.AlgebraicGeometry.Space.readingTopSectionsAddEquiv ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS Y.obj).obj d.U)
        ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS
          (CategoryStruct.comp
            (X := Stacks.AlgebraicGeometry.Space.representedAlgebraicSpace B S hS ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS Y.obj).obj d.U))
            (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Y d.U) f)).obj N)
        (Stacks.AlgebraicGeometry.Space.modulePullbackChartSection B S hS
          (CategoryStruct.comp
            (X := Stacks.AlgebraicGeometry.Space.representedAlgebraicSpace B S hS ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS Y.obj).obj d.U))
            (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Y d.U) f) N
          (Stacks.AlgebraicGeometry.Space.ChartDiagram.comp B S hS (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Y d.U) f
            (Stacks.AlgebraicGeometry.Space.readingTopChartMap ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS Y.obj).obj d.U) ≫ 𝟙 _) d.g
            (Stacks.AlgebraicGeometry.Space.readingChartDiagram_comm d.U (𝟙 _) (Stacks.AlgebraicGeometry.Space.chartToSpace_hom_eq d.U)) d.comm) x) :=
  (congrArg (fun z => (Stacks.AlgebraicGeometry.Space.schemeReadingModulePullbackIso f N (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Y d.U)).hom.app ⊤ z)
      ((Stacks.AlgebraicGeometry.Space.chartSectionsReadingEquiv_apply ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS f).obj N) d.U
        (Stacks.AlgebraicGeometry.Space.modulePullbackChartSection B S hS f N d x)).trans
        (Stacks.AlgebraicGeometry.Space.chartReadingSection_eq ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS f).obj N) d.U (𝟙 _)
          (Stacks.AlgebraicGeometry.Space.chartToSpace_hom_eq d.U) (Stacks.AlgebraicGeometry.Space.modulePullbackChartSection B S hS f N d x)))).trans
    ((Stacks.AlgebraicGeometry.Space.readingTopSectionsAddEquiv_naturality ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS Y.obj).obj d.U)
        (Stacks.AlgebraicGeometry.Space.QuasiCoherentDescent.pullbackComparison B S hS
          (T := Stacks.AlgebraicGeometry.Space.representedAlgebraicSpace B S hS ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS Y.obj).obj d.U))
          (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Y d.U) f _ rfl N).inv _).symm.trans
      (congrArg (Stacks.AlgebraicGeometry.Space.readingTopSectionsAddEquiv ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS Y.obj).obj d.U) _)
        (Stacks.AlgebraicGeometry.Space.modulePullbackCompIso_hom_modulePullbackChartSection
          (X := Stacks.AlgebraicGeometry.Space.representedAlgebraicSpace B S hS ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS Y.obj).obj d.U))
          (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Y d.U) f _ d.g
          (Stacks.AlgebraicGeometry.Space.readingChartDiagram_comm d.U (𝟙 _) (Stacks.AlgebraicGeometry.Space.chartToSpace_hom_eq d.U)) d.comm N x)))

include w in
attribute [local irreducible] Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence in
/-- `AlgebraicGeometry.Space.chartSectionsReadingEquiv_modulePullbackChartSection`, with the
composite `U_c ⟶ U ⟶ X` spelled with source the represented chart. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartSectionsReadingEquiv_modulePullbackChartSection_rep (x : N.val.obj (op d.V)) :
    Stacks.AlgebraicGeometry.Space.chartSectionsReadingEquiv ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS f).obj N) d.U
        (Stacks.AlgebraicGeometry.Space.modulePullbackChartSection B S hS f N d x) =
      (Stacks.AlgebraicGeometry.Space.schemeReadingModulePullbackIso f N (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Y d.U)).inv.app ⊤
        ((Stacks.AlgebraicGeometry.Space.schemeReadingPullbackIso N hN d.g w).hom.app ⊤
          (Stacks.AlgebraicGeometry.pullbackSectionHom
            (Stacks.AlgebraicGeometry.SmallEtale.schemeHom (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) d.g.left)
            (Stacks.AlgebraicGeometry.Space.schemeReading N (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Z d.V)) ⊤ ⊤ le_top
            (Stacks.AlgebraicGeometry.Space.chartSectionsReadingEquiv N d.V x))) := by
  have hψ' : (@CategoryStruct.comp _ _ (Stacks.AlgebraicGeometry.Space.representedAlgebraicSpace B S hS
      ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS Y.obj).obj d.U)) Y Z (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Y d.U) f).hom =
        yoneda.map (d.g ≫ 𝟙 _) ≫ d.V.obj.hom := by
    rw [Category.comp_id]
    exact d.comm
  exact (Stacks.AlgebraicGeometry.Space.scheme_modules_iso_inv_hom_app
      (Stacks.AlgebraicGeometry.Space.schemeReadingModulePullbackIso f N (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Y d.U)) ⊤ _).symm.trans
    (congrArg (fun z => (Stacks.AlgebraicGeometry.Space.schemeReadingModulePullbackIso f N
      (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Y d.U)).inv.app ⊤ z)
      ((Stacks.AlgebraicGeometry.Space.schemeReadingModulePullbackIso_hom_chartSectionsReadingEquiv_rep f N d x).trans
        ((congrArg (Stacks.AlgebraicGeometry.Space.readingTopSectionsAddEquiv ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS Y.obj).obj d.U) _)
          (Stacks.AlgebraicGeometry.Space.modulePullbackChartSection_mk_congr_vertical
            (@CategoryStruct.comp _ _
              (Stacks.AlgebraicGeometry.Space.representedAlgebraicSpace B S hS ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS Y.obj).obj d.U))
              Y Z (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Y d.U) f) N _
            (Stacks.AlgebraicGeometry.Space.readingChartDiagram_comm d.V (d.g ≫ 𝟙 _) hψ')
            ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
              ((Category.id_comp _).trans (Category.comp_id _).symm))) x)).trans
          ((Stacks.AlgebraicGeometry.Space.chartReadingSection_eq N d.V (d.g ≫ 𝟙 _) hψ' x).symm.trans
            ((Stacks.AlgebraicGeometry.Space.chartReadingSection_comp N hN d.V d.g (𝟙 _) (Stacks.AlgebraicGeometry.Space.chartToSpace_hom_eq d.V) w
              hψ' x).trans (congrArg (fun z => (Stacks.AlgebraicGeometry.Space.schemeReadingPullbackIso N hN d.g w).hom.app ⊤
                (Stacks.AlgebraicGeometry.pullbackSectionHom
                  (Stacks.AlgebraicGeometry.SmallEtale.schemeHom (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
                    d.g.left)
                  (Stacks.AlgebraicGeometry.Space.schemeReading N (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Z d.V)) ⊤ ⊤ le_top z))
                (Stacks.AlgebraicGeometry.Space.chartSectionsReadingEquiv_apply N d.V x).symm))))))

include w in
/-- **The value of a morphism `φ : f^*N ⟶ 𝒪_Y` on a chart section of the inverse image**, read
on the scheme of the chart, given the unit compatibility `hb` of `chartSectionsReadingEquiv` at
`d.U`, with the composite spelled with source the represented chart. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.modulePullbackChartSection_value_eq_reading_rep
    (UA : Stacks.AlgebraicGeometry.Space.schemeReading (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Y))
      (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Y d.U) ≅ Stacks.AlgebraicGeometry.Scheme.unitModule (Stacks.AlgebraicGeometry.Space.chartScheme d.U))
    (hb : ∀ r : (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Y)).val.obj (op d.U),
      UA.hom.app ⊤
        (Stacks.AlgebraicGeometry.Space.chartSectionsReadingEquiv (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Y)) d.U r) = r)
    (φ : (Stacks.AlgebraicGeometry.Space.modulePullback B S hS f).obj N ⟶ SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Y))
    (x : N.val.obj (op d.V)) :
    @Eq Γ(Stacks.AlgebraicGeometry.Scheme.unitModule (Stacks.AlgebraicGeometry.Space.chartScheme d.U), ⊤)
      (φ.val.app (op d.U) (Stacks.AlgebraicGeometry.Space.modulePullbackChartSection B S hS f N d x))
      (UA.hom.app ⊤
        ((Stacks.AlgebraicGeometry.Space.schemeReadingMap (T := (Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS Y.obj).obj d.U)
          (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Y d.U) φ).app ⊤
        ((Stacks.AlgebraicGeometry.Space.schemeReadingModulePullbackIso f N (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Y d.U)).inv.app ⊤
          ((Stacks.AlgebraicGeometry.Space.schemeReadingPullbackIso N hN d.g w).hom.app ⊤
            (Stacks.AlgebraicGeometry.pullbackSectionHom
              (Stacks.AlgebraicGeometry.SmallEtale.schemeHom (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) d.g.left)
              (Stacks.AlgebraicGeometry.Space.schemeReading N (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Z d.V)) ⊤ ⊤ le_top
              (Stacks.AlgebraicGeometry.Space.chartSectionsReadingEquiv N d.V x)))))) := by
  have h1 := Stacks.AlgebraicGeometry.Space.chartSectionsReadingEquiv_naturality_rep φ d.U
    (Stacks.AlgebraicGeometry.Space.modulePullbackChartSection B S hS f N d x)
  have h2 := Stacks.AlgebraicGeometry.Space.chartSectionsReadingEquiv_modulePullbackChartSection_rep f N hN d w x
  rw [h2] at h1
  have h3 := hb (φ.val.app (op d.U) (Stacks.AlgebraicGeometry.Space.modulePullbackChartSection B S hS f N d x))
  rw [h1] at h3
  exact h3.symm

omit w in
/-- A composite of four morphisms of `𝒪_T`-modules acts on global sections as the composite of
their actions. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Modules.comp₄_app_top {T : Scheme.{u}}
    {P Q R W O : T.Modules} (a : P ⟶ Q) (b : Q ⟶ R) (c : R ⟶ W) (e : W ⟶ O) (p : Γ(P, ⊤)) :
    (a ≫ b ≫ c ≫ e).app ⊤ p = e.app ⊤ (c.app ⊤ (b.app ⊤ (a.app ⊤ p))) :=
  rfl

include w in
/-- `AlgebraicGeometry.Space.modulePullbackChartSection_value_eq_reading_rep` with the readings
composed, read from the scheme side. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.reading_comp_app_eq_modulePullbackChartSection_value
    (UA : Stacks.AlgebraicGeometry.Space.schemeReading (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Y))
      (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Y d.U) ≅ Stacks.AlgebraicGeometry.Scheme.unitModule (Stacks.AlgebraicGeometry.Space.chartScheme d.U))
    (hb : ∀ r : (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Y)).val.obj (op d.U),
      UA.hom.app ⊤
        (Stacks.AlgebraicGeometry.Space.chartSectionsReadingEquiv (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Y)) d.U r) = r)
    (φ : (Stacks.AlgebraicGeometry.Space.modulePullback B S hS f).obj N ⟶ SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Y))
    (x : N.val.obj (op d.V)) :
    ((Stacks.AlgebraicGeometry.Space.schemeReadingPullbackIso N hN d.g w).hom ≫
        (Stacks.AlgebraicGeometry.Space.schemeReadingModulePullbackIso f N (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Y d.U)).inv ≫
        Stacks.AlgebraicGeometry.Space.schemeReadingMap (T := (Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS Y.obj).obj d.U)
          (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Y d.U) φ ≫
        UA.hom).app ⊤
      (Stacks.AlgebraicGeometry.pullbackSectionHom
        (Stacks.AlgebraicGeometry.SmallEtale.schemeHom (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) d.g.left)
        (Stacks.AlgebraicGeometry.Space.schemeReading N (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Z d.V)) ⊤ ⊤ le_top
        (Stacks.AlgebraicGeometry.Space.chartSectionsReadingEquiv N d.V x)) =
      φ.val.app (op d.U) (Stacks.AlgebraicGeometry.Space.modulePullbackChartSection B S hS f N d x) := by
  have h1 := Stacks.AlgebraicGeometry.Space.modulePullbackChartSection_value_eq_reading_rep f N hN d w UA hb φ x
  have h2 := Stacks.AlgebraicGeometry.Scheme.Modules.comp₄_app_top (Stacks.AlgebraicGeometry.Space.schemeReadingPullbackIso N hN d.g w).hom
          (Stacks.AlgebraicGeometry.Space.schemeReadingModulePullbackIso f N (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Y d.U)).inv
          (Stacks.AlgebraicGeometry.Space.schemeReadingMap (T := (Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS Y.obj).obj d.U)
            (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Y d.U) φ)
          UA.hom
        (Stacks.AlgebraicGeometry.pullbackSectionHom
          (Stacks.AlgebraicGeometry.SmallEtale.schemeHom (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) d.g.left)
          (Stacks.AlgebraicGeometry.Space.schemeReading N (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Z d.V)) ⊤ ⊤ le_top
          (Stacks.AlgebraicGeometry.Space.chartSectionsReadingEquiv N d.V x))
  with_reducible exact h2.trans h1.symm

include w in
/-- **The unit part**, generic: for `φ : f^*𝒪 ⟶ 𝒪` with `φ(f^*1) = 1` at the chart, the reading
of `φ` through the comparisons is the pullback of the identification `𝒪_V`-reading `≅ 𝒪`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.reading_unit_eq_rep
    (hOq : (Stacks.SheafOfModules.IsQuasicoherentOnSite (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Z) :
      Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS Z.obj Z.property)))
    (UV : Stacks.AlgebraicGeometry.Space.schemeReading (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Z) :
        Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS Z.obj Z.property) (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Z d.V) ≅
      Stacks.AlgebraicGeometry.Scheme.unitModule (Stacks.AlgebraicGeometry.Space.chartScheme d.V))
    (UA : Stacks.AlgebraicGeometry.Space.schemeReading (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Y))
      (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Y d.U) ≅ Stacks.AlgebraicGeometry.Scheme.unitModule (Stacks.AlgebraicGeometry.Space.chartScheme d.U))
    (hbV : UV.inv.app ⊤ (1 : Γ(Stacks.AlgebraicGeometry.Space.chartScheme d.V, ⊤)) =
      Stacks.AlgebraicGeometry.Space.chartSectionsReadingEquiv (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Z)) d.V
        (1 : (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Z).obj.obj (op d.V)))
    (hbU : ∀ r : (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Y)).val.obj (op d.U),
      UA.hom.app ⊤
        (Stacks.AlgebraicGeometry.Space.chartSectionsReadingEquiv (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Y)) d.U r) = r)
    (φ : (Stacks.AlgebraicGeometry.Space.modulePullback B S hS f).obj (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Z)) ⟶
      SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Y))
    (hφ : φ.val.app (op d.U) (Stacks.AlgebraicGeometry.Space.modulePullbackChartSection B S hS f
      (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Z)) d
        (1 : (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Z).obj.obj (op d.V))) =
      (1 : (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Y).obj.obj (op d.U))) :
    (Stacks.AlgebraicGeometry.Space.schemeReadingPullbackIso _ hOq d.g w).hom ≫
        (Stacks.AlgebraicGeometry.Space.schemeReadingModulePullbackIso f _ (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Y d.U)).inv ≫
        Stacks.AlgebraicGeometry.Space.schemeReadingMap (T := (Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS Y.obj).obj d.U)
          (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Y d.U) φ ≫
        UA.hom =
      (Scheme.Modules.pullback (Stacks.AlgebraicGeometry.SmallEtale.schemeHom
        (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) d.g.left)).map UV.hom ≫
      (Stacks.AlgebraicGeometry.Scheme.Modules.pullbackUnitIso _).hom := by
  have e3 := Stacks.AlgebraicGeometry.Space.reading_comp_app_eq_modulePullbackChartSection_value f
    (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Z) : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS Z.obj Z.property) hOq
    d w UA hbU φ (1 : (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Z).obj.obj (op d.V))
  have e7 := Stacks.RelativeProj.pullbackUnitIso_symm_trans_mapIso_hom_app_one
    (Stacks.AlgebraicGeometry.SmallEtale.schemeHom (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) d.g.left) UV _ hbV
  have hR := Stacks.RelativeProj.pullbackUnitIso_symm_trans_mapIso_hom_comp
    (Stacks.AlgebraicGeometry.SmallEtale.schemeHom (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) d.g.left) UV
  exact Stacks.RelativeProj.eq_of_app_top_eq_of_eq_one_of_iso _ _ _ _ _ e7 hR e3
    (Stacks.AlgebraicGeometry.Space.eq_chartScheme_one_of_eq_one hφ)

end RepresentedSpelling

/-! ### `Φ` with the readings spelled by `schemeReadingMap` -/

section RatioReading

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {U P X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (ι : U ⟶ P) (π : P ⟶ X)
  {F : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property} {L : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS P.obj P.property}
  (τ : (Stacks.AlgebraicGeometry.Space.modulePullback B S hS π).obj F ⟶ L)
  {E : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property} (hEq : (Stacks.SheafOfModules.IsQuasicoherentOnSite E))
  (hOq : (Stacks.SheafOfModules.IsQuasicoherentOnSite (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X) :
    Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property)))
  (σE : E ⟶ F)
  (σO : (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X) : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj
      X.property) ⟶ F)
  {A Y : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {ρ : A ⟶ Y} {ψY : Stacks.AlgebraicGeometry.Space.representedAlgebraicSpace B S hS Y ⟶ X}
  (c : Stacks.AlgebraicGeometry.Space.representedAlgebraicSpace B S hS A ⟶ U)
  (wρ : Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS ρ ≫ ψY = c ≫ (ι ≫ π))
  {TU : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj A).Modules}
  (ε : Stacks.AlgebraicGeometry.Space.representedZariskiModule B S hS A
    ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS c).obj ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS ι).obj L)) ≅ TU)
  (univE : (Scheme.Modules.pullback
      (Stacks.AlgebraicGeometry.SmallEtale.schemeHom (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) ρ.left)).obj
        (Stacks.AlgebraicGeometry.Space.schemeReading E ψY) ⟶ TU)
  (univO : (Scheme.Modules.pullback
      (Stacks.AlgebraicGeometry.SmallEtale.schemeHom (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) ρ.left)).obj
        (Stacks.AlgebraicGeometry.Space.schemeReading (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X) :
          Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) ψY) ⟶ TU)

/-- **`Φ`** (`AlgebraicGeometry.Space.reading_modulePullback_comp_inv_eq`) with the readings of
`q` and of the unit identification spelled with `AlgebraicGeometry.Space.schemeReadingMap`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.reading_modulePullback_comp_inv_eq_schemeReadingMap
    [hs : IsIso ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS ι).map ((Stacks.AlgebraicGeometry.Space.modulePullbackUnitIso B S hS π).inv ≫
      (Stacks.AlgebraicGeometry.Space.modulePullback B S hS π).map σO ≫ τ))] [hU : IsIso univO]
    (hE : Stacks.AlgebraicGeometry.Space.QuotientReadingHyp E hEq wρ univE ε
      ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS c).map (Stacks.AlgebraicGeometry.Space.compPullbackQuotient ι π τ σE))
      (Stacks.AlgebraicGeometry.Space.QuasiCoherentDescent.pullbackComparison B S hS c (ι ≫ π) (c ≫ (ι ≫ π)) rfl E).symm)
    (hO : Stacks.AlgebraicGeometry.Space.QuotientReadingHyp _ hOq wρ univO ε
      ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS c).map (Stacks.AlgebraicGeometry.Space.compPullbackQuotient ι π τ σO))
      (Stacks.AlgebraicGeometry.Space.QuasiCoherentDescent.pullbackComparison B S hS c (ι ≫ π) (c ≫ (ι ≫ π)) rfl _).symm) :
    (Stacks.AlgebraicGeometry.Space.schemeReadingPullbackIso E hEq ρ wρ).hom ≫ (Stacks.AlgebraicGeometry.Space.schemeReadingModulePullbackIso (ι ≫ π) E c).inv ≫
      Stacks.AlgebraicGeometry.Space.schemeReadingMap (T := A) (E' := SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS U)) c
        ((Stacks.AlgebraicGeometry.Space.modulePullbackCompIso B S hS ι π).inv.app E ≫
          (Stacks.AlgebraicGeometry.Space.modulePullback B S hS ι).map ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS π).map σE ≫ τ) ≫
          inv ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS ι).map ((Stacks.AlgebraicGeometry.Space.modulePullbackUnitIso B S hS π).inv ≫
            (Stacks.AlgebraicGeometry.Space.modulePullback B S hS π).map σO ≫ τ)) ≫
          (Stacks.AlgebraicGeometry.Space.modulePullbackUnitIso B S hS ι).hom) =
    univE ≫ inv univO ≫ (Stacks.AlgebraicGeometry.Space.schemeReadingPullbackIso _ hOq ρ wρ).hom ≫
      (Stacks.AlgebraicGeometry.Space.schemeReadingModulePullbackIso (ι ≫ π) _ c).inv ≫
      Stacks.AlgebraicGeometry.Space.schemeReadingMap (T := A) (E' := SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS U)) c
        ((Stacks.AlgebraicGeometry.Space.modulePullbackUnitCompIso ι π).inv ≫ (Stacks.AlgebraicGeometry.Space.modulePullbackUnitIso B S hS ι).hom) := by
  have h := Stacks.AlgebraicGeometry.Space.reading_modulePullback_comp_inv_eq ι π τ hEq hOq σE σO c wρ ε univE univO hE hO
  with_reducible exact h

end RatioReading

/-! ### The coordinates as values of `q`, over arbitrary data -/

section Coordinates

/-- Composition shape for the coordinate identity. -/
theorem _root_.Stacks.CategoryTheory.coord_shape {C : Type*} [Category C]
    {a b c d o e₁ e₂ k t : C} (A : a ⟶ b) (B : b ⟶ c) (Cq : c ⟶ d) (Ua : d ⟶ o)
    (X : a ⟶ e₁) (Y : e₁ ⟶ k) (P : k ⟶ e₂) (Q : e₂ ⟶ t) (W : t ⟶ d) (V : k ⟶ o)
    (hΦ : A ≫ B ≫ Cq = X ≫ Y ≫ P ≫ Q ≫ W) (hU : P ≫ Q ≫ W ≫ Ua = V) :
    A ≫ B ≫ Cq ≫ Ua = X ≫ Y ≫ V := by
  calc A ≫ B ≫ Cq ≫ Ua = (A ≫ B ≫ Cq) ≫ Ua := by simp only [Category.assoc]
    _ = (X ≫ Y ≫ P ≫ Q ≫ W) ≫ Ua := by rw [hΦ]
    _ = X ≫ Y ≫ V := by rw [← hU]; simp only [Category.assoc]

/-- The coordinate vector of `c` is the value of `c` on the pullback of the basis section. -/
theorem _root_.Stacks.RelativeProj.UnitSplitting.coordVector_eq_app {X T : Scheme.{u}}
    {G : X.Modules} {ι : Type u} (e : SheafOfModules.free (R := X.ringCatSheaf) ι ≅ G) {g : T ⟶ X}
    (c : (Scheme.Modules.pullback g).obj G ⟶ Stacks.AlgebraicGeometry.Scheme.unitModule T) (j : ι) (x : Γ(G, ⊤))
    (hx : (Stacks.RelativeProj.UnitSplitting.basisMap e j).app ⊤ (1 : Γ(X, ⊤)) = x) :
    Stacks.RelativeProj.UnitSplitting.coordVector e c j =
      c.app ⊤ (Stacks.AlgebraicGeometry.pullbackSectionHom g G ⊤ ⊤ le_top x) := by
  subst hx
  have h := Stacks.RelativeProj.pullbackUnitIso_inv_comp_map_app_top_one g
    (Stacks.RelativeProj.UnitSplitting.basisMap e j)
  change c.app ⊤ (((Stacks.AlgebraicGeometry.Scheme.Modules.pullbackUnitIso g).inv ≫
    (Scheme.Modules.pullback g).map (Stacks.RelativeProj.UnitSplitting.basisMap e j)).app ⊤
      (1 : Γ(T, ⊤))) = _
  rw [h]

/-- Equal morphisms of `𝒪_T`-modules agree on global sections. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.app_top_congr {T : Scheme.{u}} {P Q : T.Modules} {a b : P ⟶ Q} (h : a = b)
    (p : Γ(P, ⊤)) : a.app ⊤ p = b.app ⊤ p := by
  rw [h]

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {U P X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (ι : U ⟶ P) (π : P ⟶ X)
  {F : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property} {L : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS P.obj P.property}
  (τ : (Stacks.AlgebraicGeometry.Space.modulePullback B S hS π).obj F ⟶ L)
  {E : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property} (hEq : (Stacks.SheafOfModules.IsQuasicoherentOnSite E))
  (hOq : (Stacks.SheafOfModules.IsQuasicoherentOnSite (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X) :
    Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property)))
  (σE : E ⟶ F)
  (σO : (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X) : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj
      X.property) ⟶ F)
  (d : Stacks.AlgebraicGeometry.Space.ChartDiagram B S hS U.obj X.obj (ι ≫ π).hom)
  (wρ : Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS d.g ≫ Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X d.V =
    @CategoryStruct.comp _ _
      (Stacks.AlgebraicGeometry.Space.representedAlgebraicSpace B S hS ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS U.obj).obj d.U)) U X
      (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS U d.U) (ι ≫ π))

include wρ hEq hOq in
/-- **The coordinates of `f : U_c ⟶ 𝐏(𝓕|_V)` are the values of `q`**, over arbitrary data: if the
inverse images to the chart `U_c` of `π^*σ ≫ τ` read as `g^*σ_V` followed by the pulled-back
tautological quotient along `f` (`hML`, with a common identification `ε` of the targets), then the
value of the ratio `q` on the inverse image of `x ∈ ℰ(V)` is the `j`-th coordinate of `f` for a
split datum `Sp` of `𝓕|_V` with `σ' = ℰ|_V ⟶ 𝓕|_V` and `σ = 𝒪_V ⟶ 𝓕|_V`, when `x` is the `j`-th
basis section of a trivialization `e` of `ℰ|_V`, given the unit compatibility `hbV`, `hbU` of
`AlgebraicGeometry.Space.chartSectionsReadingEquiv` at `V` and at `U_c`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.modulePullbackChartSection_value_eq_coordVector
    [(Stacks.AlgebraicGeometry.Space.schemeReading F (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X d.V)).IsQuasicoherent]
    [(Stacks.AlgebraicGeometry.Space.schemeReading E (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X d.V)).IsQuasicoherent]
    {us : Stacks.AlgebraicGeometry.Space.schemeReading F (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X d.V) ⟶ Stacks.AlgebraicGeometry.Space.schemeReading E (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X d.V)}
    [Epi us] (Sp : Stacks.RelativeProj.UnitSplitting us)
    (UV : Stacks.AlgebraicGeometry.Space.schemeReading (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X) :
        Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X d.V) ≅
      Stacks.AlgebraicGeometry.Scheme.unitModule (Stacks.AlgebraicGeometry.Space.chartScheme d.V))
    (UA : Stacks.AlgebraicGeometry.Space.schemeReading (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS U))
      (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS U d.U) ≅ Stacks.AlgebraicGeometry.Scheme.unitModule (Stacks.AlgebraicGeometry.Space.chartScheme d.U))
    (hσ : Sp.σ = UV.inv ≫ Stacks.AlgebraicGeometry.Space.schemeReadingMap (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X d.V) σO)
    (hσ' : Sp.σ' = Stacks.AlgebraicGeometry.Space.schemeReadingMap (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X d.V) σE)
    (f : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS U.obj).obj d.U) ⟶
      Stacks.RelativeProj.projectiveBundle (Stacks.AlgebraicGeometry.Space.chartScheme d.V)
        (Stacks.AlgebraicGeometry.Space.schemeReading F (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X d.V)))
    (hg : f ≫ Stacks.RelativeProj.projectiveBundleToBase (Stacks.AlgebraicGeometry.Space.chartScheme d.V)
        (Stacks.AlgebraicGeometry.Space.schemeReading F (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X d.V)) =
      Stacks.AlgebraicGeometry.SmallEtale.schemeHom (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) d.g.left)
    (hf : Set.range f.base ⊆ Stacks.RelativeProj.splitQuotientComplement us)
    (ε : Stacks.AlgebraicGeometry.Space.representedZariskiModule B S hS ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS U.obj).obj d.U)
      ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS
        (X := Stacks.AlgebraicGeometry.Space.representedAlgebraicSpace B S hS ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS U.obj).obj d.U))
        (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS U d.U)).obj ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS ι).obj L)) ≅
      (Scheme.Modules.pullback f).obj
        (Stacks.RelativeProj.tautologicalDatum (Stacks.AlgebraicGeometry.Space.schemeReading F (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X d.V))).twist)
    (hML : ∀ (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) (hM : (Stacks.SheafOfModules.IsQuasicoherentOnSite M))
        (σ₀ : M ⟶ F),
      Stacks.AlgebraicGeometry.Space.QuotientReadingHyp M hM wρ
        ((Scheme.Modules.pullback (Stacks.AlgebraicGeometry.SmallEtale.schemeHom
            (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) d.g.left)).map
          (Stacks.AlgebraicGeometry.Space.schemeReadingMap (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X d.V) σ₀) ≫
          (Stacks.RelativeProj.tautologicalDatum
            (Stacks.AlgebraicGeometry.Space.schemeReading F (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X d.V))).overQuotientMap f hg) ε
        ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS
          (X := Stacks.AlgebraicGeometry.Space.representedAlgebraicSpace B S hS ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS U.obj).obj d.U))
          (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS U d.U)).map (Stacks.AlgebraicGeometry.Space.compPullbackQuotient ι π τ σ₀))
        (Stacks.AlgebraicGeometry.Space.QuasiCoherentDescent.pullbackComparison B S hS (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS U d.U) (ι ≫ π)
          (@CategoryStruct.comp _ _
            (Stacks.AlgebraicGeometry.Space.representedAlgebraicSpace B S hS ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS U.obj).obj d.U))
            U X (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS U d.U) (ι ≫ π)) rfl M).symm)
    [hs : IsIso ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS ι).map ((Stacks.AlgebraicGeometry.Space.modulePullbackUnitIso B S hS π).inv ≫
      (Stacks.AlgebraicGeometry.Space.modulePullback B S hS π).map σO ≫ τ))]
    (hbV : UV.inv.app ⊤ (1 : Γ(Stacks.AlgebraicGeometry.Space.chartScheme d.V, ⊤)) =
      Stacks.AlgebraicGeometry.Space.chartSectionsReadingEquiv (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)) d.V
        (1 : (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).obj.obj (op d.V)))
    (hbU : ∀ r : (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS U)).val.obj (op d.U),
      UA.hom.app ⊤
        (Stacks.AlgebraicGeometry.Space.chartSectionsReadingEquiv (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS U)) d.U r) = r)
    (hw0 : ((Stacks.AlgebraicGeometry.Space.modulePullbackUnitCompIso ι π).inv ≫ (Stacks.AlgebraicGeometry.Space.modulePullbackUnitIso B S hS ι).hom).val.app
      (op d.U) (Stacks.AlgebraicGeometry.Space.modulePullbackChartSection B S hS (ι ≫ π)
        (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)) d
          (1 : (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).obj.obj (op d.V))) =
      (1 : (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS U).obj.obj (op d.U)))
    {n : Type u} (e : SheafOfModules.free (R := (Stacks.AlgebraicGeometry.Space.chartScheme d.V).ringCatSheaf) n ≅
      Stacks.AlgebraicGeometry.Space.schemeReading E (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X d.V)) (j : n) (x : E.val.obj (op d.V))
    (hx : (Stacks.RelativeProj.UnitSplitting.basisMap e j).app ⊤ (1 : Γ(Stacks.AlgebraicGeometry.Space.chartScheme d.V, ⊤)) =
      Stacks.AlgebraicGeometry.Space.chartSectionsReadingEquiv E d.V x) :
    ((Stacks.AlgebraicGeometry.Space.modulePullbackCompIso B S hS ι π).inv.app E ≫
        (Stacks.AlgebraicGeometry.Space.modulePullback B S hS ι).map ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS π).map σE ≫ τ) ≫
        inv ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS ι).map ((Stacks.AlgebraicGeometry.Space.modulePullbackUnitIso B S hS π).inv ≫
          (Stacks.AlgebraicGeometry.Space.modulePullback B S hS π).map σO ≫ τ)) ≫
        (Stacks.AlgebraicGeometry.Space.modulePullbackUnitIso B S hS ι).hom).val.app (op d.U)
      (Stacks.AlgebraicGeometry.Space.modulePullbackChartSection B S hS (ι ≫ π) E d x) =
      Stacks.RelativeProj.UnitSplitting.coordVector e (Sp.splitCoordMap f hg hf) j := by
  have hU := Sp.isIso_map_comp_overQuotientMap UV (Stacks.AlgebraicGeometry.Space.schemeReadingMap (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X d.V) σO)
    hσ f hg hf
  have hΦ := Stacks.AlgebraicGeometry.Space.reading_modulePullback_comp_inv_eq_schemeReadingMap ι π τ hEq hOq σE σO
    (A := (Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS U.obj).obj d.U) (ρ := d.g) (ψY := Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X d.V)
    (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS U d.U) wρ ε _ _ (hML E hEq σE) (hML _ hOq σO)
  have hunit := Stacks.AlgebraicGeometry.Space.reading_unit_eq_rep (ι ≫ π) d wρ hOq UV UA hbV hbU
    ((Stacks.AlgebraicGeometry.Space.modulePullbackUnitCompIso ι π).inv ≫ (Stacks.AlgebraicGeometry.Space.modulePullbackUnitIso B S hS ι).hom) hw0
  have hratio := Sp.splitCoordMap_eq_ratio UV (Stacks.AlgebraicGeometry.Space.schemeReadingMap (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X d.V) σO) hσ
    f hg hf
  have hmor := Stacks.CategoryTheory.coord_shape _ _ _ _ _ _ _ _ _ _ hΦ hunit
  have hval := Stacks.AlgebraicGeometry.Space.reading_comp_app_eq_modulePullbackChartSection_value (ι ≫ π) E hEq d wρ UA hbU
    ((Stacks.AlgebraicGeometry.Space.modulePullbackCompIso B S hS ι π).inv.app E ≫
        (Stacks.AlgebraicGeometry.Space.modulePullback B S hS ι).map ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS π).map σE ≫ τ) ≫
        inv ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS ι).map ((Stacks.AlgebraicGeometry.Space.modulePullbackUnitIso B S hS π).inv ≫
          (Stacks.AlgebraicGeometry.Space.modulePullback B S hS π).map σO ≫ τ)) ≫
        (Stacks.AlgebraicGeometry.Space.modulePullbackUnitIso B S hS ι).hom) x
  rw [Stacks.RelativeProj.UnitSplitting.coordVector_eq_app e _ j _ hx]
  rw [hσ'] at hratio
  exact Stacks.AlgebraicGeometry.Space.eq_etale_of_eq_chartScheme
    ((Stacks.AlgebraicGeometry.Space.app_top_congr hratio _).trans ((Stacks.AlgebraicGeometry.Space.app_top_congr hmor _).symm.trans hval)).symm

end Coordinates

end AlgebraicGeometry.Space

end
