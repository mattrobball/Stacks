module

public import StacksCore.Tactic.StacksAttribute
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SiteCoherenceCokernels
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SiteCoherenceKernels
public import StacksFrontier.AlgebraicGeometry.Spaces.CoherentModules
public import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartBaseChange
public import StacksFrontier.AlgebraicGeometry.Spaces.EtaleSupportInvariance
public import StacksFrontier.AlgebraicGeometry.Spaces.ModulePushforwardEtaleBaseChange
public import StacksFrontier.AlgebraicGeometry.Spaces.OpenSubspaceCorrespondence
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.RestrictionStalk
public import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentCokernelsOnSite
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleStalkExactness
public import StacksFrontier.AlgebraicGeometry.Spaces.StalkIndependenceOfGeometricPoint
public import StacksFrontier.AlgebraicGeometry.Spaces.SupportClosedFiniteType
public import StacksFrontier.AlgebraicGeometry.Spaces.WeaklyAssociatedVanishingConverse
public import StacksFrontier.AlgebraicGeometry.Topologies.CoherentKernelOnSite
public import StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentFromCoherence

/-!
# Local properties of coherent modules at a geometric point

Let `X` be an algebraic space, `x̄` a geometric point of `X` lying over a point `x` of the
point set of `X`.  A coherent `𝒪_X`-module whose stalk at `x̄` vanishes already vanishes on an
open subspace containing `x`, because the support of a module of finite type is closed; and
injectivity, surjectivity or bijectivity of a map of coherent modules at `x̄` spreads to an
open subspace containing `x`, by applying the vanishing statement to the kernel and to the
cokernel, which are again coherent on the small étale site.

## Main results

* `AlgebraicGeometry.Space.exists_isOpen_isZero_restrictToOpenPoints`: a module of finite type
  with vanishing stalk at a geometric point vanishes near the image of that point.
* `AlgebraicGeometry.Space.exists_isOpen_isZero_restrictToOpenPoints_of_isCoherent`: part (1)
  of Stacks 07UF.
* `AlgebraicGeometry.Space.exists_isOpen_mono_restrictToOpenPoints_map`: part (2).
* `AlgebraicGeometry.Space.exists_isOpen_epi_restrictToOpenPoints_map`: part (3).
* `AlgebraicGeometry.Space.exists_isOpen_isIso_restrictToOpenPoints_map`: part (4).

## Implementation notes

The locally Noetherian hypothesis of the cited lemma is nowhere used: the support of a module of
finite type is closed on any algebraic space, by Stacks 07TZ.  So the four results below are
strict generalisations of the four parts of the lemma.

The open neighbourhood is produced as an open *set of points*, and restriction to it is étale
pullback along the inclusion of the corresponding open subspace,
`AlgebraicGeometry.Space.restrictToOpenPoints`.

The vanishing statement is universe polymorphic in the module sections, but the four parts are
stated with the module sections in the universe `u` of the structure sheaf, because that is the
universe in which cokernels of `𝒪_X`-modules exist, in which étale restriction of modules is
right exact, and in which coherence on the site implies finite type on the site.

## References

* [Stacks Project, Tag 07UF](https://stacks.math.columbia.edu/tag/07UF)
-/

attribute [local instance] Stacks.AlgebraicGeometry.Space.hasCokernel_modules
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
attribute [local instance]
  Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_hasWeakSheafify_addCommGrpCat
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

open scoped ZeroObject

universe u v w m

namespace Stacks.SheafOfModules

section FiniteTypeBridge

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

/-- Finitely many sections generating a sheaf of modules over an object `W`, in the sectionwise
sense of `PresheafOfModules.Generates`, generate its restriction to the slice at `W` in the
categorical sense of `SheafOfModules.HasFiniteGlobalGenerators`. -/
@[ega "0 5.1.1" "partial"]
theorem hasFiniteGlobalGenerators_of_generates (M : SheafOfModules.{w} R) {W : C} {n : ℕ}
    (s : Fin n → M.val.obj (op W)) (hs : PresheafOfModules.Generates J M.val s) :
    SheafOfModules.HasFiniteGlobalGenerators (M.over W) := by
  have h1 : HasSheafify (J.over W) AddCommGrpCat.{max u v w} :=
    CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat.{max u v w, v, max u v} (J.over W)
  have h2 : (J.over W).WEqualsLocallyBijective AddCommGrpCat.{max u v w} :=
    AlgebraicGeometry.SheafOfModules.wEqualsLocallyBijective_addCommGrpCat.{max u v w,
      max u v, v} (J.over W)
  refine ⟨n, SheafOfModules.liftPow (R.over W) n, biproduct.ι _, ⟨biproduct.isColimit _⟩,
    SheafOfModules.powDesc (M.over W) (fun i ↦ SheafOfModules.sectionOver M (s i)), ?_⟩
  refine SheafOfModules.epi_powDesc _ _ ?_
  intro V x
  obtain ⟨T, hT, ht⟩ := hs V.left V.hom x
  refine ⟨(Sieve.overEquiv V).symm T, J.overEquiv_symm_mem_over V T hT, ?_⟩
  intro Z g hg
  obtain ⟨a, ha⟩ := ht Z.left g.left hg
  refine ⟨a, ?_⟩
  have hw : (g.left ≫ V.hom) = Z.hom := Over.w g
  change ∑ i, a i • M.val.map Z.hom.op (s i) = M.val.map g.left.op x
  rw [← hw]
  exact ha

/-- **From the sectionwise to the categorical form of Stacks 03DL(5).** A sheaf of modules
whose underlying presheaf of modules is of finite type for `J` is of finite type on the site in
the sense of `SheafOfModules.IsFiniteTypeOnSite`.

The sectionwise condition produces generators only on the members of one family covering the
final object; the categorical condition asks for generators on a covering of *every* object.
The passage is the sieve of objects of that family: an arrow of it has a map into a member of
the family, and generation by finitely many sections is stable under restriction along any
morphism of the site (`PresheafOfModules.Generates.restrict`). -/
theorem isFiniteTypeOnSite_of_presheaf_isFiniteType (M : SheafOfModules.{w} R)
    (h : PresheafOfModules.IsFiniteType J M.val) :
    SheafOfModules.IsFiniteTypeOnSite M := by
  obtain ⟨I, U, hcov, hgen⟩ := h.exists_generators
  refine ⟨fun Z ↦ ?_⟩
  refine ⟨Σ Y : C, {g : Y ⟶ Z // (Sieve.ofObjects U Z).arrows g}, fun p ↦ p.1,
    fun p ↦ p.2.val, ?_, ?_⟩
  · refine J.superset_covering ?_ (hcov Z)
    intro Y g hg
    exact Sieve.ofArrows_mk (fun p : Σ Y : C, {g : Y ⟶ Z // (Sieve.ofObjects U Z).arrows g} ↦ p.1)
      (fun p ↦ p.2.val) ⟨Y, g, hg⟩
  · rintro ⟨Y, g, hg⟩
    obtain ⟨i, ⟨a⟩⟩ := hg
    obtain ⟨n, s, hs⟩ := hgen i
    exact hasFiniteGlobalGenerators_of_generates M _ (hs.restrict a)

end FiniteTypeBridge

end Stacks.SheafOfModules

namespace AlgebraicGeometry.Space

attribute [local instance] Stacks.AlgebraicGeometry.Space.pointTopology

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The open subspace cut out by an open set of points -/

/-- The open subspace of an algebraic space cut out by an open set of its points, as an
algebraic space over `S`.  This is the open subspace of Stacks 03BZ attached to the open set. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.openPointsSubspace (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (W : Set (Stacks.AlgebraicGeometry.Space.points B S hS X.obj)) (hW : IsOpen W) : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS :=
  ⟨(Stacks.AlgebraicGeometry.Space.openSubspaceOfPoints B S hS X.obj W).toFunctor,
    (Stacks.AlgebraicGeometry.Space.isOpenSubspace_openSubspaceOfPoints B S hS X.property W hW).1⟩

/-- The inclusion of the open subspace cut out by an open set of points. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.openPointsSubspaceHom (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (W : Set (Stacks.AlgebraicGeometry.Space.points B S hS X.obj)) (hW : IsOpen W) : Stacks.AlgebraicGeometry.Space.openPointsSubspace B S hS X W hW ⟶ X :=
  ObjectProperty.homMk (Stacks.AlgebraicGeometry.Space.openSubspaceOfPoints B S hS X.obj W).ι

/-- The inclusion of an open subspace is étale. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isEtale_openPointsSubspaceHom (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (W : Set (Stacks.AlgebraicGeometry.Space.points B S hS X.obj)) (hW : IsOpen W) :
    Stacks.AlgebraicGeometry.Space.IsEtale B S hS (Stacks.AlgebraicGeometry.Space.openPointsSubspaceHom B S hS X W hW).hom :=
  Stacks.AlgebraicGeometry.Space.isEtale_of_presheaf_etale B S hS
    (Stacks.AlgebraicGeometry.Space.presheaf_etale_of_isOpenImmersion B S hS
      (Stacks.AlgebraicGeometry.Space.isOpenSubspace_openSubspaceOfPoints B S hS X.property W hW).2)

/-- The point set of the open subspace cut out by an open set of points is that set. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.range_pointsMap_openPointsSubspaceHom (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (W : Set (Stacks.AlgebraicGeometry.Space.points B S hS X.obj)) (hW : IsOpen W) :
    Set.range (Stacks.AlgebraicGeometry.Space.pointsMap B S hS (Stacks.AlgebraicGeometry.Space.openPointsSubspace B S hS X W hW).obj
      (Stacks.AlgebraicGeometry.Space.openPointsSubspaceHom B S hS X W hW).hom) = W :=
  Stacks.AlgebraicGeometry.Space.range_pointsMap_ι_openSubspaceOfPoints B S hS W

/-- Restriction of a module to the open subspace cut out by an open set of points: the étale
pullback along the inclusion, which for an étale morphism is plain restriction of sections. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.restrictToOpenPoints (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (W : Set (Stacks.AlgebraicGeometry.Space.points B S hS X.obj)) (hW : IsOpen W) :
    Stacks.AlgebraicGeometry.Space.Modules.{u, m} B S hS X.obj X.property ⥤
      Stacks.AlgebraicGeometry.Space.Modules.{u, m} B S hS (Stacks.AlgebraicGeometry.Space.openPointsSubspace B S hS X W hW).obj
        (Stacks.AlgebraicGeometry.Space.openPointsSubspace B S hS X W hW).property :=
  Stacks.AlgebraicGeometry.Space.etaleModulePullback.{u, m} B S hS (Stacks.AlgebraicGeometry.Space.openPointsSubspaceHom B S hS X W hW)
    (Stacks.AlgebraicGeometry.Space.isEtale_openPointsSubspaceHom B S hS X W hW)

/-- A module vanishes on the open subspace cut out by an open set of points disjoint from its
support.  The support of the restriction is the inverse image of the support, by Stacks 04KB
in the form `AlgebraicGeometry.Space.supportOfSheaf_toSheaf_etaleModulePullback`, and a module
with empty support is zero. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isZero_restrictToOpenPoints_of_disjoint_supportOfSheaf (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (M : Stacks.AlgebraicGeometry.Space.Modules.{u, m} B S hS X.obj X.property) (W : Set (Stacks.AlgebraicGeometry.Space.points B S hS X.obj)) (hW : IsOpen W)
    (hdisj : W ∩ Stacks.AlgebraicGeometry.Space.supportOfSheaf B S hS X.obj ((SheafOfModules.toSheaf _).obj M) = ∅) :
    IsZero ((Stacks.AlgebraicGeometry.Space.restrictToOpenPoints.{u, m} B S hS X W hW).obj M) := by
  refine Stacks.AlgebraicGeometry.Space.isZero_of_supportOfSheaf_eq_empty B S hS (Stacks.AlgebraicGeometry.Space.openPointsSubspace B S hS X W hW) _ ?_
  rw [Stacks.AlgebraicGeometry.Space.restrictToOpenPoints, Stacks.AlgebraicGeometry.Space.supportOfSheaf_toSheaf_etaleModulePullback]
  apply Set.eq_empty_of_forall_notMem
  intro z hz
  refine Set.eq_empty_iff_forall_notMem.mp hdisj
    (Stacks.AlgebraicGeometry.Space.pointsMap B S hS (Stacks.AlgebraicGeometry.Space.openPointsSubspace B S hS X W hW).obj
      (Stacks.AlgebraicGeometry.Space.openPointsSubspaceHom B S hS X W hW).hom z) ⟨?_, hz⟩
  exact (Stacks.AlgebraicGeometry.Space.range_pointsMap_openPointsSubspaceHom B S hS X W hW).subset ⟨z, rfl⟩

/-! ### Vanishing near a geometric point with vanishing stalk -/

/-- A point of an algebraic space at which *some* geometric point has a vanishing stalk is
outside the support of the sheaf: by Stacks 04K4 the set-valued stalk functors at two geometric
points over the same point are isomorphic. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.notMem_supportOfSheaf_of_subsingleton_stalkSet (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (F : Sheaf (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj) AddCommGrpCat.{w})
    (x : Stacks.AlgebraicGeometry.Space.points B S hS X.obj) (p : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS X.obj) (hp : p.LiesOver x)
    (hstalk : Subsingleton (Stacks.AlgebraicGeometry.Space.stalkSet p (F.obj ⋙ forget AddCommGrpCat.{w}))) :
    x ∉ Stacks.AlgebraicGeometry.Space.supportOfSheaf B S hS X.obj F := by
  rintro ⟨q, hq, hn⟩
  obtain ⟨e⟩ := Stacks.AlgebraicGeometry.Space.stalkSetFunctor_iso_of_liesOver.{u, w} X.property q p hq hp
  exact hn ((e.app (F.obj ⋙ forget AddCommGrpCat.{w})).toEquiv.subsingleton_congr.mpr hstalk)

/-- **The spreading-out lemma.**  A module of finite type on the small étale site of an
algebraic space whose stalk at a geometric point vanishes vanishes on an open neighbourhood of
the image of that point.

The support of a module of finite type is closed, by Stacks 07TZ, and the given point is
outside it, so its complement is such an open neighbourhood. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.exists_isOpen_isZero_restrictToOpenPoints (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (M : Stacks.AlgebraicGeometry.Space.Modules.{u, m} B S hS X.obj X.property) [Stacks.SheafOfModules.IsFiniteTypeOnSite M]
    (x : Stacks.AlgebraicGeometry.Space.points B S hS X.obj) (p : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS X.obj) (hp : p.LiesOver x)
    (hstalk : Subsingleton (Stacks.AlgebraicGeometry.Space.stalkSet p (M.val.presheaf ⋙ forget AddCommGrpCat.{m}))) :
    ∃ (W : Set (Stacks.AlgebraicGeometry.Space.points B S hS X.obj)) (hW : IsOpen W), x ∈ W ∧
      IsZero ((Stacks.AlgebraicGeometry.Space.restrictToOpenPoints.{u, m} B S hS X W hW).obj M) := by
  set T := Stacks.AlgebraicGeometry.Space.supportOfSheaf B S hS X.obj ((SheafOfModules.toSheaf _).obj M) with hT
  have hclosed : IsClosed T :=
    Stacks.AlgebraicGeometry.Space.isClosed_supportOfSheaf_of_isFiniteTypeOnSite B S hS X.obj X.property M
  have hx : x ∉ T :=
    Stacks.AlgebraicGeometry.Space.notMem_supportOfSheaf_of_subsingleton_stalkSet B S hS X _ x p hp hstalk
  refine ⟨Tᶜ, hclosed.isOpen_compl, hx, ?_⟩
  refine Stacks.AlgebraicGeometry.Space.isZero_restrictToOpenPoints_of_disjoint_supportOfSheaf B S hS X M _ _ ?_
  rw [← hT]
  exact Set.compl_inter_self T

/-! ### Set-valued stalks of modules at a geometric point -/

/-- The set-valued stalk at a geometric point of the abelian sheaf underlying an `𝒪_X`-module,
as a functor on the category of `𝒪_X`-modules. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.moduleStalkSetFunctor (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (p : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS X.obj) :
    Stacks.AlgebraicGeometry.Space.Modules.{u, m} B S hS X.obj X.property ⥤ Type (max (u + 1) m) :=
  SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _ ⋙
    (Functor.whiskeringRight _ _ _).obj (forget AddCommGrpCat.{m}) ⋙ Stacks.AlgebraicGeometry.Space.stalkSetFunctor p

/-- The stalk functor of `𝒪_X`-modules evaluates to the set-valued stalk of the underlying
abelian sheaf. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.moduleStalkSetFunctor_obj (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (p : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS X.obj) (M : Stacks.AlgebraicGeometry.Space.Modules.{u, m} B S hS X.obj X.property) :
    (Stacks.AlgebraicGeometry.Space.moduleStalkSetFunctor B S hS X p).obj M =
      Stacks.AlgebraicGeometry.Space.stalkSet p (M.val.presheaf ⋙ forget AddCommGrpCat.{m}) :=
  rfl

/-- **The map `φ_x̄` of Stacks 07UF.**  The map on set-valued stalks at a geometric point
induced by a morphism of `𝒪_X`-modules. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.moduleStalkSetMap (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (p : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS X.obj) {M N : Stacks.AlgebraicGeometry.Space.Modules.{u, m} B S hS X.obj X.property} (φ : M ⟶ N) :
    Stacks.AlgebraicGeometry.Space.stalkSet p (M.val.presheaf ⋙ forget AddCommGrpCat.{m}) →
      Stacks.AlgebraicGeometry.Space.stalkSet p (N.val.presheaf ⋙ forget AddCommGrpCat.{m}) :=
  Stacks.AlgebraicGeometry.Space.stalkSetMap p (Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map φ.val)
    (forget AddCommGrpCat.{m}))

/-- The stalk functor of `𝒪_X`-modules acts on a morphism by the induced map on stalks. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.moduleStalkSetFunctor_map (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (p : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS X.obj) {M N : Stacks.AlgebraicGeometry.Space.Modules.{u, m} B S hS X.obj X.property} (φ : M ⟶ N) :
    (Stacks.AlgebraicGeometry.Space.moduleStalkSetFunctor B S hS X p).map φ =
      TypeCat.ofHom (Stacks.AlgebraicGeometry.Space.moduleStalkSetMap B S hS X p φ) :=
  rfl

/-- **The set-valued stalk functor on `𝒪_X`-modules is left exact.**  Passing to the underlying
presheaf of abelian groups and then to sets preserves finite limits, and the set-valued stalk of
a presheaf at a geometric point preserves finite limits by Stacks 04K1, part (4). -/
theorem _root_.Stacks.AlgebraicGeometry.Space.preservesFiniteLimits_moduleStalkSetFunctor (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (p : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS X.obj) :
    PreservesFiniteLimits (Stacks.AlgebraicGeometry.Space.moduleStalkSetFunctor.{u, m} B S hS X p) := by
  let H : ((Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)ᵒᵖ ⥤ Type m) ⥤ Type (max (u + 1) m) := Stacks.AlgebraicGeometry.Space.stalkSetFunctor p
  have hH : PreservesFiniteLimits H :=
    Stacks.AlgebraicGeometry.Space.presheafSetStalk_preservesFiniteLimits B S hS X.obj X.property p
  let R := Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property).O
  let A := SheafOfModules.forget.{m} R ⋙ PresheafOfModules.toPresheaf R.obj
  let G := (Functor.whiskeringRight (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)ᵒᵖ AddCommGrpCat.{m}
    (Type m)).obj (forget AddCommGrpCat.{m})
  exact @comp_preservesFiniteLimits _ _ _ _ _ _ A (G ⋙ H) inferInstance
    (comp_preservesFiniteLimits G H)

/-- The set-valued stalk of the zero `𝒪_X`-module at a geometric point is a subsingleton: the
stalk functor is left exact, so it carries the zero module to a terminal set. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.subsingleton_moduleStalkSetFunctor_obj_zero (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (p : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS X.obj) :
    Subsingleton ((Stacks.AlgebraicGeometry.Space.moduleStalkSetFunctor.{u, m} B S hS X p).obj 0) := by
  have := Stacks.AlgebraicGeometry.Space.preservesFiniteLimits_moduleStalkSetFunctor.{u, m} B S hS X p
  have : Unique ((Stacks.AlgebraicGeometry.Space.moduleStalkSetFunctor.{u, m} B S hS X p).obj 0) :=
    Types.isTerminalEquivUnique _
      ((isZero_zero _).isTerminal.isTerminalObj (Stacks.AlgebraicGeometry.Space.moduleStalkSetFunctor.{u, m} B S hS X p) _)
  infer_instance

/-- The zero morphism of `𝒪_X`-modules induces a constant map on set-valued stalks, because it
factors through the zero module and the stalk of the zero module is a subsingleton. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.moduleStalkSetMap_zero_eq (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (p : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS X.obj) {M N : Stacks.AlgebraicGeometry.Space.Modules.{u, m} B S hS X.obj X.property}
    (a b : Stacks.AlgebraicGeometry.Space.stalkSet p (M.val.presheaf ⋙ forget AddCommGrpCat.{m})) :
    Stacks.AlgebraicGeometry.Space.moduleStalkSetMap B S hS X p (0 : M ⟶ N) a =
      Stacks.AlgebraicGeometry.Space.moduleStalkSetMap B S hS X p (0 : M ⟶ N) b := by
  have := Stacks.AlgebraicGeometry.Space.subsingleton_moduleStalkSetFunctor_obj_zero.{u, m} B S hS X p
  set T := Stacks.AlgebraicGeometry.Space.moduleStalkSetFunctor.{u, m} B S hS X p
  change T.map (0 : M ⟶ N) a = T.map (0 : M ⟶ N) b
  rw [show (0 : M ⟶ N) = (0 : M ⟶ 0) ≫
      (0 : (0 : Stacks.AlgebraicGeometry.Space.Modules.{u, m} B S hS X.obj X.property) ⟶ N) by simp,
    Functor.map_comp]
  exact congrArg (T.map (0 : (0 : Stacks.AlgebraicGeometry.Space.Modules.{u, m} B S hS X.obj X.property) ⟶ N))
    (Subsingleton.elim _ _)

/-- Two successive maps of `𝒪_X`-modules with zero composite induce a map on set-valued stalks
whose composite is constant. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.moduleStalkSetMap_comp_eq_of_comp_eq_zero (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (p : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS X.obj) {L M N : Stacks.AlgebraicGeometry.Space.Modules.{u, m} B S hS X.obj X.property} {f : L ⟶ M}
    {g : M ⟶ N} (h : f ≫ g = 0)
    (a b : Stacks.AlgebraicGeometry.Space.stalkSet p (L.val.presheaf ⋙ forget AddCommGrpCat.{m})) :
    Stacks.AlgebraicGeometry.Space.moduleStalkSetMap B S hS X p g (Stacks.AlgebraicGeometry.Space.moduleStalkSetMap B S hS X p f a) =
      Stacks.AlgebraicGeometry.Space.moduleStalkSetMap B S hS X p g (Stacks.AlgebraicGeometry.Space.moduleStalkSetMap B S hS X p f b) := by
  set T := Stacks.AlgebraicGeometry.Space.moduleStalkSetFunctor.{u, m} B S hS X p
  change (T.map f ≫ T.map g) a = (T.map f ≫ T.map g) b
  rw [← Functor.map_comp, h]
  exact Stacks.AlgebraicGeometry.Space.moduleStalkSetMap_zero_eq B S hS X p a b

/-- A monomorphism of `𝒪_X`-modules is injective on the set-valued stalk at every geometric
point, the stalk functor being left exact. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.injective_moduleStalkSetMap_of_mono (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (p : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS X.obj) {M N : Stacks.AlgebraicGeometry.Space.Modules.{u, m} B S hS X.obj X.property} (φ : M ⟶ N)
    [Mono φ] : Function.Injective (Stacks.AlgebraicGeometry.Space.moduleStalkSetMap B S hS X p φ) := by
  have := Stacks.AlgebraicGeometry.Space.preservesFiniteLimits_moduleStalkSetFunctor.{u, m} B S hS X p
  exact (mono_iff_injective ((Stacks.AlgebraicGeometry.Space.moduleStalkSetFunctor.{u, m} B S hS X p).map φ)).1 inferInstance

/-- **An epimorphism of `𝒪_X`-modules is surjective on the set-valued stalk at every geometric
point.**  An epimorphism of sheaves of modules is locally surjective on underlying abelian
sheaves, and local surjectivity is detected on geometric stalks by Stacks 04K5. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.surjective_moduleStalkSetMap_of_epi (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (p : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS X.obj) {M N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property} (φ : M ⟶ N)
    [Epi φ] : Function.Surjective (Stacks.AlgebraicGeometry.Space.moduleStalkSetMap B S hS X p φ) := by
  let R := Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property).O
  let A := SheafOfModules.toSheaf.{u} R
  let T := A ⋙ sheafCompose (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj) (forget AddCommGrpCat.{u})
  have : PreservesFiniteColimits A := PreservesColimitsOfSize.preservesFiniteColimits A
  exact (Stacks.AlgebraicGeometry.Space.surjective_iff_stalkSetMap_surjective B S hS X.obj X.property (T.map φ)).1
    ((Presheaf.isLocallySurjective_iff_whisker_forget (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
      (A.map φ).hom).1 ((Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat (A.map φ)).2
        inferInstance)) p

/-- If a morphism of `𝒪_X`-modules is injective on the set-valued stalk at a geometric point,
the stalk of its kernel at that point is a subsingleton. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.subsingleton_moduleStalkSet_kernel_of_injective (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (p : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS X.obj) {M N : Stacks.AlgebraicGeometry.Space.Modules.{u, m} B S hS X.obj X.property} (φ : M ⟶ N)
    (hinj : Function.Injective (Stacks.AlgebraicGeometry.Space.moduleStalkSetMap B S hS X p φ)) :
    Subsingleton (Stacks.AlgebraicGeometry.Space.stalkSet p ((kernel φ).val.presheaf ⋙ forget AddCommGrpCat.{m})) := by
  refine ⟨fun a b => Stacks.AlgebraicGeometry.Space.injective_moduleStalkSetMap_of_mono B S hS X p (kernel.ι φ)
    (hinj (Stacks.AlgebraicGeometry.Space.moduleStalkSetMap_comp_eq_of_comp_eq_zero B S hS X p (kernel.condition φ) a b))⟩

/-- If a morphism of `𝒪_X`-modules is surjective on the set-valued stalk at a geometric point,
the stalk of its cokernel at that point is a subsingleton. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.subsingleton_moduleStalkSet_cokernel_of_surjective (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (p : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS X.obj) {M N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property} (φ : M ⟶ N)
    (hsurj : Function.Surjective (Stacks.AlgebraicGeometry.Space.moduleStalkSetMap B S hS X p φ)) :
    Subsingleton (Stacks.AlgebraicGeometry.Space.stalkSet p ((cokernel φ).val.presheaf ⋙ forget AddCommGrpCat.{u})) := by
  have hπ := Stacks.AlgebraicGeometry.Space.surjective_moduleStalkSetMap_of_epi B S hS X p (cokernel.π φ)
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := hπ.comp hsurj a
  obtain ⟨b, rfl⟩ := hπ.comp hsurj b
  exact Stacks.AlgebraicGeometry.Space.moduleStalkSetMap_comp_eq_of_comp_eq_zero B S hS X p (cokernel.condition φ) a b

/-! ### Finite type from coherence -/

/-- An `𝒪_X`-module coherent on the small étale site is of finite type on that site, by
Stacks 03DL(8) and the passage from the sectionwise to the categorical form of Stacks
03DL(5). -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isFiniteTypeOnSite_of_isCoherentOnSite (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) [Stacks.SheafOfModules.IsCoherentOnSite M] :
    Stacks.SheafOfModules.IsFiniteTypeOnSite M :=
  Stacks.SheafOfModules.isFiniteTypeOnSite_of_presheaf_isFiniteType M
    Stacks.SheafOfModules.IsCoherentOnSite.isFiniteType

/-- The kernel of a morphism of `𝒪_X`-modules coherent on the small étale site is of finite
type on that site: it is coherent by Stacks 01BY(3), and a coherent module is of finite type. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isFiniteTypeOnSite_kernel (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    {M N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property} [Stacks.SheafOfModules.IsCoherentOnSite M]
    [Stacks.SheafOfModules.IsCoherentOnSite N] (φ : M ⟶ N) :
    Stacks.SheafOfModules.IsFiniteTypeOnSite (kernel φ) :=
  have := Stacks.SheafOfModules.isCoherentOnSite_kernel
    ‹Stacks.SheafOfModules.IsCoherentOnSite M› ‹Stacks.SheafOfModules.IsCoherentOnSite N› φ
  Stacks.AlgebraicGeometry.Space.isFiniteTypeOnSite_of_isCoherentOnSite B S hS X (kernel φ)

/-- The cokernel of a morphism of `𝒪_X`-modules coherent on the small étale site is of finite
type on that site: it is coherent by Stacks 01BY(3), and a coherent module is of finite type. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isFiniteTypeOnSite_cokernel (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    {M N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property} [Stacks.SheafOfModules.IsCoherentOnSite M]
    [Stacks.SheafOfModules.IsCoherentOnSite N] (φ : M ⟶ N) :
    Stacks.SheafOfModules.IsFiniteTypeOnSite (cokernel φ) :=
  have := Stacks.SheafOfModules.isCoherentOnSite_cokernel φ
    ‹Stacks.SheafOfModules.IsCoherentOnSite M› ‹Stacks.SheafOfModules.IsCoherentOnSite N›
  Stacks.AlgebraicGeometry.Space.isFiniteTypeOnSite_of_isCoherentOnSite B S hS X (cokernel φ)

/-! ### Transport of exactness to an open subspace -/

/-- A morphism of `𝒪_X`-modules whose kernel vanishes on an open subspace restricts to a
monomorphism there: étale restriction of modules is left exact, so it carries the kernel of the
morphism to the kernel of its restriction. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.mono_restrictToOpenPoints_map_of_isZero_kernel (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (W : Set (Stacks.AlgebraicGeometry.Space.points B S hS X.obj)) (hW : IsOpen W)
    {M N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property} (φ : M ⟶ N)
    (h : IsZero ((Stacks.AlgebraicGeometry.Space.restrictToOpenPoints.{u, u} B S hS X W hW).obj (kernel φ))) :
    Mono ((Stacks.AlgebraicGeometry.Space.restrictToOpenPoints.{u, u} B S hS X W hW).map φ) := by
  have : PreservesFiniteLimits (Stacks.AlgebraicGeometry.Space.restrictToOpenPoints.{u, u} B S hS X W hW) :=
    Stacks.AlgebraicGeometry.Space.preservesFiniteLimits_etaleModulePullback B S hS (Stacks.AlgebraicGeometry.Space.openPointsSubspaceHom B S hS X W hW)
      (Stacks.AlgebraicGeometry.Space.isEtale_openPointsSubspaceHom B S hS X W hW)
  have hz : IsZero (kernel ((Stacks.AlgebraicGeometry.Space.restrictToOpenPoints.{u, u} B S hS X W hW).map φ)) :=
    (Iso.isZero_iff (PreservesKernel.iso (Stacks.AlgebraicGeometry.Space.restrictToOpenPoints.{u, u} B S hS X W hW) φ)).1 h
  exact Preadditive.mono_of_kernel_zero (hz.eq_of_src _ _)

/-- A morphism of `𝒪_X`-modules whose cokernel vanishes on an open subspace restricts to an
epimorphism there: étale restriction of modules is right exact, so it carries the cokernel of
the morphism to the cokernel of its restriction. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.epi_restrictToOpenPoints_map_of_isZero_cokernel (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (W : Set (Stacks.AlgebraicGeometry.Space.points B S hS X.obj)) (hW : IsOpen W)
    {M N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property} (φ : M ⟶ N)
    (h : IsZero ((Stacks.AlgebraicGeometry.Space.restrictToOpenPoints.{u, u} B S hS X W hW).obj (cokernel φ))) :
    Epi ((Stacks.AlgebraicGeometry.Space.restrictToOpenPoints.{u, u} B S hS X W hW).map φ) := by
  have : PreservesFiniteColimits (Stacks.AlgebraicGeometry.Space.restrictToOpenPoints.{u, u} B S hS X W hW) :=
    Stacks.AlgebraicGeometry.Space.preservesFiniteColimits_etaleModulePullback B S hS (Stacks.AlgebraicGeometry.Space.openPointsSubspaceHom B S hS X W hW)
      (Stacks.AlgebraicGeometry.Space.isEtale_openPointsSubspaceHom B S hS X W hW)
  have hz : IsZero (cokernel ((Stacks.AlgebraicGeometry.Space.restrictToOpenPoints.{u, u} B S hS X W hW).map φ)) :=
    (Iso.isZero_iff (PreservesCokernel.iso (Stacks.AlgebraicGeometry.Space.restrictToOpenPoints.{u, u} B S hS X W hW) φ)).1 h
  exact Preadditive.epi_of_cokernel_zero (hz.eq_of_tgt _ _)

/-- Two `𝒪_X`-modules of finite type whose stalks at a geometric point both vanish vanish on a
single open subspace containing the image of that point: the complement of the union of their
supports, which is closed by Stacks 07TZ. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.exists_isOpen_isZero_restrictToOpenPoints_pair (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (M N : Stacks.AlgebraicGeometry.Space.Modules.{u, m} B S hS X.obj X.property) [Stacks.SheafOfModules.IsFiniteTypeOnSite M]
    [Stacks.SheafOfModules.IsFiniteTypeOnSite N]
    (x : Stacks.AlgebraicGeometry.Space.points B S hS X.obj) (p : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS X.obj) (hp : p.LiesOver x)
    (hM : Subsingleton (Stacks.AlgebraicGeometry.Space.stalkSet p (M.val.presheaf ⋙ forget AddCommGrpCat.{m})))
    (hN : Subsingleton (Stacks.AlgebraicGeometry.Space.stalkSet p (N.val.presheaf ⋙ forget AddCommGrpCat.{m}))) :
    ∃ (W : Set (Stacks.AlgebraicGeometry.Space.points B S hS X.obj)) (hW : IsOpen W), x ∈ W ∧
      IsZero ((Stacks.AlgebraicGeometry.Space.restrictToOpenPoints.{u, m} B S hS X W hW).obj M) ∧
      IsZero ((Stacks.AlgebraicGeometry.Space.restrictToOpenPoints.{u, m} B S hS X W hW).obj N) := by
  have hcM : IsClosed (Stacks.AlgebraicGeometry.Space.supportOfSheaf B S hS X.obj ((SheafOfModules.toSheaf _).obj M)) :=
    Stacks.AlgebraicGeometry.Space.isClosed_supportOfSheaf_of_isFiniteTypeOnSite B S hS X.obj X.property M
  have hcN : IsClosed (Stacks.AlgebraicGeometry.Space.supportOfSheaf B S hS X.obj ((SheafOfModules.toSheaf _).obj N)) :=
    Stacks.AlgebraicGeometry.Space.isClosed_supportOfSheaf_of_isFiniteTypeOnSite B S hS X.obj X.property N
  refine ⟨(Stacks.AlgebraicGeometry.Space.supportOfSheaf B S hS X.obj ((SheafOfModules.toSheaf _).obj M) ∪
    Stacks.AlgebraicGeometry.Space.supportOfSheaf B S hS X.obj ((SheafOfModules.toSheaf _).obj N))ᶜ,
    (hcM.union hcN).isOpen_compl, ?_, ?_, ?_⟩
  · rintro (h | h)
    · exact Stacks.AlgebraicGeometry.Space.notMem_supportOfSheaf_of_subsingleton_stalkSet B S hS X _ x p hp hM h
    · exact Stacks.AlgebraicGeometry.Space.notMem_supportOfSheaf_of_subsingleton_stalkSet B S hS X _ x p hp hN h
  · exact Stacks.AlgebraicGeometry.Space.isZero_restrictToOpenPoints_of_disjoint_supportOfSheaf B S hS X M _ _
      (Set.eq_empty_of_forall_notMem fun _ hz => hz.1 (Or.inl hz.2))
  · exact Stacks.AlgebraicGeometry.Space.isZero_restrictToOpenPoints_of_disjoint_supportOfSheaf B S hS X N _ _
      (Set.eq_empty_of_forall_notMem fun _ hz => hz.1 (Or.inr hz.2))

/-! ### Stacks 07UF -/

/-- **Stacks 07UF, part (1).**  A coherent `𝒪_X`-module whose stalk at a geometric point `x̄`
vanishes vanishes on an open subspace of `X` containing the image of `x̄`.

The locally Noetherian hypothesis of the cited statement is not used: the support of a module of
finite type is closed by Stacks 07TZ on any algebraic space, so the statement here is a strict
generalisation. -/
@[stacks 07UF "part (1)"]
theorem _root_.Stacks.AlgebraicGeometry.Space.exists_isOpen_isZero_restrictToOpenPoints_of_isCoherent (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) [Stacks.AlgebraicGeometry.Space.IsCoherent B S hS X.obj X.property M]
    (x : Stacks.AlgebraicGeometry.Space.points B S hS X.obj) (p : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS X.obj) (hp : p.LiesOver x)
    (hstalk : Subsingleton (Stacks.AlgebraicGeometry.Space.stalkSet p (M.val.presheaf ⋙ forget AddCommGrpCat.{u}))) :
    ∃ (W : Set (Stacks.AlgebraicGeometry.Space.points B S hS X.obj)) (hW : IsOpen W), x ∈ W ∧
      IsZero ((Stacks.AlgebraicGeometry.Space.restrictToOpenPoints.{u, u} B S hS X W hW).obj M) :=
  have := Stacks.AlgebraicGeometry.Space.isFiniteTypeOnSite_of_isCoherentOnSite B S hS X M
  Stacks.AlgebraicGeometry.Space.exists_isOpen_isZero_restrictToOpenPoints B S hS X M x p hp hstalk

/-- **Stacks 07UF, part (2).**  A morphism of coherent `𝒪_X`-modules injective on the stalk at a
geometric point `x̄` is a monomorphism after restriction to an open subspace of `X` containing
the image of `x̄`.

The kernel is coherent on the small étale site, hence of finite type, and its stalk at `x̄`
vanishes; part (1) applies to it, and étale restriction is left exact.  The locally Noetherian
hypothesis of the cited statement is not used. -/
@[stacks 07UF "part (2)"]
theorem _root_.Stacks.AlgebraicGeometry.Space.exists_isOpen_mono_restrictToOpenPoints_map (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    {M N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property} [Stacks.AlgebraicGeometry.Space.IsCoherent B S hS X.obj X.property M]
    [Stacks.AlgebraicGeometry.Space.IsCoherent B S hS X.obj X.property N] (φ : M ⟶ N)
    (x : Stacks.AlgebraicGeometry.Space.points B S hS X.obj) (p : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS X.obj) (hp : p.LiesOver x)
    (hinj : Function.Injective (Stacks.AlgebraicGeometry.Space.moduleStalkSetMap B S hS X p φ)) :
    ∃ (W : Set (Stacks.AlgebraicGeometry.Space.points B S hS X.obj)) (hW : IsOpen W), x ∈ W ∧
      Mono ((Stacks.AlgebraicGeometry.Space.restrictToOpenPoints.{u, u} B S hS X W hW).map φ) := by
  have := Stacks.AlgebraicGeometry.Space.isFiniteTypeOnSite_kernel B S hS X φ
  obtain ⟨W, hW, hxW, hzero⟩ :=
    Stacks.AlgebraicGeometry.Space.exists_isOpen_isZero_restrictToOpenPoints B S hS X (kernel φ) x p hp
      (Stacks.AlgebraicGeometry.Space.subsingleton_moduleStalkSet_kernel_of_injective B S hS X p φ hinj)
  exact ⟨W, hW, hxW, Stacks.AlgebraicGeometry.Space.mono_restrictToOpenPoints_map_of_isZero_kernel B S hS X W hW φ hzero⟩

/-- **Stacks 07UF, part (3).**  A morphism of coherent `𝒪_X`-modules surjective on the stalk at
a geometric point `x̄` is an epimorphism after restriction to an open subspace of `X` containing
the image of `x̄`.

The cokernel is coherent on the small étale site, hence of finite type, and its stalk at `x̄`
vanishes; part (1) applies to it, and étale restriction is right exact.  The locally Noetherian
hypothesis of the cited statement is not used. -/
@[stacks 07UF "part (3)"]
theorem _root_.Stacks.AlgebraicGeometry.Space.exists_isOpen_epi_restrictToOpenPoints_map (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    {M N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property} [Stacks.AlgebraicGeometry.Space.IsCoherent B S hS X.obj X.property M]
    [Stacks.AlgebraicGeometry.Space.IsCoherent B S hS X.obj X.property N] (φ : M ⟶ N)
    (x : Stacks.AlgebraicGeometry.Space.points B S hS X.obj) (p : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS X.obj) (hp : p.LiesOver x)
    (hsurj : Function.Surjective (Stacks.AlgebraicGeometry.Space.moduleStalkSetMap B S hS X p φ)) :
    ∃ (W : Set (Stacks.AlgebraicGeometry.Space.points B S hS X.obj)) (hW : IsOpen W), x ∈ W ∧
      Epi ((Stacks.AlgebraicGeometry.Space.restrictToOpenPoints.{u, u} B S hS X W hW).map φ) := by
  have := Stacks.AlgebraicGeometry.Space.isFiniteTypeOnSite_cokernel B S hS X φ
  obtain ⟨W, hW, hxW, hzero⟩ :=
    Stacks.AlgebraicGeometry.Space.exists_isOpen_isZero_restrictToOpenPoints B S hS X (cokernel φ) x p hp
      (Stacks.AlgebraicGeometry.Space.subsingleton_moduleStalkSet_cokernel_of_surjective B S hS X p φ hsurj)
  exact ⟨W, hW, hxW, Stacks.AlgebraicGeometry.Space.epi_restrictToOpenPoints_map_of_isZero_cokernel B S hS X W hW φ hzero⟩

/-- **Stacks 07UF, part (4).**  A morphism of coherent `𝒪_X`-modules bijective on the stalk at a
geometric point `x̄` becomes an isomorphism after restriction to an open subspace of `X`
containing the image of `x̄`.

Kernel and cokernel are both of finite type with vanishing stalk at `x̄`, so both vanish on the
complement of the union of their two closed supports; there the restriction is both a
monomorphism and an epimorphism.  The locally Noetherian hypothesis of the cited statement is
not used. -/
@[stacks 07UF "part (4)"]
theorem _root_.Stacks.AlgebraicGeometry.Space.exists_isOpen_isIso_restrictToOpenPoints_map (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    {M N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property} [Stacks.AlgebraicGeometry.Space.IsCoherent B S hS X.obj X.property M]
    [Stacks.AlgebraicGeometry.Space.IsCoherent B S hS X.obj X.property N] (φ : M ⟶ N)
    (x : Stacks.AlgebraicGeometry.Space.points B S hS X.obj) (p : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS X.obj) (hp : p.LiesOver x)
    (hbij : Function.Bijective (Stacks.AlgebraicGeometry.Space.moduleStalkSetMap B S hS X p φ)) :
    ∃ (W : Set (Stacks.AlgebraicGeometry.Space.points B S hS X.obj)) (hW : IsOpen W), x ∈ W ∧
      IsIso ((Stacks.AlgebraicGeometry.Space.restrictToOpenPoints.{u, u} B S hS X W hW).map φ) := by
  have := Stacks.AlgebraicGeometry.Space.isFiniteTypeOnSite_kernel B S hS X φ
  have := Stacks.AlgebraicGeometry.Space.isFiniteTypeOnSite_cokernel B S hS X φ
  obtain ⟨W, hW, hxW, hk, hc⟩ :=
    Stacks.AlgebraicGeometry.Space.exists_isOpen_isZero_restrictToOpenPoints_pair B S hS X (kernel φ) (cokernel φ) x p hp
      (Stacks.AlgebraicGeometry.Space.subsingleton_moduleStalkSet_kernel_of_injective B S hS X p φ hbij.1)
      (Stacks.AlgebraicGeometry.Space.subsingleton_moduleStalkSet_cokernel_of_surjective B S hS X p φ hbij.2)
  have := Stacks.AlgebraicGeometry.Space.mono_restrictToOpenPoints_map_of_isZero_kernel B S hS X W hW φ hk
  have := Stacks.AlgebraicGeometry.Space.epi_restrictToOpenPoints_map_of_isZero_cokernel B S hS X W hW φ hc
  exact ⟨W, hW, hxW, isIso_of_mono_of_epi _⟩

end AlgebraicGeometry.Space

end
