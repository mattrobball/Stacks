module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstantModuleSheafSliceSections
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleModuleSheafification
public import StacksFrontier.AlgebraicGeometry.Topologies.Etale.IrreducibleOpenSubobject
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocallyConstantSerreClass
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant

/-!
# A subsheaf of a constant sheaf of modules is constant on an étale neighbourhood

Let `Y` be an irreducible locally Noetherian scheme in a big étale site, let `Λ` be a Noetherian
ring, let `M` be a finitely generated `Λ`-module and let `G` be a sheaf of `Λ`-modules on the
small étale site of `Y` with a monomorphism `j : G ⟶ M̲` into the constant sheaf on `M`. Then
there is an object `U₀` of the small étale site of `Y`, with nonempty underlying scheme, and a
finitely generated submodule `N ≤ M` such that the restriction of `G` to the localized site at
`U₀` is the constant sheaf on `N`.

The argument replaces the generic-stalk computation of Stacks 09BG by a maximality argument,
which is what makes it elementary. For an object `U` whose underlying scheme is irreducible the
canonical map `M ⟶ M̲(U)` is bijective
(`AlgebraicGeometry.SmallEtale.bijective_toSheafify_const_app_of_irreducibleSpace`), so the
sections of `G` over `U` cut out a submodule `constSections U ≤ M`: the constants which are
already sections of `G` there. That submodule only grows as `U` shrinks, and `M` is a Noetherian
module, so some irreducible `U₀` makes it maximal. Put `N := constSections U₀`.

On the localized site at `U₀` the inclusion of `N` is then an isomorphism onto `G`, and this is
checked by local bijectivity rather than on a stalk.

* *Local injectivity* is formal: the comparison composed with the map into `M̲` is the constant
  sheaf on the injection `N ⟶ M`, which is locally injective.
* *Local surjectivity* is the maximality. A section of `G` over an object `W` of the localized
  site is, on a covering, the image of a constant `a ∈ M`; if `W` is nonempty it contains an
  irreducible open subobject `W'` lying over `U₀`
  (`AlgebraicGeometry.SmallEtale.exists_irreducibleSpace_openObj`), and `a ∈ constSections W'`,
  which equals `N` by maximality. The section is then the image of `a` because the map into `M̲`
  is injective on sections. On a sheaf theoretically empty `W` the empty sieve covers, so there
  is nothing to check.

Only finitely many elements of `M` ever have to be realised at once — in fact only one at a time
— so no filtered-colimit lifting and no finite presentation of `M` is needed.

## Main definitions

* `AlgebraicGeometry.constSections` — the constants of `M` which over an object of the small
  étale site are already the image of a section of `G`.
* `AlgebraicGeometry.sliceConst`, `AlgebraicGeometry.sliceHom`, `AlgebraicGeometry.sliceCompare`
  — the three morphisms of the localized site at `U₀` the argument is phrased with.

## Main results

* `AlgebraicGeometry.exists_maximal_constSections` — maximality of the realised constants over
  some irreducible object.
* `AlgebraicGeometry.isLocallyInjective_sliceCompare` and
  `AlgebraicGeometry.isLocallySurjective_sliceCompare` — the two halves of local bijectivity.
* `AlgebraicGeometry.exists_constantSheafIso_overPullback_of_mono` — the restriction of `G` to
  the localized site at some nonempty `U₀` is the constant sheaf on a finitely generated `N`.

## Implementation notes

The conclusion is stated in the shape `Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant` asks of
a trivializing object, namely an isomorphism of the constant sheaf on the localized site at `U₀`
with the restriction of `G` there. The translation to an isomorphism on the small étale site of
the scheme `U₀` is
`AlgebraicGeometry.nonempty_constantSheafIso_over_iff` and is not performed here.

Stacks 09BG identifies a sheaf squeezed between two constant sheaves on an irreducible scheme,
with prescribed generic stalk, with the smaller constant sheaf. The statement proved here is
different: it asserts the *existence* of the neighbourhood `U₀` and of the module `N`, and it is
an input to Stacks 09BH (3).

## References

* [Stacks Project, Tag 09BG](https://stacks.math.columbia.edu/tag/09BG)
* [Stacks Project, Tag 09BH](https://stacks.math.columbia.edu/tag/09BH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

open Stacks.ConstantSheaf

/-- `Stacks.ConstantSheaf.hasSheafify_over_moduleCat` with its universes pinned to the small
étale site and the coefficient universe `u + 1`; instance search leaves the constraint
`max (u + 1) u ?x =?= u + 1` stuck. -/
theorem _root_.Stacks.AlgebraicGeometry.SmallEtale.hasSheafify_over_moduleCat_succ (B : Stacks.AlgebraicGeometry.BigEtaleSite.{u}) (Y : B.Scheme)
    (Λ : Type (u + 1)) [CommRing Λ] (U : Stacks.AlgebraicGeometry.SmallEtale B Y.obj Y.property) :
    HasSheafify ((Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property).over U) (ModuleCat.{u + 1} Λ) :=
  hasSheafify_over_moduleCat.{u + 1, u, u + 1, u + 1} _ Λ U

attribute [local instance high] Stacks.AlgebraicGeometry.SmallEtale.hasSheafify_over_moduleCat_succ

variable (B : Stacks.AlgebraicGeometry.BigEtaleSite.{u}) (Y : B.Scheme) (Λ : Type (u + 1)) [CommRing Λ]

variable (M : ModuleCat.{u + 1} Λ)
  {G : Sheaf (Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property) (ModuleCat.{u + 1} Λ)}
  (j : G ⟶ (constantSheaf (Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property)
    (ModuleCat.{u + 1} Λ)).obj M)

/-- The constants of `M` which over `U` are the image of a section of `G`. -/
def _root_.Stacks.AlgebraicGeometry.constSections (U : Stacks.AlgebraicGeometry.SmallEtale B Y.obj Y.property) : Submodule Λ M :=
  Submodule.comap ((toSheafify (Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property)
      ((Functor.const (Stacks.AlgebraicGeometry.SmallEtale B Y.obj Y.property)ᵒᵖ).obj M)).app (op U)).hom
    (LinearMap.range (j.hom.app (op U)).hom)

/-- A constant `a` lies in `constSections U` exactly when some section of `G` over `U` maps to
the image of `a` in the sections of the constant sheaf. -/
theorem _root_.Stacks.AlgebraicGeometry.mem_constSections_iff (U : Stacks.AlgebraicGeometry.SmallEtale B Y.obj Y.property) (a : M) :
    a ∈ Stacks.AlgebraicGeometry.constSections B Y Λ M j U ↔ ∃ g : G.obj.obj (op U), j.hom.app (op U) g =
      (toSheafify (Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property)
        ((Functor.const (Stacks.AlgebraicGeometry.SmallEtale B Y.obj Y.property)ᵒᵖ).obj M)).app (op U) a :=
  Iff.rfl

/-- The canonical map from `M` to the sections of the constant sheaf commutes with restriction,
the constant presheaf having identity restriction maps. -/
theorem _root_.Stacks.AlgebraicGeometry.toSheafify_const_restrict {U U' : Stacks.AlgebraicGeometry.SmallEtale B Y.obj Y.property} (k : U' ⟶ U)
    (a : M) :
    ((constantSheaf (Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property)
          (ModuleCat.{u + 1} Λ)).obj M).obj.map k.op
        ((toSheafify (Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property)
          ((Functor.const (Stacks.AlgebraicGeometry.SmallEtale B Y.obj Y.property)ᵒᵖ).obj M)).app (op U) a) =
      (toSheafify (Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property)
        ((Functor.const (Stacks.AlgebraicGeometry.SmallEtale B Y.obj Y.property)ᵒᵖ).obj M)).app (op U') a :=
  (NatTrans.naturality_apply (toSheafify (Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property)
    ((Functor.const (Stacks.AlgebraicGeometry.SmallEtale B Y.obj Y.property)ᵒᵖ).obj M)) k.op a).symm

/-- Constants realised over an object are realised over any object above it. -/
theorem _root_.Stacks.AlgebraicGeometry.constSections_le {U U' : Stacks.AlgebraicGeometry.SmallEtale B Y.obj Y.property} (k : U' ⟶ U) :
    Stacks.AlgebraicGeometry.constSections B Y Λ M j U ≤ Stacks.AlgebraicGeometry.constSections B Y Λ M j U' := by
  intro a ha
  rw [Stacks.AlgebraicGeometry.mem_constSections_iff] at ha ⊢
  obtain ⟨g, hg⟩ := ha
  refine ⟨G.obj.map k.op g, ?_⟩
  rw [NatTrans.naturality_apply j.hom k.op g, hg, Stacks.AlgebraicGeometry.toSheafify_const_restrict]

/-- **A maximal object for the constants realised over it.** Among the irreducible objects of
the small étale site of an irreducible scheme there is one over which the realised constants
form a maximal submodule of `M`; this uses that `M` is a Noetherian module. -/
theorem _root_.Stacks.AlgebraicGeometry.exists_maximal_constSections [IsNoetherianRing Λ] (hM : ModuleCat.isFG Λ M)
    [IrreducibleSpace Y.obj] :
    ∃ U₀ : Stacks.AlgebraicGeometry.SmallEtale B Y.obj Y.property,
      IrreducibleSpace ((Stacks.AlgebraicGeometry.SmallEtale.toScheme B Y.obj Y.property).obj U₀) ∧
      ∀ U : Stacks.AlgebraicGeometry.SmallEtale B Y.obj Y.property,
        IrreducibleSpace ((Stacks.AlgebraicGeometry.SmallEtale.toScheme B Y.obj Y.property).obj U) →
        ¬ Stacks.AlgebraicGeometry.constSections B Y Λ M j U₀ < Stacks.AlgebraicGeometry.constSections B Y Λ M j U := by
  have hfin : Module.Finite Λ M := hM
  have hfinal : IrreducibleSpace ((Stacks.AlgebraicGeometry.SmallEtale.toScheme B Y.obj Y.property).obj
      (Stacks.AlgebraicGeometry.SmallEtale.final B Y.obj Y.property)) := ‹IrreducibleSpace Y.obj›
  obtain ⟨P, ⟨U₀, hU₀, hP⟩, hmax⟩ :=
    set_has_maximal_iff_noetherian.mpr inferInstance
      {P : Submodule Λ M | ∃ U : Stacks.AlgebraicGeometry.SmallEtale B Y.obj Y.property,
        IrreducibleSpace ((Stacks.AlgebraicGeometry.SmallEtale.toScheme B Y.obj Y.property).obj U) ∧
          P = Stacks.AlgebraicGeometry.constSections B Y Λ M j U}
      ⟨_, _, hfinal, rfl⟩
  exact ⟨U₀, hU₀, fun U hU => hP ▸ hmax _ ⟨U, hU, rfl⟩⟩

/-- Pointwise form of an equation `f ≫ g = h` of morphisms of modules. -/
private theorem _root_.Stacks.AlgebraicGeometry.apply_comp_eq_of_comp_eq {R : Type (u + 1)} [CommRing R]
    {X Y Z : ModuleCat.{u + 1} R} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (e : f ≫ g = h) (x : X) :
    g (f x) = h x :=
  (ConcreteCategory.comp_apply f g x).symm.trans (ConcreteCategory.congr_hom e x)

section Slice

variable (U₀ : Stacks.AlgebraicGeometry.SmallEtale B Y.obj Y.property)

/-- The comparison of the constant sheaf on the slice site at `U₀` with the restriction of the
constant sheaf. -/
abbrev _root_.Stacks.AlgebraicGeometry.sliceConst : (constantSheaf ((Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property).over U₀)
      (ModuleCat.{u + 1} Λ)).obj M ≅
    ((Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property).overPullback (ModuleCat.{u + 1} Λ) U₀).obj
      ((constantSheaf (Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property) (ModuleCat.{u + 1} Λ)).obj M) :=
  (overPullbackConstantSheafIso (Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property)
    (ModuleCat.{u + 1} Λ) U₀).app M

/-- The restriction to the slice site at `U₀` of a map into a constant sheaf, read as a map into
the constant sheaf of the slice site. -/
abbrev _root_.Stacks.AlgebraicGeometry.sliceHom :
    ((Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property).overPullback (ModuleCat.{u + 1} Λ) U₀).obj G ⟶
      (constantSheaf ((Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property).over U₀)
        (ModuleCat.{u + 1} Λ)).obj M :=
  ((Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property).overPullback (ModuleCat.{u + 1} Λ) U₀).map j ≫
    (Stacks.AlgebraicGeometry.sliceConst B Y Λ M U₀).inv

/-- The comparison carries the slice-relative map into the constant sheaf back to the original
map. -/
theorem _root_.Stacks.AlgebraicGeometry.sliceConst_sliceHom_app (W : Over U₀) (g : G.obj.obj (op W.left)) :
    (Stacks.AlgebraicGeometry.sliceConst B Y Λ M U₀).hom.hom.app (op W)
        ((Stacks.AlgebraicGeometry.sliceHom B Y Λ M j U₀).hom.app (op W) g) = j.hom.app (op W.left) g := by
  have e0 : Stacks.AlgebraicGeometry.sliceHom B Y Λ M j U₀ ≫ (Stacks.AlgebraicGeometry.sliceConst B Y Λ M U₀).hom =
      ((Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property).overPullback (ModuleCat.{u + 1} Λ) U₀).map j := by
    simp [Stacks.AlgebraicGeometry.sliceHom]
  have e1 : (Stacks.AlgebraicGeometry.sliceHom B Y Λ M j U₀).hom.app (op W) ≫
      (Stacks.AlgebraicGeometry.sliceConst B Y Λ M U₀).hom.hom.app (op W) =
      (((Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property).overPullback
        (ModuleCat.{u + 1} Λ) U₀).map j).hom.app (op W) := by
    rw [← e0]
    rfl
  exact (ConcreteCategory.comp_apply _ _ g).symm.trans (ConcreteCategory.congr_hom e1 g)

/-- The comparison carries the canonical map from `M` on the slice site to the canonical map on
the small étale site. -/
theorem _root_.Stacks.AlgebraicGeometry.sliceConst_toSheafify_app (W : Over U₀) (a : M) :
    (Stacks.AlgebraicGeometry.sliceConst B Y Λ M U₀).hom.hom.app (op W)
        ((toSheafify ((Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property).over U₀)
          ((Functor.const (Over U₀)ᵒᵖ).obj M)).app (op W) a) =
      (toSheafify (Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property)
        ((Functor.const (Stacks.AlgebraicGeometry.SmallEtale B Y.obj Y.property)ᵒᵖ).obj M)).app (op W.left) a :=
  Stacks.AlgebraicGeometry.apply_comp_eq_of_comp_eq
    (Stacks.ConstantSheaf.toSheafify_overPullbackConstantSheafIso_app
      (Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property) (ModuleCat.{u + 1} Λ) U₀ M (op W)) a

/-- If `j` is injective on sections over every object, then so is its restriction to the slice
site at `U₀`. -/
theorem _root_.Stacks.AlgebraicGeometry.injective_sliceHom_app (hj : ∀ U : Stacks.AlgebraicGeometry.SmallEtale B Y.obj Y.property,
    Function.Injective (j.hom.app (op U))) (W : Over U₀) :
    Function.Injective ((Stacks.AlgebraicGeometry.sliceHom B Y Λ M j U₀).hom.app (op W)) := by
  intro x y hxy
  refine hj W.left ?_
  rw [← Stacks.AlgebraicGeometry.sliceConst_sliceHom_app B Y Λ M j U₀ W x, ← Stacks.AlgebraicGeometry.sliceConst_sliceHom_app B Y Λ M j U₀ W y,
    hxy]

/-- Over an object of the slice site at `U₀`, a section of `G` has constant image `a` exactly
when it does over the underlying object of the small étale site. -/
theorem _root_.Stacks.AlgebraicGeometry.sliceHom_eq_iff_mem_constSections (W : Over U₀) (a : M)
    (g : G.obj.obj (op W.left)) :
    (Stacks.AlgebraicGeometry.sliceHom B Y Λ M j U₀).hom.app (op W) g =
        (toSheafify ((Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property).over U₀)
          ((Functor.const (Over U₀)ᵒᵖ).obj M)).app (op W) a ↔
      j.hom.app (op W.left) g =
        (toSheafify (Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property)
          ((Functor.const (Stacks.AlgebraicGeometry.SmallEtale B Y.obj Y.property)ᵒᵖ).obj M)).app (op W.left) a := by
  have hinj : Function.Injective ((Stacks.AlgebraicGeometry.sliceConst B Y Λ M U₀).hom.hom.app (op W)) :=
    ((ConcreteCategory.isIso_iff_bijective _).1
      (inferInstance : IsIso ((Stacks.AlgebraicGeometry.sliceConst B Y Λ M U₀).hom.hom.app (op W)))).1
  constructor
  · intro h
    rw [← Stacks.AlgebraicGeometry.sliceConst_sliceHom_app B Y Λ M j U₀ W g, h, Stacks.AlgebraicGeometry.sliceConst_toSheafify_app]
  · intro h
    refine hinj ?_
    rwa [Stacks.AlgebraicGeometry.sliceConst_sliceHom_app, Stacks.AlgebraicGeometry.sliceConst_toSheafify_app]

end Slice

section Core

variable [IsNoetherianRing Λ] [IrreducibleSpace Y.obj] [IsLocallyNoetherian Y.obj]

/-- The comparison morphism from the constant sheaf on `N` over the slice site at `U₀`. -/
abbrev _root_.Stacks.AlgebraicGeometry.sliceCompare (U₀ : Stacks.AlgebraicGeometry.SmallEtale B Y.obj Y.property) (NC : ModuleCat.{u + 1} Λ)
    (φ : NC ⟶ G.obj.obj (op U₀)) :
    (constantSheaf ((Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property).over U₀)
        (ModuleCat.{u + 1} Λ)).obj NC ⟶
      ((Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property).overPullback (ModuleCat.{u + 1} Λ) U₀).obj G :=
  ((constantSheafAdj ((Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property).over U₀)
    (ModuleCat.{u + 1} Λ) (Over.mkIdTerminal (X := U₀))).homEquiv NC _).symm φ

omit [IsNoetherianRing Λ] [IrreducibleSpace Y.obj] [IsLocallyNoetherian Y.obj] in
/-- The comparison morphism composed with the map into the constant sheaf on `M` is the constant
sheaf on the inclusion `N ⟶ M`. -/
theorem _root_.Stacks.AlgebraicGeometry.sliceCompare_comp (U₀ : Stacks.AlgebraicGeometry.SmallEtale B Y.obj Y.property) (NC : ModuleCat.{u + 1} Λ)
    (mm : NC ⟶ M) (φ : NC ⟶ G.obj.obj (op U₀))
    (hφ : ∀ n : NC, j.hom.app (op U₀) (φ n) =
      (toSheafify (Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property)
        ((Functor.const (Stacks.AlgebraicGeometry.SmallEtale B Y.obj Y.property)ᵒᵖ).obj M)).app (op U₀) (mm n)) :
    Stacks.AlgebraicGeometry.sliceCompare B Y Λ U₀ NC φ ≫ Stacks.AlgebraicGeometry.sliceHom B Y Λ M j U₀ =
      (constantSheaf ((Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property).over U₀)
        (ModuleCat.{u + 1} Λ)).map mm := by
  refine ((constantSheafAdj ((Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property).over U₀)
    (ModuleCat.{u + 1} Λ) (Over.mkIdTerminal (X := U₀))).homEquiv NC _).injective ?_
  rw [Stacks.ConstantSheaf.constantSheafAdj_homEquiv_apply,
    Stacks.ConstantSheaf.constantSheafAdj_homEquiv_apply,
    ← Stacks.ConstantSheaf.toSheafify_const_naturality_app]
  have hi : (constantSheafAdj ((Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property).over U₀)
      (ModuleCat.{u + 1} Λ) (Over.mkIdTerminal (X := U₀))).homEquiv NC _
      (Stacks.AlgebraicGeometry.sliceCompare B Y Λ U₀ NC φ) = φ := Equiv.apply_symm_apply _ _
  rw [Stacks.ConstantSheaf.constantSheafAdj_homEquiv_apply] at hi
  refine ConcreteCategory.hom_ext _ _ fun n => ?_
  have hin : (Stacks.AlgebraicGeometry.sliceCompare B Y Λ U₀ NC φ).hom.app (op (Over.mk (𝟙 U₀)))
      ((toSheafify ((Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property).over U₀)
        ((Functor.const (Over U₀)ᵒᵖ).obj NC)).app (op (Over.mk (𝟙 U₀))) n) = φ n :=
    Stacks.AlgebraicGeometry.apply_comp_eq_of_comp_eq hi n
  refine (ConcreteCategory.comp_apply _ _ n).trans ?_
  refine Eq.trans (ConcreteCategory.comp_apply
    ((Stacks.AlgebraicGeometry.sliceCompare B Y Λ U₀ NC φ).hom.app (op (Over.mk (𝟙 U₀))))
    ((Stacks.AlgebraicGeometry.sliceHom B Y Λ M j U₀).hom.app (op (Over.mk (𝟙 U₀)))) _) ?_
  rw [hin]
  refine Eq.trans ?_ (ConcreteCategory.comp_apply _ _ n).symm
  exact (Stacks.AlgebraicGeometry.sliceHom_eq_iff_mem_constSections B Y Λ M j U₀ (Over.mk (𝟙 U₀)) (mm n) (φ n)).2 (hφ n)

omit [IsNoetherianRing Λ] [IrreducibleSpace Y.obj] [IsLocallyNoetherian Y.obj] in
/-- The comparison morphism is locally injective, because its composite with the map into the
constant sheaf on `M` is the constant sheaf on an injective map. -/
theorem _root_.Stacks.AlgebraicGeometry.isLocallyInjective_sliceCompare (U₀ : Stacks.AlgebraicGeometry.SmallEtale B Y.obj Y.property)
    (NC : ModuleCat.{u + 1} Λ) (mm : NC ⟶ M) (hminj : Function.Injective mm)
    (φ : NC ⟶ G.obj.obj (op U₀))
    (hφ : ∀ n : NC, j.hom.app (op U₀) (φ n) =
      (toSheafify (Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property)
        ((Functor.const (Stacks.AlgebraicGeometry.SmallEtale B Y.obj Y.property)ᵒᵖ).obj M)).app (op U₀) (mm n)) :
    Presheaf.IsLocallyInjective ((Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property).over U₀)
      (Stacks.AlgebraicGeometry.sliceCompare B Y Λ U₀ NC φ).hom := by
  have hlocComp : Presheaf.IsLocallyInjective ((Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property).over U₀)
      ((Stacks.AlgebraicGeometry.sliceCompare B Y Λ U₀ NC φ).hom ≫ (Stacks.AlgebraicGeometry.sliceHom B Y Λ M j U₀).hom) := by
    have hEq : (Stacks.AlgebraicGeometry.sliceCompare B Y Λ U₀ NC φ).hom ≫ (Stacks.AlgebraicGeometry.sliceHom B Y Λ M j U₀).hom =
        ((presheafToSheaf ((Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property).over U₀)
          (ModuleCat.{u + 1} Λ)).map ((Functor.const (Over U₀)ᵒᵖ).map mm)).hom :=
      congrArg (fun t => t.hom) (Stacks.AlgebraicGeometry.sliceCompare_comp B Y Λ M j U₀ NC mm φ hφ)
    rw [hEq]
    exact (Presheaf.isLocallyInjective_presheafToSheaf_map_iff
      (J := (Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property).over U₀)
      ((Functor.const (Over U₀)ᵒᵖ).map mm)).2
      (Presheaf.isLocallyInjective_of_injective _ _ fun _ => hminj)
  exact Presheaf.isLocallyInjective_of_isLocallyInjective _ (Stacks.AlgebraicGeometry.sliceCompare B Y Λ U₀ NC φ).hom
    (Stacks.AlgebraicGeometry.sliceHom B Y Λ M j U₀).hom

omit [IsNoetherianRing Λ] in
/-- The comparison morphism is locally surjective: a section of `G` over an object of the slice
site has a constant image there, and that constant lies in `N` because the object can be shrunk
to a nonempty irreducible one, over which the realised constants are already `N`. -/
theorem _root_.Stacks.AlgebraicGeometry.isLocallySurjective_sliceCompare
    (U₀ : Stacks.AlgebraicGeometry.SmallEtale B Y.obj Y.property) (NC : ModuleCat.{u + 1} Λ) (mm : NC ⟶ M)
    (φ : NC ⟶ G.obj.obj (op U₀))
    (hφ : ∀ n : NC, j.hom.app (op U₀) (φ n) =
      (toSheafify (Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property)
        ((Functor.const (Stacks.AlgebraicGeometry.SmallEtale B Y.obj Y.property)ᵒᵖ).obj M)).app (op U₀) (mm n))
    (hjinj : ∀ U : Stacks.AlgebraicGeometry.SmallEtale B Y.obj Y.property, Function.Injective (j.hom.app (op U)))
    (hN : ∀ W : Stacks.AlgebraicGeometry.SmallEtale B Y.obj Y.property,
      IrreducibleSpace ((Stacks.AlgebraicGeometry.SmallEtale.toScheme B Y.obj Y.property).obj W) → (W ⟶ U₀) →
      ∀ a : M, a ∈ Stacks.AlgebraicGeometry.constSections B Y Λ M j W → ∃ n : NC, mm n = a) :
    Presheaf.IsLocallySurjective ((Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property).over U₀)
      (Stacks.AlgebraicGeometry.sliceCompare B Y Λ U₀ NC φ).hom := by
  have _ := Stacks.ConstantSheaf.isLocallySurjective_toSheafify_moduleCat.{u, u + 1, u + 1}
    ((Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property).over U₀) Λ ((Functor.const (Over U₀)ᵒᵖ).obj M)
  have hEq : ∀ W : Over U₀, (Stacks.AlgebraicGeometry.sliceCompare B Y Λ U₀ NC φ).hom.app (op W) ≫
      (Stacks.AlgebraicGeometry.sliceHom B Y Λ M j U₀).hom.app (op W) =
      ((constantSheaf ((Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property).over U₀)
        (ModuleCat.{u + 1} Λ)).map mm).hom.app (op W) := fun W => by
    rw [← Stacks.AlgebraicGeometry.sliceCompare_comp B Y Λ M j U₀ NC mm φ hφ]
    rfl
  constructor
  intro V g
  refine ((Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property).over U₀).transitive
    (Presheaf.imageSieve_mem _ (toSheafify ((Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property).over U₀)
      ((Functor.const (Over U₀)ᵒᵖ).obj M)) ((Stacks.AlgebraicGeometry.sliceHom B Y Λ M j U₀).hom.app (op V) g)) _ ?_
  intro W f hf
  obtain ⟨a, ha⟩ := hf
  have hdesc : (Stacks.AlgebraicGeometry.sliceHom B Y Λ M j U₀).hom.app (op W)
      ((((Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property).overPullback
        (ModuleCat.{u + 1} Λ) U₀).obj G).obj.map f.op g) =
      (toSheafify ((Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property).over U₀)
        ((Functor.const (Over U₀)ᵒᵖ).obj M)).app (op W) a :=
    (NatTrans.naturality_apply (Stacks.AlgebraicGeometry.sliceHom B Y Λ M j U₀).hom f.op g).trans ha.symm
  by_cases hW : Nonempty ((Stacks.AlgebraicGeometry.SmallEtale.toScheme B Y.obj Y.property).obj W.left)
  · obtain ⟨w⟩ := hW
    have hmemW : a ∈ Stacks.AlgebraicGeometry.constSections B Y Λ M j W.left :=
      (Stacks.AlgebraicGeometry.mem_constSections_iff B Y Λ M j W.left a).2
        ⟨_, (Stacks.AlgebraicGeometry.sliceHom_eq_iff_mem_constSections B Y Λ M j U₀ W a _).1 hdesc⟩
    obtain ⟨W', hW'c, hW'irr⟩ :=
      Stacks.AlgebraicGeometry.SmallEtale.exists_irreducibleSpace_openObj B Y.obj Y.property W.left w
    have hirr2 : IrreducibleSpace ((Stacks.AlgebraicGeometry.SmallEtale.toScheme B Y.obj Y.property).obj
      (Stacks.AlgebraicGeometry.SmallEtale.openObj W.left W' hW'c)) := hW'irr
    obtain ⟨n, hn⟩ := hN _ hirr2 (Stacks.AlgebraicGeometry.SmallEtale.openObjHom W.left W' hW'c ≫ W.hom) a
      (Stacks.AlgebraicGeometry.constSections_le B Y Λ M j (Stacks.AlgebraicGeometry.SmallEtale.openObjHom W.left W' hW'c) hmemW)
    have h2 : ((constantSheaf ((Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property).over U₀)
          (ModuleCat.{u + 1} Λ)).map mm).hom.app (op W)
        ((toSheafify ((Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property).over U₀)
          ((Functor.const (Over U₀)ᵒᵖ).obj NC)).app (op W) n) =
        (toSheafify ((Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property).over U₀)
          ((Functor.const (Over U₀)ᵒᵖ).obj M)).app (op W) (mm n) :=
      (Stacks.AlgebraicGeometry.apply_comp_eq_of_comp_eq (Stacks.ConstantSheaf.toSheafify_const_naturality_app
        ((Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property).over U₀) (ModuleCat.{u + 1} Λ) mm
        (op W)) n).symm
    have hfmem : (Presheaf.imageSieve (Stacks.AlgebraicGeometry.sliceCompare B Y Λ U₀ NC φ).hom g) f := by
      refine ⟨(toSheafify ((Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property).over U₀)
        ((Functor.const (Over U₀)ᵒᵖ).obj NC)).app (op W) n, ?_⟩
      refine Stacks.AlgebraicGeometry.injective_sliceHom_app B Y Λ M j U₀ hjinj W ?_
      refine Eq.trans ?_ hdesc.symm
      refine ((ConcreteCategory.comp_apply _ _ _).symm.trans
        (ConcreteCategory.congr_hom (hEq W) _)).trans ?_
      rw [h2, hn]
    exact ((Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property).over U₀).superset_covering
      (fun Z k _ => Sieve.downward_closed _ hfmem k)
      (((Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property).over U₀).top_mem W)
  · refine ((Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property).over U₀).superset_covering bot_le ?_
    rw [Stacks.EtaleCohomology.bot_mem_over_iff]
    exact Stacks.EtaleCohomology.bot_mem_topology B Y.property (not_nonempty_iff.mp hW)

/-- **A subsheaf of a constant sheaf of modules becomes constant on an étale neighbourhood.** -/
theorem _root_.Stacks.AlgebraicGeometry.exists_constantSheafIso_overPullback_of_mono (hM : ModuleCat.isFG Λ M) [Mono j] :
    ∃ (U₀ : Stacks.AlgebraicGeometry.SmallEtale B Y.obj Y.property) (N : ModuleCat.{u + 1} Λ),
      Nonempty ((Stacks.AlgebraicGeometry.SmallEtale.toScheme B Y.obj Y.property).obj U₀) ∧ ModuleCat.isFG Λ N ∧
      Nonempty ((constantSheaf ((Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property).over U₀)
          (ModuleCat.{u + 1} Λ)).obj N ≅
        ((Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property).overPullback
          (ModuleCat.{u + 1} Λ) U₀).obj G) := by
  classical
  have hjinj : ∀ U : Stacks.AlgebraicGeometry.SmallEtale B Y.obj Y.property, Function.Injective (j.hom.app (op U)) :=
    fun U => (ModuleCat.mono_iff_injective _).1
      ((NatTrans.mono_iff_mono_app j.hom).1 inferInstance (op U))
  obtain ⟨U₀, hU₀irr, hmax⟩ := Stacks.AlgebraicGeometry.exists_maximal_constSections B Y Λ M j hM
  have hθ := Stacks.AlgebraicGeometry.SmallEtale.bijective_toSheafify_const_app_of_irreducibleSpace B Y.obj Y.property Λ
    M U₀
  have hfin : Module.Finite Λ M := hM
  have hnoe : _root_.IsNoetherian Λ M := inferInstance
  let e := LinearEquiv.ofBijective (ModuleCat.Hom.hom
    ((toSheafify (Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property)
      ((Functor.const (Stacks.AlgebraicGeometry.SmallEtale B Y.obj Y.property)ᵒᵖ).obj M)).app (op U₀))) hθ
  let α := e.symm.toLinearMap.comp (ModuleCat.Hom.hom (j.hom.app (op U₀)))
  have hαinj : Function.Injective α := e.symm.injective.comp (hjinj U₀)
  have hrange : LinearMap.range α = Stacks.AlgebraicGeometry.constSections B Y Λ M j U₀ := by
    ext a
    rw [Stacks.AlgebraicGeometry.mem_constSections_iff]
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g, (e.apply_symm_apply _).symm⟩
    · rintro ⟨g, hg⟩
      exact ⟨g, e.symm_apply_eq.mpr hg⟩
  refine ⟨U₀, ModuleCat.of Λ (LinearMap.range α), ⟨hU₀irr.toNonempty.some⟩,
    Module.Finite.iff_fg.2 (hnoe.noetherian _), ?_⟩
  set NC : ModuleCat.{u + 1} Λ := ModuleCat.of Λ (LinearMap.range α)
  set mm : NC ⟶ M := ModuleCat.ofHom (LinearMap.range α).subtype
  set φ : NC ⟶ G.obj.obj (op U₀) :=
    ModuleCat.ofHom (LinearEquiv.ofInjective α hαinj).symm.toLinearMap
  have hφ : ∀ n : NC, j.hom.app (op U₀) (φ n) =
      (toSheafify (Stacks.AlgebraicGeometry.SmallEtale.topology B Y.obj Y.property)
        ((Functor.const (Stacks.AlgebraicGeometry.SmallEtale B Y.obj Y.property)ᵒᵖ).obj M)).app (op U₀) (mm n) := by
    intro n
    have hval : e.symm (j.hom.app (op U₀) (φ n)) = mm n :=
      congrArg Subtype.val ((LinearEquiv.ofInjective α hαinj).apply_symm_apply n)
    exact e.symm_apply_eq.mp hval
  have hN : ∀ W : Stacks.AlgebraicGeometry.SmallEtale B Y.obj Y.property,
      IrreducibleSpace ((Stacks.AlgebraicGeometry.SmallEtale.toScheme B Y.obj Y.property).obj W) → (W ⟶ U₀) →
      ∀ a : M, a ∈ Stacks.AlgebraicGeometry.constSections B Y Λ M j W → ∃ n : NC, mm n = a := by
    intro W hWirr k a ha
    have heq : Stacks.AlgebraicGeometry.constSections B Y Λ M j U₀ = Stacks.AlgebraicGeometry.constSections B Y Λ M j W :=
      eq_of_le_of_not_lt (Stacks.AlgebraicGeometry.constSections_le B Y Λ M j k) (hmax W hWirr)
    rw [← heq, ← hrange] at ha
    exact ⟨⟨a, ha⟩, rfl⟩
  have : IsIso (Stacks.AlgebraicGeometry.sliceCompare B Y Λ U₀ NC φ) :=
    (Sheaf.isLocallyBijective_iff_isIso (Stacks.AlgebraicGeometry.sliceCompare B Y Λ U₀ NC φ)).mp
      ⟨Stacks.AlgebraicGeometry.isLocallyInjective_sliceCompare B Y Λ M j U₀ NC mm Subtype.val_injective φ hφ,
        Stacks.AlgebraicGeometry.isLocallySurjective_sliceCompare B Y Λ M j U₀ NC mm φ hφ hjinj hN⟩
  exact ⟨asIso (Stacks.AlgebraicGeometry.sliceCompare B Y Λ U₀ NC φ)⟩

end Core

end AlgebraicGeometry

end
