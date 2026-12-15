module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import StacksFrontier.AlgebraicGeometry.Spaces.AffineLineInvolution
public import StacksFrontier.AlgebraicGeometry.Spaces.QuotientSheaf
public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.Continuous
public import StacksFrontier.Homology.Tor.ChangeOfRings

/-!
# The coordinate-axes quotient and its sum map

Over a field `k`, let `U = Spec (k[x, y]/(xy))` be the union of the two coordinate axes and
let `R = U ⨿ (U ∖ {0})` map to `U ×_k U` by the diagonal on the first summand and by the
graph of the coordinate interchange on the second.  This file constructs that setup, the
morphism `U ⟶ 𝔸¹_k` given by `x + y`, and shows that it descends to the quotient sheaf
`X = U/R`.

## Main definitions

* `AlgebraicGeometry.CoordinateAxesQuotient.Setup` packages the ground field.
* `AlgebraicGeometry.CoordinateAxesQuotient.coordinateAxes` is `Spec (k[x, y]/(xy))` and
  `AlgebraicGeometry.CoordinateAxesQuotient.coordinateSwapIso` interchanges its two axes.
* `AlgebraicGeometry.CoordinateAxesQuotient.relationScheme` and
  `AlgebraicGeometry.CoordinateAxesQuotient.relationMap` are the relation and its map to
  `U ×_k U`, and `AlgebraicGeometry.CoordinateAxesQuotient.relationPreRelation` packages it
  as a pre-relation of schemes over `Spec k`.
* `AlgebraicGeometry.CoordinateAxesQuotient.coordinateSumMap` is `x + y : U ⟶ 𝔸¹_k`.
* `AlgebraicGeometry.CoordinateAxesQuotient.quotientSumMap` is its descent to the quotient
  sheaf, together with the equation characterising it.

## Main results

* `AlgebraicGeometry.CoordinateAxesQuotient.coordinateSumMap_invariant`: the coordinate sum is
  invariant under the relation.

## References

* [Stacks Project, Tag 0ENU](https://stacks.math.columbia.edu/tag/0ENU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CommRingCat
open _root_.Stacks.CochainComplex.DerivedChangeOfRings

universe u

namespace AlgebraicGeometry

namespace CoordinateAxesQuotient

/-- The ground field for the coordinate-axes quotient construction. -/
structure _root_.Stacks.AlgebraicGeometry.CoordinateAxesQuotient.Setup where
  /-- The ground field. -/
  k : Type u
  /-- The field structure on the ground field. -/
  field : Field k

/-- The ground field of a setup is a field. -/
instance _root_.Stacks.AlgebraicGeometry.CoordinateAxesQuotient.instFieldK (S : Stacks.AlgebraicGeometry.CoordinateAxesQuotient.Setup.{u}) : Field S.k := S.field

/-- The automorphism of `k[x, y]` interchanging `x` and `y`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.CoordinateAxesQuotient.swapPolynomialEquiv (S : Stacks.AlgebraicGeometry.CoordinateAxesQuotient.Setup.{u}) :
    PolynomialRing S.k ≃ₐ[S.k] PolynomialRing S.k :=
  MvPolynomial.renameEquiv S.k (Equiv.swap false true)

/-- The automorphism of `k[x, y] / (xy)` induced by interchanging `x` and `y`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.CoordinateAxesQuotient.swapRingEquiv (S : Stacks.AlgebraicGeometry.CoordinateAxesQuotient.Setup.{u}) :
    NodalRing S.k ≃ₐ[S.k] NodalRing S.k :=
  Ideal.quotientEquivAlg (nodalRelationIdeal S.k) (nodalRelationIdeal S.k)
    (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.swapPolynomialEquiv S) (by
      simp [nodalRelationIdeal, xVariable, yVariable, Stacks.AlgebraicGeometry.CoordinateAxesQuotient.swapPolynomialEquiv,
        Ideal.map_span, mul_comm])

/-- The union `U = Spec(k[x, y] / (xy))` of the coordinate axes. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateAxes (S : Stacks.AlgebraicGeometry.CoordinateAxesQuotient.Setup.{u}) : Scheme.{u} :=
  Spec (.of (NodalRing S.k))

/-- The structure morphism `U ⟶ Spec k`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.CoordinateAxesQuotient.baseMap (S : Stacks.AlgebraicGeometry.CoordinateAxesQuotient.Setup.{u}) :
    Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateAxes S ⟶ Spec (.of S.k) :=
  Spec.map (CommRingCat.ofHom (algebraMap S.k (NodalRing S.k)))

/-- The automorphism of `U` which interchanges its two coordinate axes. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateSwapIso (S : Stacks.AlgebraicGeometry.CoordinateAxesQuotient.Setup.{u}) :
    Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateAxes S ≅ Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateAxes S :=
  Scheme.Spec.mapIso (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.swapRingEquiv S).toCommRingCatIso.op

/-- The morphism underlying the automorphism interchanging the two coordinate axes. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateSwap (S : Stacks.AlgebraicGeometry.CoordinateAxesQuotient.Setup.{u}) :
    Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateAxes S ⟶ Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateAxes S :=
  (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateSwapIso S).hom

/-- Evaluation at `(0, 0)` on `k[x, y]`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.CoordinateAxesQuotient.originPolynomialMap (S : Stacks.AlgebraicGeometry.CoordinateAxesQuotient.Setup.{u}) :
    PolynomialRing S.k →+* S.k :=
  MvPolynomial.eval₂Hom (RingHom.id S.k) 0

/-- Evaluation at the origin on `k[x, y] / (xy)`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.CoordinateAxesQuotient.originRingMap (S : Stacks.AlgebraicGeometry.CoordinateAxesQuotient.Setup.{u}) :
    NodalRing S.k →+* S.k :=
  Ideal.Quotient.lift (nodalRelationIdeal S.k) (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.originPolynomialMap S) (by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem p hp =>
        obtain rfl := hp
        simp [Stacks.AlgebraicGeometry.CoordinateAxesQuotient.originPolynomialMap]
    | zero => exact map_zero _
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul a b _ hb => rw [smul_eq_mul, map_mul, hb, mul_zero])

/-- The origin `0_U` of the coordinate axes. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.CoordinateAxesQuotient.origin (S : Stacks.AlgebraicGeometry.CoordinateAxesQuotient.Setup.{u}) : Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateAxes S :=
  Spec.map (CommRingCat.ofHom (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.originRingMap S)) default

/-- The global section of `U` given by the first coordinate. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.CoordinateAxesQuotient.xSection (S : Stacks.AlgebraicGeometry.CoordinateAxesQuotient.Setup.{u}) : Γ(Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateAxes S, ⊤) :=
  (Scheme.ΓSpecIso (.of (NodalRing S.k))).inv (xClass S.k)

/-- The global section of `U` given by the second coordinate. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.CoordinateAxesQuotient.ySection (S : Stacks.AlgebraicGeometry.CoordinateAxesQuotient.Setup.{u}) : Γ(Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateAxes S, ⊤) :=
  (Scheme.ΓSpecIso (.of (NodalRing S.k))).inv (yClass S.k)

/-- The punctured coordinate axes `U \ {0_U}`, written as `D(x) ∪ D(y)`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.CoordinateAxesQuotient.puncturedCoordinateAxes (S : Stacks.AlgebraicGeometry.CoordinateAxesQuotient.Setup.{u}) :
    (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateAxes S).Opens :=
  (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateAxes S).basicOpen (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.xSection S) ⊔
    (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateAxes S).basicOpen (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.ySection S)

/-- The fibre product `U ×ₖ U`. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.CoordinateAxesQuotient.selfProduct (S : Stacks.AlgebraicGeometry.CoordinateAxesQuotient.Setup.{u}) : Scheme.{u} :=
  pullback (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.baseMap S) (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.baseMap S)

/-- The diagonal `U ⟶ U ×ₖ U`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.CoordinateAxesQuotient.diagonal (S : Stacks.AlgebraicGeometry.CoordinateAxesQuotient.Setup.{u}) :
    Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateAxes S ⟶ Stacks.AlgebraicGeometry.CoordinateAxesQuotient.selfProduct S :=
  pullback.diagonal (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.baseMap S)

/-- The coordinate interchange is a morphism over the ground field. -/
theorem _root_.Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateSwap_comp_baseMap (S : Stacks.AlgebraicGeometry.CoordinateAxesQuotient.Setup.{u}) :
    Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateSwap S ≫ Stacks.AlgebraicGeometry.CoordinateAxesQuotient.baseMap S = Stacks.AlgebraicGeometry.CoordinateAxesQuotient.baseMap S := by
  dsimp [Stacks.AlgebraicGeometry.CoordinateAxesQuotient.baseMap, Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateSwap, Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateSwapIso]
  rw [← Spec.map_comp]
  congr 1
  ext a
  simp [Stacks.AlgebraicGeometry.CoordinateAxesQuotient.swapRingEquiv, Stacks.AlgebraicGeometry.CoordinateAxesQuotient.swapPolynomialEquiv]

/-- The graph `u ↦ (u, σ(u))` of the coordinate-swap automorphism. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.CoordinateAxesQuotient.twistedDiagonal (S : Stacks.AlgebraicGeometry.CoordinateAxesQuotient.Setup.{u}) :
    Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateAxes S ⟶ Stacks.AlgebraicGeometry.CoordinateAxesQuotient.selfProduct S :=
  pullback.lift (𝟙 _) (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateSwap S) (by
    rw [Category.id_comp, Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateSwap_comp_baseMap])

/-- The scheme `R = U ⨿ (U \ {0_U})` underlying the relation. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationScheme (S : Stacks.AlgebraicGeometry.CoordinateAxesQuotient.Setup.{u}) : Scheme.{u} :=
  Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateAxes S ⨿ Stacks.AlgebraicGeometry.CoordinateAxesQuotient.puncturedCoordinateAxes S

/-- The map `R ⟶ U ×ₖ U`, equal to the diagonal on `U` and to the graph of the
coordinate swap on `U \ {0_U}`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationMap (S : Stacks.AlgebraicGeometry.CoordinateAxesQuotient.Setup.{u}) :
    Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationScheme S ⟶ Stacks.AlgebraicGeometry.CoordinateAxesQuotient.selfProduct S :=
  coprod.desc (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.diagonal S)
    ((Stacks.AlgebraicGeometry.CoordinateAxesQuotient.puncturedCoordinateAxes S).ι ≫ Stacks.AlgebraicGeometry.CoordinateAxesQuotient.twistedDiagonal S)

/-- The first projection `R ⟶ U`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationLeft (S : Stacks.AlgebraicGeometry.CoordinateAxesQuotient.Setup.{u}) :
    Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationScheme S ⟶ Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateAxes S :=
  Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationMap S ≫ pullback.fst _ _

/-- The second projection `R ⟶ U`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationRight (S : Stacks.AlgebraicGeometry.CoordinateAxesQuotient.Setup.{u}) :
    Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationScheme S ⟶ Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateAxes S :=
  Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationMap S ≫ pullback.snd _ _

/-- The coordinate axes as a scheme over the ground field. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.CoordinateAxesQuotient.axesOver (S : Stacks.AlgebraicGeometry.CoordinateAxesQuotient.Setup.{u}) :
    Over (Spec (.of S.k)) := Over.mk (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.baseMap S)

/-- The two-component relation scheme over the ground field. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationOver (S : Stacks.AlgebraicGeometry.CoordinateAxesQuotient.Setup.{u}) :
    Over (Spec (.of S.k)) := Over.mk (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationLeft S ≫ Stacks.AlgebraicGeometry.CoordinateAxesQuotient.baseMap S)

/-- The first projection of the relation, as a morphism over the ground field. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationLeftOver (S : Stacks.AlgebraicGeometry.CoordinateAxesQuotient.Setup.{u}) : Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationOver S ⟶ Stacks.AlgebraicGeometry.CoordinateAxesQuotient.axesOver S :=
  Over.homMk (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationLeft S)

/-- The second projection of the relation, as a morphism over the ground field. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationRightOver (S : Stacks.AlgebraicGeometry.CoordinateAxesQuotient.Setup.{u}) : Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationOver S ⟶ Stacks.AlgebraicGeometry.CoordinateAxesQuotient.axesOver S :=
  Over.homMk (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationRight S) (by
    dsimp [Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationRight, Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationLeft]
    rw [Category.assoc, Category.assoc, pullback.condition])

/-- The underlying morphism of `relationLeftOver` is `relationLeft`. -/
@[simp]
theorem _root_.Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationLeftOver_left (S : Stacks.AlgebraicGeometry.CoordinateAxesQuotient.Setup.{u}) :
    (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationLeftOver S).left = Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationLeft S := rfl

/-- The underlying morphism of `relationRightOver` is `relationRight`. -/
@[simp]
theorem _root_.Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationRightOver_left (S : Stacks.AlgebraicGeometry.CoordinateAxesQuotient.Setup.{u}) :
    (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationRightOver S).left = Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationRight S := rfl

/-- The diagonal and twisted diagonal give a pre-relation on the coordinate axes. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationPreRelation (S : Stacks.AlgebraicGeometry.CoordinateAxesQuotient.Setup.{u}) :
    Stacks.Groupoids.PreRelation (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationOver S) (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.axesOver S) :=
  prod.lift (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationLeftOver S) (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationRightOver S)

/-- The target of `relationPreRelation` is the first projection `relationLeftOver`. -/
@[simp]
theorem _root_.Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationPreRelation_target (S : Stacks.AlgebraicGeometry.CoordinateAxesQuotient.Setup.{u}) :
    (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationPreRelation S).target = Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationLeftOver S := by
  simp [Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationPreRelation, Stacks.Groupoids.PreRelation.target]

/-- The source of `relationPreRelation` is the second projection `relationRightOver`. -/
@[simp]
theorem _root_.Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationPreRelation_source (S : Stacks.AlgebraicGeometry.CoordinateAxesQuotient.Setup.{u}) :
    (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationPreRelation S).source = Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationRightOver S := by
  simp [Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationPreRelation, Stacks.Groupoids.PreRelation.source]

/-! ### The coordinate-sum map -/

/-- The coordinate interchange is `Spec` of the ring automorphism `swapRingEquiv`. -/
theorem _root_.Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateSwap_eq (S : Stacks.AlgebraicGeometry.CoordinateAxesQuotient.Setup.{u}) :
    Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateSwap S = Spec.map (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.swapRingEquiv S).toCommRingCatIso.hom := rfl

/-- Interchanging the coordinates sends the class of `x` to the class of `y`. -/
@[simp]
theorem _root_.Stacks.AlgebraicGeometry.CoordinateAxesQuotient.swapRingEquiv_xClass (S : Stacks.AlgebraicGeometry.CoordinateAxesQuotient.Setup.{u}) :
    Stacks.AlgebraicGeometry.CoordinateAxesQuotient.swapRingEquiv S (xClass S.k) = yClass S.k := by
  simp [Stacks.AlgebraicGeometry.CoordinateAxesQuotient.swapRingEquiv, xClass, yClass, nodalRingMap, xVariable, yVariable,
    Stacks.AlgebraicGeometry.CoordinateAxesQuotient.swapPolynomialEquiv]

/-- Interchanging the coordinates sends the class of `y` to the class of `x`. -/
@[simp]
theorem _root_.Stacks.AlgebraicGeometry.CoordinateAxesQuotient.swapRingEquiv_yClass (S : Stacks.AlgebraicGeometry.CoordinateAxesQuotient.Setup.{u}) :
    Stacks.AlgebraicGeometry.CoordinateAxesQuotient.swapRingEquiv S (yClass S.k) = xClass S.k := by
  simp [Stacks.AlgebraicGeometry.CoordinateAxesQuotient.swapRingEquiv, xClass, yClass, nodalRingMap, xVariable, yVariable,
    Stacks.AlgebraicGeometry.CoordinateAxesQuotient.swapPolynomialEquiv]

/-- The map `(x,y) ↦ x+y` from the coordinate axes to the affine line. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateSumMap (S : Stacks.AlgebraicGeometry.CoordinateAxesQuotient.Setup.{u}) :
    Stacks.AlgebraicGeometry.CoordinateAxesQuotient.axesOver S ⟶ Stacks.AlgebraicGeometry.AffineLineInvolution.affineLine S.k :=
  Over.homMk
    (AffineSpace.homOfVector (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.baseMap S)
      (fun _ : PUnit.{u + 1} => Stacks.AlgebraicGeometry.CoordinateAxesQuotient.xSection S + Stacks.AlgebraicGeometry.CoordinateAxesQuotient.ySection S))
    (AffineSpace.homOfVector_over _ _)

/-- The coordinate interchange acts on global sections of `U` as `swapRingEquiv`. -/
private theorem _root_.Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateSwap_appTop_ΓSpecIso_inv (S : Stacks.AlgebraicGeometry.CoordinateAxesQuotient.Setup.{u}) (a : NodalRing S.k) :
    (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateSwap S).appTop ((Scheme.ΓSpecIso (.of (NodalRing S.k))).inv a) =
      (Scheme.ΓSpecIso (.of (NodalRing S.k))).inv (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.swapRingEquiv S a) := by
  rw [Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateSwap_eq, ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality,
    CommRingCat.comp_apply]
  rfl

/-- Pulling back along the coordinate interchange sends the section `x` to the section `y`. -/
theorem _root_.Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateSwap_appTop_xSection (S : Stacks.AlgebraicGeometry.CoordinateAxesQuotient.Setup.{u}) :
    (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateSwap S).appTop (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.xSection S) = Stacks.AlgebraicGeometry.CoordinateAxesQuotient.ySection S := by
  rw [Stacks.AlgebraicGeometry.CoordinateAxesQuotient.xSection, Stacks.AlgebraicGeometry.CoordinateAxesQuotient.ySection, Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateSwap_appTop_ΓSpecIso_inv, Stacks.AlgebraicGeometry.CoordinateAxesQuotient.swapRingEquiv_xClass]

/-- Pulling back along the coordinate interchange sends the section `y` to the section `x`. -/
theorem _root_.Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateSwap_appTop_ySection (S : Stacks.AlgebraicGeometry.CoordinateAxesQuotient.Setup.{u}) :
    (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateSwap S).appTop (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.ySection S) = Stacks.AlgebraicGeometry.CoordinateAxesQuotient.xSection S := by
  rw [Stacks.AlgebraicGeometry.CoordinateAxesQuotient.xSection, Stacks.AlgebraicGeometry.CoordinateAxesQuotient.ySection, Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateSwap_appTop_ΓSpecIso_inv, Stacks.AlgebraicGeometry.CoordinateAxesQuotient.swapRingEquiv_yClass]

/-- The coordinate interchange fixes the sum of the two coordinates. -/
theorem _root_.Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateSwap_comp_coordinateSumMap (S : Stacks.AlgebraicGeometry.CoordinateAxesQuotient.Setup.{u}) :
    Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateSwap S ≫ (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateSumMap S).left = (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateSumMap S).left := by
  change Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateSwap S ≫ AffineSpace.homOfVector _ _ = AffineSpace.homOfVector _ _
  rw [AffineSpace.comp_homOfVector, Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateSwap_comp_baseMap]
  refine congrArg _ ?_
  funext _
  simp only [Function.comp_apply, map_add, Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateSwap_appTop_xSection,
    Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateSwap_appTop_ySection]
  exact add_comm _ _

/-! ### Invariance of the coordinate sum -/

/-- On the summand `U` of `R`, the first projection is the identity. -/
@[simp]
theorem _root_.Stacks.AlgebraicGeometry.CoordinateAxesQuotient.inl_relationLeft (S : Stacks.AlgebraicGeometry.CoordinateAxesQuotient.Setup.{u}) :
    coprod.inl ≫ Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationLeft S = 𝟙 (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateAxes S) := by
  rw [Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationLeft, ← Category.assoc, Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationMap, coprod.inl_desc, Stacks.AlgebraicGeometry.CoordinateAxesQuotient.diagonal,
    pullback.diagonal_fst]

/-- On the summand `U` of `R`, the second projection is the identity. -/
@[simp]
theorem _root_.Stacks.AlgebraicGeometry.CoordinateAxesQuotient.inl_relationRight (S : Stacks.AlgebraicGeometry.CoordinateAxesQuotient.Setup.{u}) :
    coprod.inl ≫ Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationRight S = 𝟙 (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateAxes S) := by
  rw [Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationRight, ← Category.assoc, Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationMap, coprod.inl_desc, Stacks.AlgebraicGeometry.CoordinateAxesQuotient.diagonal,
    pullback.diagonal_snd]

/-- On the summand `U \ {0_U}` of `R`, the first projection is the inclusion into `U`. -/
@[simp]
theorem _root_.Stacks.AlgebraicGeometry.CoordinateAxesQuotient.inr_relationLeft (S : Stacks.AlgebraicGeometry.CoordinateAxesQuotient.Setup.{u}) :
    coprod.inr ≫ Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationLeft S = (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.puncturedCoordinateAxes S).ι := by
  rw [Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationLeft, ← Category.assoc, Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationMap, coprod.inr_desc, Category.assoc,
    Stacks.AlgebraicGeometry.CoordinateAxesQuotient.twistedDiagonal, pullback.lift_fst, Category.comp_id]

/-- On the summand `U \ {0_U}` of `R`, the second projection is the inclusion into `U` followed by
the coordinate interchange. -/
@[simp]
theorem _root_.Stacks.AlgebraicGeometry.CoordinateAxesQuotient.inr_relationRight (S : Stacks.AlgebraicGeometry.CoordinateAxesQuotient.Setup.{u}) :
    coprod.inr ≫ Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationRight S = (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.puncturedCoordinateAxes S).ι ≫ Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateSwap S := by
  rw [Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationRight, ← Category.assoc, Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationMap, coprod.inr_desc, Category.assoc,
    Stacks.AlgebraicGeometry.CoordinateAxesQuotient.twistedDiagonal, pullback.lift_snd]

/-- The coordinate-sum map is invariant under the relation: it has the same composite with the
source and the target of `relationPreRelation`. -/
@[stacks 0ENU "quotient_map_exists"]
theorem _root_.Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateSumMap_invariant (S : Stacks.AlgebraicGeometry.CoordinateAxesQuotient.Setup.{u}) :
    (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationPreRelation S).target ≫ Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateSumMap S =
      (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationPreRelation S).source ≫ Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateSumMap S := by
  rw [Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationPreRelation_target, Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationPreRelation_source]
  refine Over.OverMorphism.ext ?_
  rw [Over.comp_left, Over.comp_left, Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationLeftOver_left, Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationRightOver_left]
  refine coprod.hom_ext ?_ ?_
  · rw [← Category.assoc, ← Category.assoc, Stacks.AlgebraicGeometry.CoordinateAxesQuotient.inl_relationLeft, Stacks.AlgebraicGeometry.CoordinateAxesQuotient.inl_relationRight]
  · rw [← Category.assoc, ← Category.assoc, Stacks.AlgebraicGeometry.CoordinateAxesQuotient.inr_relationLeft, Stacks.AlgebraicGeometry.CoordinateAxesQuotient.inr_relationRight,
      Category.assoc, Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateSwap_comp_coordinateSumMap]

/-! ### Descent of the coordinate sum to the quotient sheaf -/

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Stacks.AlgebraicGeometry.CoordinateAxesQuotient.Setup.{u}) (hS : B.Contains (Spec (.of S.k)))

/-- The functor of points of the affine line over the ground field is a sheaf on the big
fppf site of that field. -/
theorem _root_.Stacks.AlgebraicGeometry.CoordinateAxesQuotient.isSheaf_points_affineLine :
    Presheaf.IsSheaf (Stacks.AlgebraicGeometry.BigFppfOver.topology B (Spec (.of S.k)) hS)
      (Stacks.Groupoids.points (Over.post (X := B.obj hS) B.inclusion)
        (Stacks.AlgebraicGeometry.AffineLineInvolution.affineLine S.k)) :=
  Stacks.AlgebraicGeometry.BigFppfOver.isSheaf_post_inclusion_op_comp_yoneda_obj B (Spec (.of S.k)) hS
    (Stacks.AlgebraicGeometry.AffineLineInvolution.affineLine S.k)

/-- The functor of points of the affine line over the ground field, as a sheaf on the big
fppf site of that field. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.CoordinateAxesQuotient.pointsAffineLineSheaf :
    Sheaf (Stacks.AlgebraicGeometry.BigFppfOver.topology B (Spec (.of S.k)) hS) (Type u) :=
  ⟨Stacks.Groupoids.points (Over.post (X := B.obj hS) B.inclusion)
      (Stacks.AlgebraicGeometry.AffineLineInvolution.affineLine S.k),
    Stacks.AlgebraicGeometry.CoordinateAxesQuotient.isSheaf_points_affineLine B S hS⟩

/-- The coordinate sum, read on the functors of points, identifies related points. -/
theorem _root_.Stacks.AlgebraicGeometry.CoordinateAxesQuotient.sourceMap_comp_points_coordinateSumMap :
    Stacks.Groupoids.sourceMap (Over.post (X := B.obj hS) B.inclusion)
        (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationPreRelation S) ≫
      (Over.post (X := B.obj hS) B.inclusion).op.whiskerLeft
        (yoneda.map (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateSumMap S)) =
      Stacks.Groupoids.targetMap (Over.post (X := B.obj hS) B.inclusion)
        (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationPreRelation S) ≫
      (Over.post (X := B.obj hS) B.inclusion).op.whiskerLeft
        (yoneda.map (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateSumMap S)) := by
  rw [Stacks.Groupoids.sourceMap, Stacks.Groupoids.targetMap,
    ← Functor.whiskerLeft_comp, ← Functor.whiskerLeft_comp, ← yoneda.map_comp,
    ← yoneda.map_comp, Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateSumMap_invariant]

/-- The morphism from the quotient sheaf to the affine line through which the coordinate-sum map
factors, together with the equation expressing that factorisation. -/
@[stacks 0ENU "quotient_map_exists"]
noncomputable def _root_.Stacks.AlgebraicGeometry.CoordinateAxesQuotient.quotientSumMap
    [HasSheafify (Stacks.AlgebraicGeometry.BigFppfOver.topology B (Spec (.of S.k)) hS) (Type u)] :
    { f : (Stacks.Groupoids.quotientSheaf
          (Stacks.AlgebraicGeometry.BigFppfOver.topology B (Spec (.of S.k)) hS)
          (Over.post (X := B.obj hS) B.inclusion)
          (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationPreRelation S)).obj ⟶
        Stacks.Groupoids.points (Over.post (X := B.obj hS) B.inclusion)
          (Stacks.AlgebraicGeometry.AffineLineInvolution.affineLine S.k) //
      Stacks.Groupoids.toQuotientSheaf
          (Stacks.AlgebraicGeometry.BigFppfOver.topology B (Spec (.of S.k)) hS)
          (Over.post (X := B.obj hS) B.inclusion)
          (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationPreRelation S) ≫ f =
        (Over.post (X := B.obj hS) B.inclusion).op.whiskerLeft
          (yoneda.map (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.coordinateSumMap S)) } :=
  ⟨(Stacks.Groupoids.quotientSheafDesc (Stacks.AlgebraicGeometry.BigFppfOver.topology B (Spec (.of S.k)) hS)
      (Over.post (X := B.obj hS) B.inclusion) (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.relationPreRelation S)
      (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.pointsAffineLineSheaf B S hS) _
      (Stacks.AlgebraicGeometry.CoordinateAxesQuotient.sourceMap_comp_points_coordinateSumMap B S hS)).hom,
    Stacks.Groupoids.toQuotientSheaf_quotientSheafDesc _ _ _ _ _ _⟩

end CoordinateAxesQuotient

end AlgebraicGeometry

end
