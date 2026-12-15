module

public import StacksFrontier.AlgebraicGeometry.Thickenings.ConormalSheaf
public import StacksFrontier.Deformation.RingedSpaceThickening.SolutionIsomorphism

/-!
# The first-order ideal map is the pushed-forward conormal map

Let `D` be a morphism of first order thickenings of ringed spaces,

```
X  --i-->  X'
|          |
f          f'
v          v
S  --t-->  S'
```

with ideals `ℐ` of `i` and `𝒥` of `t`. **Stacks 08KZ** attaches to it the canonical map
`f^* 𝒥 ⟶ ℐ` (`AlgebraicGeometry.RingedSpaceThickening.MorphismOfThickenings.firstOrderIdealMap`),
read on `X'` as a map out of `i_* f^* t^* 𝒥`. The same square, as a commutative square of
morphisms of ringed spaces, has the map of conormal sheaves `f^* 𝒞_{S/S'} ⟶ 𝒞_{X/X'}` of
**Stacks 01R4** (`Stacks.ClosedImmersion.conormalSheafMap`). This file identifies the two: the
first-order ideal map, followed by the quotient map `ℐ ⟶ i_* i^* ℐ = i_* 𝒞_{X/X'}`, is the
pushforward along `i` of the conormal map. Since that quotient map is invertible for a first
order thickening, the first-order ideal map is invertible exactly when the conormal map is.

This is the bridge through which flatness enters the deformation problem of **Stacks 08U7** for
schemes: for a flat deformation the conormal map is invertible by flat base change
(**Stacks 0473**), so the ideal of the deformed space is identified with `f^* 𝒥` by the
canonical map, which is what makes a flat deformation a solution of the problem with `𝒢 = f^* 𝒥`
and `c` the identity (see `AlgebraicGeometry.RingedSpaceThickening.DeformationSolution.ofIsIso`).

## Main results

* `AlgebraicGeometry.RingedSpaceThickening.MorphismOfThickenings.idealMap_eq_idealSheafMap`: the
  canonical ideal map of **Stacks 08KZ** is the ideal sheaf map of the square.
* `AlgebraicGeometry.RingedSpaceThickening.MorphismOfThickenings.firstOrderIdealMap_comp_unit`:
  the first-order ideal map followed by the quotient map is the pushed-forward conormal map.
* `RingedSpaceThickening.MorphismOfThickenings.isIso_firstOrderIdealMap_of_isIso`:
  an invertible conormal map makes the first-order ideal map invertible.
* `AlgebraicGeometry.RingedSpaceThickening.kernel_comm_of_comm` and
  `AlgebraicGeometry.RingedSpaceThickening.SolutionHom.ofComm`: for an invertible prescribed map,
  any morphism of deformed spaces under `X` and over `S'` is a morphism of solutions — the
  compatibility with the two identifications of the ideals is automatic, because both ideal
  inclusions are pinned down by `c` through the canonical map of Stacks 08KZ.
* `AlgebraicGeometry.RingedSpaceThickening.MorphismOfThickenings.isIso_conormalSheafMap_of_isIso`:
  the converse.
* `AlgebraicGeometry.RingedSpaceThickening.DeformationSolution.isIso_firstOrderIdealMap`: the
  first-order ideal map of a solution with invertible prescribed map is invertible.
* `AlgebraicGeometry.RingedSpaceThickening.isIso_firstOrderIdealMap_of_iso`: invertibility of the
  first-order ideal map is invariant under isomorphism of thickenings under `X` and over `S'`.
* `AlgebraicGeometry.RingedSpaceThickening.DeformationSolution.ofIsIso`: a first order thickening
  over `t` whose first-order ideal map is invertible is a solution of **Stacks 08U7** for every
  invertible prescribed map `c`.

## References

* [Stacks Project, Tag 08KZ](https://stacks.math.columbia.edu/tag/08KZ)
* [Stacks Project, Tag 01R4](https://stacks.math.columbia.edu/tag/01R4)
* [Stacks Project, Tag 08U7](https://stacks.math.columbia.edu/tag/08U7)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open _root_.Stacks.RingedSpaceModuleAdjunction

universe u

namespace AlgebraicGeometry.RingedSpaceThickening

/-- The inclusion of an ideal sheaf is a monomorphism, being a kernel inclusion. -/
private theorem _root_.Stacks.AlgebraicGeometry.RingedSpaceThickening.mono_idealSheafι {W W' : RingedSpace.{u, u}} (j : W ⟶ W') :
    Mono (Stacks.ClosedImmersion.idealSheafι j) :=
  inferInstanceAs (Mono (kernel.ι _))

namespace MorphismOfThickenings

variable (D : Stacks.AlgebraicGeometry.RingedSpaceThickening.MorphismOfThickenings.{u})

/-- **The canonical ideal map of Stacks 08KZ is the ideal sheaf map of the square.** Both are
the factorisation through the ideal of `i` of the composite `(f')^* 𝒥 ⟶ (f')^* 𝒪_{S'} ⟶ 𝒪_{X'}`;
the inclusion of the ideal is a monomorphism. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSpaceThickening.MorphismOfThickenings.idealMap_eq_idealSheafMap :
    D.idealMap.val = Stacks.ClosedImmersion.idealSheafMap D.comm := by
  have := Stacks.AlgebraicGeometry.RingedSpaceThickening.mono_idealSheafι D.i
  rw [← cancel_mono (Stacks.ClosedImmersion.idealSheafι D.i),
    Stacks.ClosedImmersion.idealSheafMap_comp_ι]
  exact D.idealMap.property

/-- **The first-order ideal map, followed by the quotient map `ℐ ⟶ i_* i^* ℐ`, is the
pushed-forward conormal map**, up to an automorphism of `f^* t^* 𝒥`: precisely, it is the
pushforward along `i` of the conormal map of the square precomposed with the composite of the two
identifications of `i^* (f')^* 𝒥` with `f^* t^* 𝒥` used by **Stacks 08KZ** and by **Stacks 01R4**.

Both sides agree after the epimorphism `(f')^* 𝒥 ⟶ i_* f^* t^* 𝒥` of **Stacks 08KZ**: there the
left-hand side is the canonical ideal map followed by the quotient map, which by naturality of the
unit of `i^* ⊣ i_*` is the unit followed by `i_* i^*` of the ideal map. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSpaceThickening.MorphismOfThickenings.firstOrderIdealMap_comp_unit (hi : Stacks.AlgebraicGeometry.RingedSpaceThickening.IsFirstOrderThickening D.i)
    (ht : Stacks.AlgebraicGeometry.RingedSpaceThickening.IsFirstOrderThickening D.t) :
    (D.firstOrderIdealMap hi ht).val ≫
        (modulePullbackPushforwardAdjunction D.i).unit.app D.idealI =
      (modulePushforward D.i).map
        ((D.reducedPullbackComparison.inv ≫
          (Stacks.ClosedImmersion.pullbackCompIso D.comm D.idealJ).inv) ≫
          Stacks.ClosedImmersion.conormalSheafMap D.comm) := by
  have : Epi (D.firstOrderSurjection hi ht) := D.firstOrderSurjection_epi hi ht
  rw [← cancel_epi (D.firstOrderSurjection hi ht), ← Category.assoc,
    (D.firstOrderIdealMap hi ht).property.1, Stacks.AlgebraicGeometry.RingedSpaceThickening.MorphismOfThickenings.idealMap_eq_idealSheafMap,
    ← (modulePullbackPushforwardAdjunction D.i).unit_naturality]
  simp only [Stacks.AlgebraicGeometry.RingedSpaceThickening.MorphismOfThickenings.firstOrderSurjection, Stacks.ClosedImmersion.conormalSheafMap,
    Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]

/-- **An invertible conormal map makes the first-order ideal map invertible.** By
`firstOrderIdealMap_comp_unit`, the first-order ideal map followed by the quotient map, which is
invertible for a first order thickening, is the pushforward of an invertible map. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSpaceThickening.MorphismOfThickenings.isIso_firstOrderIdealMap_of_isIso (hi : Stacks.AlgebraicGeometry.RingedSpaceThickening.IsFirstOrderThickening D.i)
    (ht : Stacks.AlgebraicGeometry.RingedSpaceThickening.IsFirstOrderThickening D.t)
    [IsIso (Stacks.ClosedImmersion.conormalSheafMap D.comm)] :
    IsIso (D.firstOrderIdealMap hi ht).val := by
  have := Stacks.AlgebraicGeometry.RingedSpaceThickening.isIso_unit_app_idealSheaf D.i hi
  have h : IsIso ((D.firstOrderIdealMap hi ht).val ≫
      (modulePullbackPushforwardAdjunction D.i).unit.app D.idealI) := by
    rw [Stacks.AlgebraicGeometry.RingedSpaceThickening.MorphismOfThickenings.firstOrderIdealMap_comp_unit]
    infer_instance
  exact IsIso.of_isIso_comp_right _
    ((modulePullbackPushforwardAdjunction D.i).unit.app D.idealI)

/-- **The converse: an invertible first-order ideal map makes the conormal map invertible.**
By `firstOrderIdealMap_comp_unit`, the pushforward along `i` of the conormal map, precomposed with
an isomorphism, is a composite of isomorphisms; the pushforward along a thickening is fully
faithful, so it reflects isomorphisms. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSpaceThickening.MorphismOfThickenings.isIso_conormalSheafMap_of_isIso (hi : Stacks.AlgebraicGeometry.RingedSpaceThickening.IsFirstOrderThickening D.i)
    (ht : Stacks.AlgebraicGeometry.RingedSpaceThickening.IsFirstOrderThickening D.t) [IsIso (D.firstOrderIdealMap hi ht).val] :
    IsIso (Stacks.ClosedImmersion.conormalSheafMap D.comm) := by
  have := Stacks.AlgebraicGeometry.RingedSpaceThickening.isIso_unit_app_idealSheaf D.i hi
  have : (modulePushforward D.i).Full :=
    (Stacks.AlgebraicGeometry.RingedSpaceThickening.closedQuotientOfIsThickening D.i hi.1).full_modulePushforward
  have : (modulePushforward D.i).Faithful :=
    (Stacks.AlgebraicGeometry.RingedSpaceThickening.closedQuotientOfIsThickening D.i hi.1).faithful_modulePushforward
  have : IsIso ((modulePushforward D.i).map
      ((D.reducedPullbackComparison.inv ≫
        (Stacks.ClosedImmersion.pullbackCompIso D.comm D.idealJ).inv) ≫
        Stacks.ClosedImmersion.conormalSheafMap D.comm)) := by
    rw [← Stacks.AlgebraicGeometry.RingedSpaceThickening.MorphismOfThickenings.firstOrderIdealMap_comp_unit D hi ht]
    infer_instance
  have : IsIso ((D.reducedPullbackComparison.inv ≫
        (Stacks.ClosedImmersion.pullbackCompIso D.comm D.idealJ).inv) ≫
        Stacks.ClosedImmersion.conormalSheafMap D.comm) :=
    isIso_of_reflects_iso _ (modulePushforward D.i)
  exact IsIso.of_isIso_comp_left (D.reducedPullbackComparison.inv ≫
    (Stacks.ClosedImmersion.pullbackCompIso D.comm D.idealJ).inv) _

end MorphismOfThickenings

/-! ### Solutions from an invertible first-order ideal map -/

section OfIsIso

variable {X S S' : RingedSpace.{u, u}} {t : S ⟶ S'} (ht : Stacks.AlgebraicGeometry.RingedSpaceThickening.IsFirstOrderThickening t) {f : X ⟶ S}
  {G : SheafOfModules.{u} (Stacks.structureSheafRing X)}
  {c : (modulePullback f).obj
    ((modulePullback t).obj (Stacks.AlgebraicGeometry.SheafOfModules.idealSheaf t)) ⟶ G}

/-- The morphism of thickenings of a first order thickening `i : X ⟶ X'` over `t`. -/
abbrev _root_.Stacks.AlgebraicGeometry.RingedSpaceThickening.thickeningSquare {X' : RingedSpace.{u, u}} (i : X ⟶ X') (f' : X' ⟶ S')
    (hi : Stacks.AlgebraicGeometry.RingedSpaceThickening.IsFirstOrderThickening i) (comm : i ≫ f' = f ≫ t) : Stacks.AlgebraicGeometry.RingedSpaceThickening.MorphismOfThickenings.{u} :=
  { X := X, X' := X', S := S, S' := S', i := i, t := t, f := f, f' := f',
    i_isThickening := hi.1, t_isThickening := ht.1, comm := comm }

/-- **A first order thickening over `t` whose first-order ideal map is invertible is a solution
of the deformation problem of Stacks 08U7, for every invertible prescribed map `c`.** The ideal
of the thickening is identified with `𝒢` by the inverse of the first-order ideal map followed by
the pushforward of `c`, and the compatibility equation of Stacks 08U7 then holds by
construction. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.RingedSpaceThickening.DeformationSolution.ofIsIso {X' : RingedSpace.{u, u}} (i : X ⟶ X')
    (f' : X' ⟶ S') (hi : Stacks.AlgebraicGeometry.RingedSpaceThickening.IsFirstOrderThickening i) (comm : i ≫ f' = f ≫ t)
    [hD : IsIso ((Stacks.AlgebraicGeometry.RingedSpaceThickening.thickeningSquare ht i f' hi comm).firstOrderIdealMap hi ht).val] [IsIso c] :
    Stacks.AlgebraicGeometry.RingedSpaceThickening.DeformationSolution t ht f G c where
  X' := X'
  i := i
  f' := f'
  i_firstOrder := hi
  comm := comm
  kernelIso := (asIso ((Stacks.AlgebraicGeometry.RingedSpaceThickening.thickeningSquare ht i f' hi comm).firstOrderIdealMap hi ht).val).symm ≪≫
    (modulePushforward i).mapIso (asIso c)
  compatibility := by
    intro D
    exact IsIso.hom_inv_id_assoc _ _

end OfIsIso

/-! ### Morphisms of solutions are determined by their underlying morphism -/

section Hom

/-- Transposing along the composite adjunction `(a ≫ b)^* ⊣ a_* ⋙ b_*` a map precomposed with the
comparison `b^* ⋙ a^* ≅ (a ≫ b)^*` is transposing along the adjunction of the composite. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSpaceThickening.homEquiv_compUniq_inv {X Y Z : RingedSpace.{u, u}} (a : X ⟶ Y) (b : Y ⟶ Z)
    (N : SheafOfModules.{u} (Stacks.structureSheafRing Z)) (Mx : SheafOfModules.{u} (Stacks.structureSheafRing X))
    (φ : (modulePullback (a ≫ b)).obj N ⟶ Mx) :
    ((modulePullbackPushforwardAdjunction b).comp (modulePullbackPushforwardAdjunction a)).homEquiv
        _ _ ((modulePullbackCompUniq a b).inv.app N ≫ φ) =
      (modulePullbackPushforwardAdjunction (a ≫ b)).homEquiv _ _ φ := by
  let adj1 := modulePullbackPushforwardAdjunction (a ≫ b)
  let adj2 := ((modulePullbackPushforwardAdjunction b).comp
    (modulePullbackPushforwardAdjunction a)).ofNatIsoRight (modulePushforwardCompSymm a b).symm
  have hCU : modulePullbackCompUniq a b = Adjunction.leftAdjointUniq adj1 adj2 := rfl
  have h1 : adj1.homEquiv _ _ φ =
      adj2.homEquiv _ _ ((modulePullbackCompUniq a b).inv.app N ≫ φ) := by
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    conv_lhs => rw [← Iso.hom_inv_id_app_assoc (modulePullbackCompUniq a b) N φ]
    rw [Functor.map_comp, ← Category.assoc, hCU, Adjunction.unit_leftAdjointUniq_hom_app]
  rw [h1, Adjunction.homEquiv_ofNatIsoRight_apply]
  rfl

/-- Transposition along the pullback-pushforward adjunction is compatible with transport along an
equality of morphisms of ringed spaces. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSpaceThickening.homEquiv_eqToHom_comp {X Y : RingedSpace.{u, u}} {p q : X ⟶ Y} (e : p = q)
    (N : SheafOfModules.{u} (Stacks.structureSheafRing Y)) (Mx : SheafOfModules.{u} (Stacks.structureSheafRing X))
    (ψ : (modulePullback q).obj N ⟶ Mx) :
    (modulePullbackPushforwardAdjunction p).homEquiv _ _
        (eqToHom (congrArg (fun g => (modulePullback g).obj N) e) ≫ ψ) =
      (modulePullbackPushforwardAdjunction q).homEquiv _ _ ψ ≫
        eqToHom (congrArg (fun g => (modulePushforward g).obj Mx) e.symm) := by
  subst e
  simp

variable {X S S' : RingedSpace.{u, u}} {t : S ⟶ S'} {ht : Stacks.AlgebraicGeometry.RingedSpaceThickening.IsFirstOrderThickening t} {f : X ⟶ S}
  {G : SheafOfModules.{u} (Stacks.structureSheafRing X)}
  {c : (modulePullback f).obj
    ((modulePullback t).obj (Stacks.AlgebraicGeometry.SheafOfModules.idealSheaf t)) ⟶ G}

namespace DeformationSolution

/-- The map `𝒥 ⟶ (f ≫ t)_* 𝒢` attached to the prescribed map `c`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.RingedSpaceThickening.DeformationSolution.baseIdealMap (t : S ⟶ S') (f : X ⟶ S)
    (G : SheafOfModules.{u} (Stacks.structureSheafRing X))
    (c : (modulePullback f).obj
      ((modulePullback t).obj (Stacks.AlgebraicGeometry.SheafOfModules.idealSheaf t)) ⟶ G) :
    Stacks.AlgebraicGeometry.SheafOfModules.idealSheaf t ⟶ (modulePushforward (f ≫ t)).obj G :=
  (modulePullbackPushforwardAdjunction (f ≫ t)).homEquiv _ _
    ((modulePullbackCompUniq f t).hom.app _ ≫ c)

end DeformationSolution

/-- **The reduction map of Stacks 08KZ followed by `i_* c`, read on the base**: its transpose along
`f'` is the transpose `𝒥 ⟶ (f ≫ t)_* 𝒢` of `c`, so it depends only on `f`, `t` and `c`. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSpaceThickening.MorphismOfThickenings.homEquiv_firstOrderSurjection (D : Stacks.AlgebraicGeometry.RingedSpaceThickening.MorphismOfThickenings.{u})
    (hi : Stacks.AlgebraicGeometry.RingedSpaceThickening.IsFirstOrderThickening D.i) (ht : Stacks.AlgebraicGeometry.RingedSpaceThickening.IsFirstOrderThickening D.t)
    {G : SheafOfModules.{u} (Stacks.structureSheafRing D.X)}
    (c : (modulePullback D.f).obj ((modulePullback D.t).obj D.idealJ) ⟶ G) :
    (modulePullbackPushforwardAdjunction D.f').homEquiv _ _
        (D.firstOrderSurjection hi ht ≫ (modulePushforward D.i).map c) =
      Stacks.AlgebraicGeometry.RingedSpaceThickening.DeformationSolution.baseIdealMap D.t D.f G c ≫
        eqToHom (congrArg (fun g => (modulePushforward g).obj G) D.comm.symm) := by
  have h : D.firstOrderSurjection hi ht ≫ (modulePushforward D.i).map c =
      (modulePullbackPushforwardAdjunction D.i).homEquiv _ _
        (D.reducedPullbackComparison.hom ≫ c) := by
    rw [Adjunction.homEquiv_unit, Functor.map_comp, Stacks.AlgebraicGeometry.RingedSpaceThickening.MorphismOfThickenings.firstOrderSurjection,
      Category.assoc]
  have hcomp : ∀ y : (modulePullback D.i).obj ((modulePullback D.f').obj D.idealJ) ⟶ G,
      (modulePullbackPushforwardAdjunction D.f').homEquiv _ _
          ((modulePullbackPushforwardAdjunction D.i).homEquiv _ _ y) =
        ((modulePullbackPushforwardAdjunction D.f').comp
          (modulePullbackPushforwardAdjunction D.i)).homEquiv _ _ y := by
    intro y
    rw [Adjunction.comp_homEquiv]
    rfl
  have hr : D.reducedPullbackComparison.hom ≫ c =
      (modulePullbackCompUniq D.i D.f').inv.app D.idealJ ≫
        (eqToHom (congrArg (fun h : D.X ⟶ D.S' => (modulePullback h).obj D.idealJ) D.comm) ≫
          (modulePullbackCompUniq D.f D.t).hom.app D.idealJ ≫ c) := by
    simp only [Stacks.AlgebraicGeometry.RingedSpaceThickening.MorphismOfThickenings.reducedPullbackComparison, Iso.trans_hom, Iso.symm_hom,
      Iso.app_hom, eqToIso.hom, Category.assoc]
  rw [h, hcomp, hr, Stacks.AlgebraicGeometry.RingedSpaceThickening.homEquiv_compUniq_inv]
  exact Stacks.AlgebraicGeometry.RingedSpaceThickening.homEquiv_eqToHom_comp D.comm _ _ _

/-- If `x` after the reduction map of Stacks 08KZ and `i_* c` is `(f')^♯` restricted to the
pulled-back ideal, then read on the base that restriction is the map attached to `c` followed by
`f'_* x`. -/
private theorem _root_.Stacks.AlgebraicGeometry.RingedSpaceThickening.idealSheafι_comp_structureSheafModuleHom_of_ambient (D : Stacks.AlgebraicGeometry.RingedSpaceThickening.MorphismOfThickenings.{u})
    (hi : Stacks.AlgebraicGeometry.RingedSpaceThickening.IsFirstOrderThickening D.i) (ht : Stacks.AlgebraicGeometry.RingedSpaceThickening.IsFirstOrderThickening D.t)
    {G : SheafOfModules.{u} (Stacks.structureSheafRing D.X)}
    (c : (modulePullback D.f).obj ((modulePullback D.t).obj D.idealJ) ⟶ G)
    (x : (modulePushforward D.i).obj G ⟶ SheafOfModules.unit (Stacks.structureSheafRing D.X'))
    (h : D.firstOrderSurjection hi ht ≫ (modulePushforward D.i).map c ≫ x = D.ambientIdealMap) :
    Stacks.ClosedImmersion.idealSheafι D.t ≫ structureSheafModuleHom D.f' =
      Stacks.AlgebraicGeometry.RingedSpaceThickening.DeformationSolution.baseIdealMap D.t D.f G c ≫
        eqToHom (congrArg (fun g => (modulePushforward g).obj G) D.comm.symm) ≫
          (modulePushforward D.f').map x := by
  have e := congrArg ((modulePullbackPushforwardAdjunction D.f').homEquiv _ _) h
  rw [← Category.assoc, Adjunction.homEquiv_naturality_right,
    D.homEquiv_firstOrderSurjection hi ht c] at e
  exact (homEquiv_map_comp_pullbackUnitToUnit D.f' _ _).symm.trans
    (e.symm.trans (Category.assoc _ _ _))

namespace DeformationSolution

/-- The morphism of thickenings underlying a solution, as a reducible structure literal. -/
abbrev _root_.Stacks.AlgebraicGeometry.RingedSpaceThickening.DeformationSolution.square (Q : Stacks.AlgebraicGeometry.RingedSpaceThickening.DeformationSolution t ht f G c) : Stacks.AlgebraicGeometry.RingedSpaceThickening.MorphismOfThickenings.{u} :=
  { X := X, X' := Q.X', S := S, S' := S', i := Q.i, t := t, f := f, f' := Q.f',
    i_isThickening := Q.i_firstOrder.1, t_isThickening := ht.1, comm := Q.comm }

/-- The ideal inclusion of a solution, after the canonical reduction map of Stacks 08KZ and the
prescribed map, is the restriction of `(f')^♯` to the pulled-back ideal. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSpaceThickening.DeformationSolution.firstOrderSurjection_comp_idealInclusion (Q : Stacks.AlgebraicGeometry.RingedSpaceThickening.DeformationSolution t ht f G c) :
    Q.square.firstOrderSurjection Q.i_firstOrder ht ≫
        (modulePushforward Q.i).map c ≫ Q.idealInclusion =
      Q.square.ambientIdealMap := by
  let D := Q.square
  let g := (D.firstOrderIdealMap Q.i_firstOrder ht).val
  have hc : g ≫ Q.kernelIso.hom = (modulePushforward Q.i).map c := Q.compatibility
  have hc' : (modulePushforward Q.i).map c ≫ Q.kernelIso.inv = g := by
    rw [← hc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h1 : D.firstOrderSurjection Q.i_firstOrder ht ≫ g = D.idealMap.val :=
    (D.firstOrderIdealMap Q.i_firstOrder ht).property.1
  have h2 : D.idealMap.val ≫ kernel.ι Q.structureMap = D.ambientIdealMap := D.idealMap.property
  have e1 : (modulePushforward Q.i).map c ≫ (Q.kernelIso.inv ≫ kernel.ι Q.structureMap) =
      g ≫ kernel.ι Q.structureMap :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ kernel.ι Q.structureMap) hc')
  have e2 : D.firstOrderSurjection Q.i_firstOrder ht ≫ g ≫ kernel.ι Q.structureMap =
      D.ambientIdealMap :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ kernel.ι Q.structureMap) h1).trans h2)
  exact (congrArg (D.firstOrderSurjection Q.i_firstOrder ht ≫ ·) e1).trans e2

/-- The transpose along `f'` of the composite of the reduction map of Stacks 08KZ, the
prescribed map and the ideal inclusion of a solution. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSpaceThickening.DeformationSolution.homEquiv_ambientIdealMap (Q : Stacks.AlgebraicGeometry.RingedSpaceThickening.DeformationSolution t ht f G c) :
    (modulePullbackPushforwardAdjunction Q.f').homEquiv _ _
        Q.square.ambientIdealMap =
      Stacks.ClosedImmersion.idealSheafι t ≫ structureSheafModuleHom Q.f' :=
  homEquiv_map_comp_pullbackUnitToUnit Q.f' _ _

/-- The transpose along `f'` of a map out of `i_* 𝒢` precomposed with the reduction map of
Stacks 08KZ and the prescribed map. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSpaceThickening.DeformationSolution.homEquiv_firstOrderSurjection_comp (Q : Stacks.AlgebraicGeometry.RingedSpaceThickening.DeformationSolution t ht f G c)
    {Y : SheafOfModules.{u} (Stacks.structureSheafRing Q.X')} (x : (modulePushforward Q.i).obj G ⟶ Y) :
    (modulePullbackPushforwardAdjunction Q.f').homEquiv _ _
        ((Q.square.firstOrderSurjection Q.i_firstOrder ht ≫
          (modulePushforward Q.i).map c) ≫ x) =
      Stacks.AlgebraicGeometry.RingedSpaceThickening.DeformationSolution.baseIdealMap t f G c ≫
        eqToHom (congrArg (fun g => (modulePushforward g).obj G) Q.comm.symm) ≫
          (modulePushforward Q.f').map x := by
  rw [Adjunction.homEquiv_naturality_right,
    Q.square.homEquiv_firstOrderSurjection Q.i_firstOrder ht c]
  exact Category.assoc _ _ _

/-- **The ideal inclusion of a solution is determined by the prescribed map**: read on the base,
the restriction of `(f')^♯` to `𝒥` is the map `𝒥 ⟶ (f ≫ t)_* 𝒢` attached to `c` followed by the
ideal inclusion. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSpaceThickening.DeformationSolution.idealSheafι_comp_structureSheafModuleHom (Q : Stacks.AlgebraicGeometry.RingedSpaceThickening.DeformationSolution t ht f G c) :
    Stacks.ClosedImmersion.idealSheafι t ≫ structureSheafModuleHom Q.f' =
      Stacks.AlgebraicGeometry.RingedSpaceThickening.DeformationSolution.baseIdealMap t f G c ≫
        eqToHom (congrArg (fun g => (modulePushforward g).obj G) Q.comm.symm) ≫
          (modulePushforward Q.f').map Q.idealInclusion := by
  exact Stacks.AlgebraicGeometry.RingedSpaceThickening.idealSheafι_comp_structureSheafModuleHom_of_ambient Q.square Q.i_firstOrder ht c _
    Q.firstOrderSurjection_comp_idealInclusion

end DeformationSolution

/-- **A morphism of deformed spaces under `X` and over `S'` between two solutions is the identity
on the prescribed ideal**, as soon as the prescribed map `c` is invertible. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSpaceThickening.kernel_comm_of_comm [IsIso c] (Q₁ Q₂ : Stacks.AlgebraicGeometry.RingedSpaceThickening.DeformationSolution t ht f G c)
    (h : Q₁.X' ⟶ Q₂.X') (th : Q₁.i ≫ h = Q₂.i) (bh : h ≫ Q₂.f' = Q₁.f') :
    Q₂.idealInclusion ≫ structureSheafModuleHom h =
      (Stacks.AlgebraicGeometry.RingedSpaceThickening.pushforwardIsoOfComp Q₁.i h Q₂.i th).hom.app G ≫
        (modulePushforward h).map Q₁.idealInclusion := by
  have hfos := Q₂.square.firstOrderSurjection_epi Q₂.i_firstOrder ht
  refine (cancel_epi (Q₂.square.firstOrderSurjection Q₂.i_firstOrder ht ≫
      (modulePushforward Q₂.i).map c)).1 ?_
  refine ((modulePullbackPushforwardAdjunction Q₂.f').homEquiv _ _).injective ?_
  rw [Q₂.homEquiv_firstOrderSurjection_comp, Q₂.homEquiv_firstOrderSurjection_comp]
  have e₂ := Q₂.idealSheafι_comp_structureSheafModuleHom
  have e₁ := Q₁.idealSheafι_comp_structureSheafModuleHom
  obtain ⟨X'₁, i₁, f'₁, hi₁, comm₁, kI₁, compat₁⟩ := Q₁
  obtain ⟨X'₂, i₂, f'₂, hi₂, comm₂, kI₂, compat₂⟩ := Q₂
  dsimp only at h th bh e₁ e₂ ⊢
  subst th bh
  refine (?_ : _ = Stacks.ClosedImmersion.idealSheafι t ≫
    structureSheafModuleHom (h ≫ f'₂)).trans ?_
  · exact (congrArg (· ≫ (modulePushforward f'₂).map (structureSheafModuleHom h)) e₂).symm
  · exact e₁.trans rfl

/-- **The first-order ideal map of a solution is invertible when the prescribed map is**: by the
compatibility equation of Stacks 08U7 it is `i_* c` followed by the inverse of the
identification of the ideal with `𝒢`. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSpaceThickening.DeformationSolution.isIso_firstOrderIdealMap [IsIso c]
    (Q : Stacks.AlgebraicGeometry.RingedSpaceThickening.DeformationSolution t ht f G c) :
    IsIso (Q.square.firstOrderIdealMap Q.i_firstOrder ht).val := by
  have hc : (Q.square.firstOrderIdealMap Q.i_firstOrder ht).val ≫ Q.kernelIso.hom =
      (modulePushforward Q.i).map c := Q.compatibility
  have : IsIso ((Q.square.firstOrderIdealMap Q.i_firstOrder ht).val ≫ Q.kernelIso.hom) := by
    rw [hc]
    infer_instance
  exact IsIso.of_isIso_comp_right _ Q.kernelIso.hom

/-- **A morphism of deformed spaces under `X` and over `S'` is a morphism of solutions**, when the
prescribed map `c` is invertible: its compatibility with the identifications of the two ideals
with `𝒢` is automatic (`kernel_comm_of_comm`). -/
noncomputable def _root_.Stacks.AlgebraicGeometry.RingedSpaceThickening.SolutionHom.ofComm [IsIso c] {Q₁ Q₂ : Stacks.AlgebraicGeometry.RingedSpaceThickening.DeformationSolution t ht f G c}
    (h : Q₁.X' ⟶ Q₂.X') (th : Q₁.i ≫ h = Q₂.i) (bh : h ≫ Q₂.f' = Q₁.f') :
    Stacks.AlgebraicGeometry.RingedSpaceThickening.SolutionHom Q₁ Q₂ where
  hom := h
  thickening_comm := th
  base_comm := bh
  kernel_comm := Stacks.AlgebraicGeometry.RingedSpaceThickening.kernel_comm_of_comm Q₁ Q₂ h th bh

/-- Two solutions with invertible prescribed map are isomorphic as soon as their deformed spaces
are related by a morphism under `X` and over `S'`. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSpaceThickening.isomorphic_of_comm [IsIso c] {Q₁ Q₂ : Stacks.AlgebraicGeometry.RingedSpaceThickening.DeformationSolution t ht f G c}
    (h : Q₁.X' ⟶ Q₂.X') (th : Q₁.i ≫ h = Q₂.i) (bh : h ≫ Q₂.f' = Q₁.f') : Stacks.AlgebraicGeometry.RingedSpaceThickening.Isomorphic Q₁ Q₂ :=
  (Stacks.AlgebraicGeometry.RingedSpaceThickening.isomorphic_iff_nonempty_solutionHom Q₁ Q₂).2 ⟨Stacks.AlgebraicGeometry.RingedSpaceThickening.SolutionHom.ofComm h th bh⟩

/-- The structure-sheaf map of an endomorphism equal to the identity is invertible. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSpaceThickening.isIso_structureSheafModuleHom_of_eq_id {Y : RingedSpace.{u, u}} (g : Y ⟶ Y)
    (hg : g = 𝟙 Y) : IsIso (structureSheafModuleHom g) := by
  subst hg
  have : structureSheafModuleHom (𝟙 Y) =
      (modulePushforwardId Y).inv.app (SheafOfModules.unit (Stacks.structureSheafRing Y)) := by
    ext U
    rfl
  rw [this]
  infer_instance

/-- The structure-sheaf map of an isomorphism of ringed spaces is a monomorphism. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSpaceThickening.mono_structureSheafModuleHom {Y Z : RingedSpace.{u, u}} (h : Y ⟶ Z) [IsIso h] :
    Mono (structureSheafModuleHom h) := by
  have : IsIso (structureSheafModuleHom h ≫ (modulePushforward h).map
      (structureSheafModuleHom (inv h))) :=
    Stacks.AlgebraicGeometry.RingedSpaceThickening.isIso_structureSheafModuleHom_of_eq_id (inv h ≫ h) (IsIso.inv_hom_id h)
  exact mono_of_mono (structureSheafModuleHom h)
    ((modulePushforward h).map (structureSheafModuleHom (inv h)))

/-- **Maps out of the transported pulled-back ideal agreeing with `(f')^♯` are natural.** For two
first order thickenings `i₁ : X ⟶ X'₁` and `i₁ ≫ h : X ⟶ X'₂` over `t`, with `h` over `S'`, let
`γⱼ` be maps out of the transported pulled-back ideal which after the reduction map of
Stacks 08KZ are the restriction of `(f'ⱼ)^♯` to the pulled-back ideal. Then `γ₂ ≫ h^♯` is the
pushforward along `h` of `γ₁`. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSpaceThickening.comp_structureSheafModuleHom_eq_of_ambient {X'₁ X'₂ : RingedSpace.{u, u}} (i₁ : X ⟶ X'₁)
    (hi₁ : Stacks.AlgebraicGeometry.RingedSpaceThickening.IsFirstOrderThickening i₁) (f'₂ : X'₂ ⟶ S') (h : X'₁ ⟶ X'₂)
    (comm₁ : i₁ ≫ (h ≫ f'₂) = f ≫ t) (hi₂ : Stacks.AlgebraicGeometry.RingedSpaceThickening.IsFirstOrderThickening (i₁ ≫ h))
    (comm₂ : (i₁ ≫ h) ≫ f'₂ = f ≫ t)
    (γ₁ : (modulePushforward i₁).obj
      ((modulePullback f).obj ((modulePullback t).obj
        (Stacks.AlgebraicGeometry.SheafOfModules.idealSheaf t))) ⟶
        SheafOfModules.unit (Stacks.structureSheafRing X'₁))
    (hγ₁ : (Stacks.AlgebraicGeometry.RingedSpaceThickening.thickeningSquare ht i₁ (h ≫ f'₂) hi₁ comm₁).firstOrderSurjection hi₁ ht ≫ γ₁ =
      (Stacks.AlgebraicGeometry.RingedSpaceThickening.thickeningSquare ht i₁ (h ≫ f'₂) hi₁ comm₁).ambientIdealMap)
    (γ₂ : (modulePushforward (i₁ ≫ h)).obj
      ((modulePullback f).obj ((modulePullback t).obj
        (Stacks.AlgebraicGeometry.SheafOfModules.idealSheaf t))) ⟶
        SheafOfModules.unit (Stacks.structureSheafRing X'₂))
    (hγ₂ : (Stacks.AlgebraicGeometry.RingedSpaceThickening.thickeningSquare ht (i₁ ≫ h) f'₂ hi₂ comm₂).firstOrderSurjection hi₂ ht ≫ γ₂ =
      (Stacks.AlgebraicGeometry.RingedSpaceThickening.thickeningSquare ht (i₁ ≫ h) f'₂ hi₂ comm₂).ambientIdealMap) :
    γ₂ ≫ structureSheafModuleHom h =
      (Stacks.AlgebraicGeometry.RingedSpaceThickening.pushforwardIsoOfComp i₁ h (i₁ ≫ h) rfl).hom.app _ ≫ (modulePushforward h).map γ₁ := by
  have hfos := (Stacks.AlgebraicGeometry.RingedSpaceThickening.thickeningSquare ht (i₁ ≫ h) f'₂ hi₂ comm₂).firstOrderSurjection_epi hi₂ ht
  have e₁ := Stacks.AlgebraicGeometry.RingedSpaceThickening.idealSheafι_comp_structureSheafModuleHom_of_ambient
    (Stacks.AlgebraicGeometry.RingedSpaceThickening.thickeningSquare ht i₁ (h ≫ f'₂) hi₁ comm₁) hi₁ ht (𝟙 _) γ₁ (by simpa using hγ₁)
  have a₂ : (modulePullbackPushforwardAdjunction f'₂).homEquiv _ _
      (Stacks.AlgebraicGeometry.RingedSpaceThickening.thickeningSquare ht (i₁ ≫ h) f'₂ hi₂ comm₂).ambientIdealMap =
      Stacks.ClosedImmersion.idealSheafι t ≫ structureSheafModuleHom f'₂ :=
    homEquiv_map_comp_pullbackUnitToUnit _ _ _
  have b₂ := (Stacks.AlgebraicGeometry.RingedSpaceThickening.thickeningSquare ht (i₁ ≫ h) f'₂ hi₂ comm₂).homEquiv_firstOrderSurjection hi₂ ht
    (𝟙 _)
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at b₂
  refine (cancel_epi ((Stacks.AlgebraicGeometry.RingedSpaceThickening.thickeningSquare ht (i₁ ≫ h) f'₂ hi₂ comm₂).firstOrderSurjection hi₂
    ht)).1 ?_
  refine ((modulePullbackPushforwardAdjunction f'₂).homEquiv _ _).injective ?_
  rw [← Category.assoc, hγ₂, Adjunction.homEquiv_naturality_right, a₂,
    Adjunction.homEquiv_naturality_right, b₂]
  exact e₁.trans rfl

/-- The first-order ideal map followed by the ideal inclusion is, after the reduction map of
Stacks 08KZ, the restriction of `(f')^♯` to the pulled-back ideal. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSpaceThickening.firstOrderSurjection_comp_firstOrderIdealMap_comp {X' : RingedSpace.{u, u}} (i : X ⟶ X')
    (f' : X' ⟶ S') (hi : Stacks.AlgebraicGeometry.RingedSpaceThickening.IsFirstOrderThickening i) (comm : i ≫ f' = f ≫ t) :
    (Stacks.AlgebraicGeometry.RingedSpaceThickening.thickeningSquare ht i f' hi comm).firstOrderSurjection hi ht ≫
        ((Stacks.AlgebraicGeometry.RingedSpaceThickening.thickeningSquare ht i f' hi comm).firstOrderIdealMap hi ht).val ≫
          Stacks.ClosedImmersion.idealSheafι i =
      (Stacks.AlgebraicGeometry.RingedSpaceThickening.thickeningSquare ht i f' hi comm).ambientIdealMap :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _)
        ((Stacks.AlgebraicGeometry.RingedSpaceThickening.thickeningSquare ht i f' hi comm).firstOrderIdealMap hi ht).property.1).trans
      (Stacks.AlgebraicGeometry.RingedSpaceThickening.thickeningSquare ht i f' hi comm).idealMap.property)

/-- **The first-order ideal map is invariant under isomorphism of thickenings**: if `h` is an
isomorphism under `X` and over `S'` and the first-order ideal map of the source is invertible, so
is that of the target. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSpaceThickening.isIso_firstOrderIdealMap_of_iso {X'₁ X'₂ : RingedSpace.{u, u}} (i₁ : X ⟶ X'₁)
    (f'₁ : X'₁ ⟶ S') (hi₁ : Stacks.AlgebraicGeometry.RingedSpaceThickening.IsFirstOrderThickening i₁) (comm₁ : i₁ ≫ f'₁ = f ≫ t)
    (i₂ : X ⟶ X'₂) (f'₂ : X'₂ ⟶ S') (hi₂ : Stacks.AlgebraicGeometry.RingedSpaceThickening.IsFirstOrderThickening i₂)
    (comm₂ : i₂ ≫ f'₂ = f ≫ t) (h : X'₁ ⟶ X'₂) [IsIso h] (th : i₁ ≫ h = i₂)
    (bh : h ≫ f'₂ = f'₁)
    [IsIso ((Stacks.AlgebraicGeometry.RingedSpaceThickening.thickeningSquare ht i₁ f'₁ hi₁ comm₁).firstOrderIdealMap hi₁ ht).val] :
    IsIso ((Stacks.AlgebraicGeometry.RingedSpaceThickening.thickeningSquare ht i₂ f'₂ hi₂ comm₂).firstOrderIdealMap hi₂ ht).val := by
  subst th bh
  set F₁ := ((Stacks.AlgebraicGeometry.RingedSpaceThickening.thickeningSquare ht i₁ (h ≫ f'₂) hi₁ comm₁).firstOrderIdealMap hi₁ ht).val
  set F₂ := ((Stacks.AlgebraicGeometry.RingedSpaceThickening.thickeningSquare ht (i₁ ≫ h) f'₂ hi₂ comm₂).firstOrderIdealMap hi₂ ht).val
  have nat := Stacks.AlgebraicGeometry.RingedSpaceThickening.comp_structureSheafModuleHom_eq_of_ambient (ht := ht) i₁ hi₁ f'₂ h comm₁ hi₂ comm₂
    (F₁ ≫ Stacks.ClosedImmersion.idealSheafι i₁)
    (Stacks.AlgebraicGeometry.RingedSpaceThickening.firstOrderSurjection_comp_firstOrderIdealMap_comp (ht := ht) i₁ (h ≫ f'₂) hi₁ comm₁)
    (F₂ ≫ Stacks.ClosedImmersion.idealSheafι (i₁ ≫ h))
    (Stacks.AlgebraicGeometry.RingedSpaceThickening.firstOrderSurjection_comp_firstOrderIdealMap_comp (ht := ht) (i₁ ≫ h) f'₂ hi₂ comm₂)
  have hra : (modulePushforward h).IsRightAdjoint := modulePushforward_isRightAdjoint h
  have := Stacks.AlgebraicGeometry.RingedSpaceThickening.mono_idealSheafι i₁
  have hmono₁ : Mono ((modulePushforward h).map (Stacks.ClosedImmersion.idealSheafι i₁)) :=
    Functor.map_mono _ _
  have w : (Stacks.ClosedImmersion.idealSheafι (i₁ ≫ h) ≫ structureSheafModuleHom h) ≫
      (modulePushforward h).map (structureSheafModuleHom i₁) = 0 :=
    (Category.assoc _ _ _).trans (kernel.condition _)
  let κ := kernel.lift _ _ w ≫
    inv (kernelComparison (structureSheafModuleHom i₁) (modulePushforward h))
  have h1 : inv (kernelComparison (structureSheafModuleHom i₁) (modulePushforward h)) ≫
      (modulePushforward h).map (Stacks.ClosedImmersion.idealSheafι i₁) =
      kernel.ι ((modulePushforward h).map (structureSheafModuleHom i₁)) := by
    rw [IsIso.inv_comp_eq, kernelComparison_comp_ι]
  have hκ : κ ≫ (modulePushforward h).map (Stacks.ClosedImmersion.idealSheafι i₁) =
      Stacks.ClosedImmersion.idealSheafι (i₁ ≫ h) ≫ structureSheafModuleHom h := by
    rw [Category.assoc, h1, kernel.lift_ι]
  let M := (modulePullback f).obj ((modulePullback t).obj
    (Stacks.AlgebraicGeometry.SheafOfModules.idealSheaf t))
  have e1 : (F₂ ≫ κ) ≫ (modulePushforward h).map (Stacks.ClosedImmersion.idealSheafι i₁) =
      F₂ ≫ (Stacks.ClosedImmersion.idealSheafι (i₁ ≫ h) ≫ structureSheafModuleHom h) := by
    rw [Category.assoc, hκ]
  have e2 : F₂ ≫ (Stacks.ClosedImmersion.idealSheafι (i₁ ≫ h) ≫ structureSheafModuleHom h) =
      ((Stacks.AlgebraicGeometry.RingedSpaceThickening.pushforwardIsoOfComp i₁ h (i₁ ≫ h) rfl).hom.app M ≫ (modulePushforward h).map F₁) ≫
        (modulePushforward h).map (Stacks.ClosedImmersion.idealSheafι i₁) := by
    refine ((Category.assoc _ _ _).symm.trans nat).trans ?_
    rw [Functor.map_comp, Category.assoc]
  have hfac := (cancel_mono _).1 (e1.trans e2)
  have hiso : IsIso (F₂ ≫ κ) := by
    rw [hfac]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _
      ((Stacks.AlgebraicGeometry.RingedSpaceThickening.pushforwardIsoOfComp i₁ h (i₁ ≫ h) rfl).app M).isIso_hom (Functor.map_isIso _ _)
  have := Stacks.AlgebraicGeometry.RingedSpaceThickening.mono_idealSheafι (i₁ ≫ h)
  have := Stacks.AlgebraicGeometry.RingedSpaceThickening.mono_structureSheafModuleHom h
  have hmκ : Mono κ := by
    have : Mono (κ ≫ (modulePushforward h).map (Stacks.ClosedImmersion.idealSheafι i₁)) := by
      rw [hκ]
      exact mono_comp _ _
    exact mono_of_mono _ ((modulePushforward h).map (Stacks.ClosedImmersion.idealSheafι i₁))
  have hκiso : IsIso κ := by
    have : IsSplitEpi κ := ⟨⟨⟨inv (F₂ ≫ κ) ≫ F₂, by simp⟩⟩⟩
    exact isIso_of_mono_of_epi κ
  exact IsIso.of_isIso_comp_right F₂ κ

end Hom

end AlgebraicGeometry.RingedSpaceThickening

