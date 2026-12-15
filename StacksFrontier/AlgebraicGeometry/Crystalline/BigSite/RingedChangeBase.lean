module

public import StacksFrontier.AlgebraicGeometry.Crystalline.BigSite.RingedStructureMorphism

/-!
# Change of divided power base, as a morphism of ringed topoi

[Stacks, Tag 07MG] asserts that, in the situation of [Stacks, Tag 07IC] -- a morphism of
divided power schemes `(S, I, γ) ⟶ (S', I', γ')` and a morphism `X ⟶ Y` over the closed fibres --
the square
```
(X/S)_CRIS ──f_CRIS──> (Y/S')_CRIS
    │                      │
    ▼                      ▼
Sh((Sch/S)_Zar) ──────> Sh((Sch/S')_Zar)
```
whose vertical arrows are the structure morphisms is a commutative diagram of *ringed* topoi.
`StacksFrontier.AlgebraicGeometry.Crystalline.BigSite.StructureMorphism` proves the commutativity of
the underlying square of topoi,
`Crystalline.GlobalCrystallineSituation.changeBaseStructureSquare`; this file carries the ring
structures.

The corners are ringed as in
`StacksFrontier.AlgebraicGeometry.Crystalline.BigSite.RingedStructureMorphism`: the big Zariski
topoi
by `𝒪 : T ↦ Γ(T, 𝒪_T)` and the big crystalline topoi by `U_{X/S}⁻¹𝒪`, the sheaf
`\underline{𝐆_a} : (U, T, δ) ↦ Γ(U, 𝒪_U)` of [Stacks, Tag 07IN] (that file records why this, and
not `𝒪_{X/S}`, is the structure sheaf for which the structure morphisms are morphisms of ringed
topoi).  The vertical arrows are `Crystalline.GlobalCrystallineSituation.structureMorphismRinged`
and the bottom arrow is `AlgebraicGeometry.zariskiOverRingedMorphism` along `S ⟶ S'`.

## Main definitions

* `Crystalline.GlobalCrystallineSituation.changeBaseRingedMorphism` -- the morphism of crystalline
  topoi `f_CRIS : (X/S)_CRIS ⟶ (Y/S')_CRIS` of [Stacks, Tag 07IC] as a morphism of ringed topoi.
  Its structure map is invertible.
* `Crystalline.GlobalCrystallineSituation.changeBaseZariskiSquareRinged` -- the square formed by
  `f_CRIS`, the two crystalline-to-Zariski comparisons and the big Zariski arrow along `X ⟶ Y`
  commutes as a square of ringed topoi.
* `Crystalline.GlobalCrystallineSituation.changeBaseStructureSquareRinged` -- the square of
  [Stacks, Tag 07MG] commutes as a square of ringed topoi.

## References

* [Stacks Project, Tag 07IC](https://stacks.math.columbia.edu/tag/07IC)
* [Stacks Project, Tag 07IN](https://stacks.math.columbia.edu/tag/07IN)
* [Stacks Project, Tag 07MG](https://stacks.math.columbia.edu/tag/07MG)
-/

namespace Stacks
@[expose] public section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open Stacks.Sheaves.ToposPushforward Stacks.Sheaves.ToposPullback

universe u

namespace AlgebraicGeometry

/-- **Equal morphisms of schemes give 2-isomorphic ringed big Zariski arrows.** -/
noncomputable def zariskiOverRingedMorphismCongr {X Y : Scheme.{u}} {a b : X ⟶ Y}
    (hab : a = b) :
    RingedToposHom.TwoIso.{u, u + 1, u + 1, u, u + 1, u + 1}
      (zariskiOverRingedMorphism a) (zariskiOverRingedMorphism b) := by
  subst hab
  exact RingedToposHom.TwoIso.refl.{u, u + 1, u + 1, u, u + 1, u + 1} _

end AlgebraicGeometry

namespace Crystalline.GlobalCrystallineSituation

section ChangeBase

variable (S S' : GlobalCrystallineSituation.{u}) (f : S.S ⟶ S'.S) (g : S.X ⟶ S'.X)
  (h : S.toClosedFiber ≫ DividedPowerScheme.closedFiberMap f = g ≫ S'.toClosedFiber)

/-- **The two routes `(X/S)_CRIS ⟶ Sh((Sch/Y)_Zar)` have isomorphic inverse images.**  The mate
of `Crystalline.GlobalCrystallineSituation.changeBaseZariskiSquare` under the two adjunctions. -/
noncomputable def changeBaseZariskiSquareInverseImage :
    ((zariskiComparison S').comp (changeBaseMorphism S S' f g h)).inverseImage ≅
      ((AlgebraicGeometry.zariskiOverMorphism g).comp (zariskiComparison S)).inverseImage :=
  Adjunction.leftAdjointUniq
    (((zariskiComparison S').comp (changeBaseMorphism S S' f g h)).adj.ofNatIsoRight
      (changeBaseZariskiSquare S S' f g h).symm)
    ((AlgebraicGeometry.zariskiOverMorphism g).comp (zariskiComparison S)).adj

/-- **The inverse image along `f_CRIS` of the structure sheaf of `(Y/S')_CRIS` is the structure
sheaf of `(X/S)_CRIS`.**  Both are the inverse image of `T ↦ Γ(T, 𝒪_T)` along a route from
`(X/S)_CRIS` to the big Zariski topos of `Y`, and
`Crystalline.GlobalCrystallineSituation.changeBaseZariskiSquare` identifies the two routes. -/
noncomputable def changeBaseStructureInverseImageIso :
    (inverseImageCommRingFunctor (changeBaseMorphism S S' f g h)).obj
        (crystallineZariskiRingedTopos S').O ≅
      (crystallineZariskiRingedTopos S).O :=
  (inverseImageCommRingComp (zariskiComparison S') (changeBaseMorphism S S' f g h)).app
      (AlgebraicGeometry.zariskiOverStructureSheaf S'.X) ≪≫
    pullbackCommRingSheafCongr (topology S) (changeBaseZariskiSquareInverseImage S S' f g h)
      (AlgebraicGeometry.zariskiOverStructureSheaf S'.X) ≪≫
    ((inverseImageCommRingComp (AlgebraicGeometry.zariskiOverMorphism g) (zariskiComparison S)).app
      (AlgebraicGeometry.zariskiOverStructureSheaf S'.X)).symm ≪≫
    (inverseImageCommRingFunctor (zariskiComparison S)).mapIso
      (AlgebraicGeometry.zariskiOverStructureInverseImageIso g)

/-- **Stacks Project, Tag 07MG.**  The morphism of crystalline topoi
`f_CRIS : (X/S)_CRIS ⟶ (Y/S')_CRIS` of [Stacks, Tag 07IC] as a morphism of ringed topoi -- the
top arrow of the square.  Its structure map is invertible, being the identification of the two
routes to the big Zariski topos of `Y`. -/
@[stacks 07MG "the top arrow of the square, as a morphism of ringed topoi"]
noncomputable def changeBaseRingedMorphism :
    AlgebraicGeometry.RingedToposHom (crystallineZariskiRingedTopos S) (crystallineZariskiRingedTopos S') :=
  AlgebraicGeometry.RingedToposHom.ofInverseImageIso (X := crystallineZariskiRingedTopos S)
    (Y := crystallineZariskiRingedTopos S') (changeBaseMorphism S S' f g h)
    (changeBaseStructureInverseImageIso S S' f g h)

@[simp]
theorem changeBaseRingedMorphism_toToposHom :
    (changeBaseRingedMorphism S S' f g h).toToposHom = changeBaseMorphism S S' f g h := rfl

/-- **The structure map of the ringed `f_CRIS` is invertible.** -/
theorem isIso_changeBaseRingedMorphism_fSharpInverseImage :
    IsIso (changeBaseRingedMorphism S S' f g h).fSharpInverseImage :=
  AlgebraicGeometry.RingedToposHom.isIso_fSharpInverseImage_ofInverseImageIso
    (X := crystallineZariskiRingedTopos S) (Y := crystallineZariskiRingedTopos S')
    (changeBaseMorphism S S' f g h) (changeBaseStructureInverseImageIso S S' f g h)

/-- The structure map of the ringed `f_CRIS`, in inverse-image form. -/
theorem changeBaseRingedMorphism_fSharpInverseImage :
    (changeBaseRingedMorphism S S' f g h).fSharpInverseImage =
      (changeBaseStructureInverseImageIso S S' f g h).hom :=
  AlgebraicGeometry.RingedToposHom.ofInverseImageIso_fSharpInverseImage
    (X := crystallineZariskiRingedTopos S) (Y := crystallineZariskiRingedTopos S')
    (changeBaseMorphism S S' f g h) (changeBaseStructureInverseImageIso S S' f g h)

/-- The four factors of the identification of inverse images along `f_CRIS`, spelled out. -/
theorem changeBaseStructureInverseImageIso_hom :
    (changeBaseStructureInverseImageIso S S' f g h).hom =
      (inverseImageCommRingComp (zariskiComparison S')
            (changeBaseMorphism S S' f g h)).hom.app (AlgebraicGeometry.zariskiOverStructureSheaf S'.X) ≫
        (pullbackCommRingSheafCongr (topology S)
            (changeBaseZariskiSquareInverseImage S S' f g h)
            (AlgebraicGeometry.zariskiOverStructureSheaf S'.X)).hom ≫
          (inverseImageCommRingComp (AlgebraicGeometry.zariskiOverMorphism g) (zariskiComparison S)).inv.app
              (AlgebraicGeometry.zariskiOverStructureSheaf S'.X) ≫
            (inverseImageCommRingFunctor (zariskiComparison S)).map
              (AlgebraicGeometry.zariskiOverStructureInverseImageIso g).hom :=
  rfl

/-- **The square of `f_CRIS` and the crystalline-to-Zariski comparisons, at the spelling of its
type carried by the two composites of morphisms of ringed topoi.** -/
noncomputable def changeBaseZariskiSquareRingedPushforward :
    (AlgebraicGeometry.RingedToposHom.comp (X := crystallineZariskiRingedTopos S)
      (Y := AlgebraicGeometry.zariskiOverRingedTopos S.X) (Z := AlgebraicGeometry.zariskiOverRingedTopos S'.X)
      (AlgebraicGeometry.zariskiOverRingedMorphism g) (zariskiComparisonRinged S)).toToposHom.pushforward ≅
    (AlgebraicGeometry.RingedToposHom.comp (X := crystallineZariskiRingedTopos S)
      (Y := crystallineZariskiRingedTopos S') (Z := AlgebraicGeometry.zariskiOverRingedTopos S'.X)
      (zariskiComparisonRinged S')
      (changeBaseRingedMorphism S S' f g h)).toToposHom.pushforward :=
  changeBaseZariskiSquare S S' f g h

/-- **The square formed by `f_CRIS`, the comparisons `U_{X/S}`, `U_{Y/S'}` and the big Zariski
arrow along `X ⟶ Y` commutes as a square of ringed topoi**: `U_{Y/S'} ∘ f_CRIS` and
`f_big ∘ U_{X/S}` are 2-isomorphic as morphisms of ringed topoi, the underlying 2-isomorphism of
topoi being `Crystalline.GlobalCrystallineSituation.changeBaseZariskiSquare`. -/
noncomputable def changeBaseZariskiSquareRinged :
    AlgebraicGeometry.RingedToposHom.TwoIso.{u, u + 1, u + 1, u, u + 1, u + 1}
      (AlgebraicGeometry.RingedToposHom.comp (X := crystallineZariskiRingedTopos S)
        (Y := AlgebraicGeometry.zariskiOverRingedTopos S.X) (Z := AlgebraicGeometry.zariskiOverRingedTopos S'.X)
        (AlgebraicGeometry.zariskiOverRingedMorphism g) (zariskiComparisonRinged S))
      (AlgebraicGeometry.RingedToposHom.comp (X := crystallineZariskiRingedTopos S)
        (Y := crystallineZariskiRingedTopos S') (Z := AlgebraicGeometry.zariskiOverRingedTopos S'.X)
        (zariskiComparisonRinged S') (changeBaseRingedMorphism S S' f g h)) :=
  AlgebraicGeometry.RingedToposHom.TwoIso.ofPushforwardIsoCommRing.{u, u + 1, u + 1, u, u + 1, u + 1}
    (changeBaseZariskiSquareRingedPushforward S S' f g h) (by
      have h1 : (inverseImageCommRingFunctor (changeBaseMorphism S S' f g h)).map
          (zariskiComparisonRinged S').fSharpInverseImage =
          𝟙 ((inverseImageCommRingFunctor (changeBaseMorphism S S' f g h)).obj
            (crystallineZariskiRingedTopos S').O) :=
        (congrArg (inverseImageCommRingFunctor (changeBaseMorphism S S' f g h)).map
          (zariskiComparisonRinged_fSharpInverseImage S')).trans
          (CategoryTheory.Functor.map_id _ _)
      have hf : (AlgebraicGeometry.RingedToposHom.comp (X := crystallineZariskiRingedTopos S)
            (Y := AlgebraicGeometry.zariskiOverRingedTopos S.X) (Z := AlgebraicGeometry.zariskiOverRingedTopos S'.X)
            (AlgebraicGeometry.zariskiOverRingedMorphism g) (zariskiComparisonRinged S)).fSharpInverseImage =
          (inverseImageCommRingComp (AlgebraicGeometry.zariskiOverMorphism g) (zariskiComparison S)).inv.app
              (AlgebraicGeometry.zariskiOverStructureSheaf S'.X) ≫
            (inverseImageCommRingFunctor (zariskiComparison S)).map
              (AlgebraicGeometry.zariskiOverStructureInverseImageIso g).hom :=
        (AlgebraicGeometry.RingedToposHom.comp_fSharpInverseImage_eq
            (AlgebraicGeometry.zariskiOverRingedMorphism g) (zariskiComparisonRinged S)).trans
          (congrArg (fun m ↦ (inverseImageCommRingComp (AlgebraicGeometry.zariskiOverMorphism g)
                (zariskiComparison S)).inv.app (AlgebraicGeometry.zariskiOverStructureSheaf S'.X) ≫ m)
            (((congrArg (fun m ↦ (inverseImageCommRingFunctor (zariskiComparison S)).map m ≫
                    (zariskiComparisonRinged S).fSharpInverseImage)
                  (AlgebraicGeometry.zariskiOverRingedMorphism_fSharpInverseImage g)).trans
                (congrArg (fun m ↦ (inverseImageCommRingFunctor (zariskiComparison S)).map
                    (AlgebraicGeometry.zariskiOverStructureInverseImageIso g).hom ≫ m)
                  (zariskiComparisonRinged_fSharpInverseImage S))).trans
              (Category.comp_id _)))
      have hg : (AlgebraicGeometry.RingedToposHom.comp (X := crystallineZariskiRingedTopos S)
            (Y := crystallineZariskiRingedTopos S') (Z := AlgebraicGeometry.zariskiOverRingedTopos S'.X)
            (zariskiComparisonRinged S')
            (changeBaseRingedMorphism S S' f g h)).fSharpInverseImage =
          (pullbackCommRingSheafCongr (topology S)
              (changeBaseZariskiSquareInverseImage S S' f g h)
              (AlgebraicGeometry.zariskiOverStructureSheaf S'.X)).hom ≫
            (inverseImageCommRingComp (AlgebraicGeometry.zariskiOverMorphism g) (zariskiComparison S)).inv.app
                (AlgebraicGeometry.zariskiOverStructureSheaf S'.X) ≫
              (inverseImageCommRingFunctor (zariskiComparison S)).map
                (AlgebraicGeometry.zariskiOverStructureInverseImageIso g).hom :=
        (AlgebraicGeometry.RingedToposHom.comp_fSharpInverseImage_eq
            (zariskiComparisonRinged S') (changeBaseRingedMorphism S S' f g h)).trans
          ((congrArg (fun m ↦ (inverseImageCommRingComp (zariskiComparison S')
                  (changeBaseMorphism S S' f g h)).inv.app
                (AlgebraicGeometry.zariskiOverStructureSheaf S'.X) ≫ m)
              (((congrArg (fun m ↦ (inverseImageCommRingFunctor
                      (changeBaseMorphism S S' f g h)).map
                        (zariskiComparisonRinged S').fSharpInverseImage ≫ m)
                    (changeBaseRingedMorphism_fSharpInverseImage S S' f g h)).trans
                  ((congrArg (fun m ↦ m ≫
                        (changeBaseStructureInverseImageIso S S' f g h).hom) h1).trans
                    (Category.id_comp _))).trans
                (changeBaseStructureInverseImageIso_hom S S' f g h))).trans
            (Iso.inv_hom_id_app_assoc _ _ _))
      rw [hf, hg]
      rfl)

/-- **Stacks Project, Tag 07MG.**  The square
```
(X/S)_CRIS ──f_CRIS──> (Y/S')_CRIS
    │                      │
    ▼                      ▼
Sh((Sch/S)_Zar) ──────> Sh((Sch/S')_Zar)
```
whose vertical arrows are the structure morphisms is a commutative diagram of *ringed* topoi: the
two composites `(X/S)_CRIS ⟶ Sh((Sch/S')_Zar)` are 2-isomorphic as morphisms of ringed topoi.
It is pasted out of the ringed square of
`Crystalline.GlobalCrystallineSituation.changeBaseZariskiSquareRinged` and the ringed big Zariski
triangles along `X ⟶ Y ⟶ S'` and `X ⟶ S ⟶ S'`, which have the same composite. -/
@[stacks 07MG "the square of structure morphisms is a commutative diagram of ringed topoi"]
noncomputable def changeBaseStructureSquareRinged :
    AlgebraicGeometry.RingedToposHom.TwoIso.{u, u + 1, u + 1, u, u + 1, u + 1}
      (AlgebraicGeometry.RingedToposHom.comp (X := crystallineZariskiRingedTopos S)
        (Y := AlgebraicGeometry.zariskiOverRingedTopos S.S.scheme) (Z := AlgebraicGeometry.zariskiOverRingedTopos S'.S.scheme)
        (AlgebraicGeometry.zariskiOverRingedMorphism f.hom) (structureMorphismRinged S))
      (AlgebraicGeometry.RingedToposHom.comp (X := crystallineZariskiRingedTopos S)
        (Y := crystallineZariskiRingedTopos S') (Z := AlgebraicGeometry.zariskiOverRingedTopos S'.S.scheme)
        (structureMorphismRinged S') (changeBaseRingedMorphism S S' f g h)) :=
  -- `f_big ∘ (b_S ∘ U_{X/S}) ≅ (f_big ∘ b_S) ∘ U_{X/S} ≅ (b_{S'} ∘ g_big) ∘ U_{X/S}`
  ((AlgebraicGeometry.RingedToposHom.TwoIso.associator (zariskiComparisonRinged S)
        (AlgebraicGeometry.zariskiOverRingedMorphism (sourceToBase S)) (AlgebraicGeometry.zariskiOverRingedMorphism f.hom)).trans
      (AlgebraicGeometry.RingedToposHom.TwoIso.whiskerLeft.{u, u + 1, u + 1, u, u + 1, u + 1, u, u + 1, u + 1}
        (zariskiComparisonRinged S)
        (((AlgebraicGeometry.zariskiOverRingedMorphismComp (sourceToBase S) f.hom).trans
            (AlgebraicGeometry.zariskiOverRingedMorphismCongr (comp_sourceToBase (h := h)).symm)).trans
          (AlgebraicGeometry.zariskiOverRingedMorphismComp g (sourceToBase S')).symm))).trans
    -- `≅ b_{S'} ∘ (g_big ∘ U_{X/S}) ≅ b_{S'} ∘ (U_{Y/S'} ∘ f_CRIS) ≅ (b_{S'} ∘ U_{Y/S'}) ∘ f_CRIS`
    (((AlgebraicGeometry.RingedToposHom.TwoIso.associator (zariskiComparisonRinged S)
          (AlgebraicGeometry.zariskiOverRingedMorphism g) (AlgebraicGeometry.zariskiOverRingedMorphism (sourceToBase S'))).symm.trans
        (AlgebraicGeometry.RingedToposHom.TwoIso.whiskerRight (changeBaseZariskiSquareRinged S S' f g h)
          (AlgebraicGeometry.zariskiOverRingedMorphism (sourceToBase S')))).trans
      (AlgebraicGeometry.RingedToposHom.TwoIso.associator (changeBaseRingedMorphism S S' f g h)
        (zariskiComparisonRinged S') (AlgebraicGeometry.zariskiOverRingedMorphism (sourceToBase S'))))

end ChangeBase

end Crystalline.GlobalCrystallineSituation

end
end Stacks
