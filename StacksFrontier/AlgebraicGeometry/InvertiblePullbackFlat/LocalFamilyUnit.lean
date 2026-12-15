module

public import StacksFrontier.AlgebraicGeometry.InvertiblePullbackFlat.LocalFamilyAssembly
public import StacksFrontier.AlgebraicGeometry.InvertiblePullbackFlat.MultiplierUnitRatio

/-!
# The uniqueness sentence of Tag 0BD7 for a family built on arbitrary opens

The penultimate paragraph of [Stacks, Tag 0BD7] says of its multipliers that they are *unique up
to a unit of `𝒪_{Y, y}`*. `Stacks.InvertiblePullback.exists_isUnit_mul_germ_eq_of_`
`isPullMeromorphicFamily` proves that for a family whose sections live on the preimages
`φ^{-1}(A i)`. The family the paragraph actually produces does not: its sections live on opens
`V i` of `X` cut out by where `φ^*(g_i) s` happens to be regular, which is the shape of
`Stacks.InvertiblePullback.IsPullMeromorphicFamilyOn`.

Nothing in the argument needs the preimage. It is run on the intersection of the two generating
loci, an open contained in `V i ⊓ V j`, and the preimage enters only as an upper bound for that
intersection. This file carries the two steps over.

## Main results

* `Stacks.InvertiblePullback.restrict_pullback_eq_mul_of_isPullMeromorphicFamilyOn`: a relation
  between two members of the family on a common open of `V i` and `V j` is a relation between
  the pullbacks of their multipliers there.
* `Stacks.InvertiblePullback.exists_isUnit_mul_germ_eq_of_isPullMeromorphicFamilyOn`: hence the
  source's sentence — at a point where both members generate, the germs of the two multipliers
  at its image differ by a unit of `𝒪_{Y, φ(x)}`.

## Implementation notes

The tag is **withheld**: the family is a hypothesis here, and it is exhibited in
`StacksFrontier/AlgebraicGeometry/InvertiblePullbackFlat/LocalFamilyCover.lean`.

What these two results do *not* give is the hypothesis `hagree` of
`StacksFrontier/AlgebraicGeometry/InvertiblePullbackFlat/ChartSaturation.lean`. The route from a
unit germ to `hagree`,
`Stacks.InvertiblePullback.forall_mem_generatingLocus_iff_of_exists_base_germ_unit`, wants the
relation between the two sections on a whole preimage `φ^{-1}(A) ≤ V i ⊓ V j`, and a `V i` cut
out by regularity need contain no preimage at all. For a family on arbitrary opens `hagree` is
in fact false — two members with one multiplier, on nested opens, have nested loci, which differ
along a fibre leaving the smaller open.

What rules that counterexample out is the extra clause
`Stacks.InvertiblePullback.IsMaximalPullMeromorphicFamilyOn`, that each `V i` is the *largest*
open of `φ^{-1}(A i)` on which the product is regular: nested opens with one multiplier are then
equal. `hagree` is derived from it in
`StacksFrontier/AlgebraicGeometry/InvertiblePullbackFlat/LocalFamilyAgreement.lean`, and the germ
relation this file produces is the input to that derivation.

## References

* [Stacks Project, Tag 0BD7](https://stacks.math.columbia.edu/tag/0BD7)
* [Stacks Project, Tag 02OT](https://stacks.math.columbia.edu/tag/02OT)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open Stacks.Meromorphic

universe u

namespace Stacks.InvertiblePullback

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f]
    (L : _root_.SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
    (s : AlgebraicGeometry.MeromorphicSection X.sheaf L)
    {ι : Type*} {A : ι → Y.Opens} {V : ι → Opens X.toRingedSpace.carrier}
    (hVA : ∀ i, (V i : X.Opens) ≤ (f ⁻¹ᵁ A i : X.Opens))
    (g : ∀ i, (AlgebraicGeometry.totalQuotientSheafAsModule Y).val.obj (op (A i)))
    (t : ∀ i, L.val.obj (op (V i)))

include hVA in
/-- **A relation between the sections is a relation between the multipliers.** As
`Stacks.InvertiblePullback.restrict_pullback_eq_mul_of_isPullMeromorphicFamily`, for a family
whose members live on arbitrary opens `V i` of the preimages. -/
theorem restrict_pullback_eq_mul_of_isPullMeromorphicFamilyOn
    (hs : AlgebraicGeometry.IsRegularMeromorphicSection X.sheaf L s)
    (ht : IsPullMeromorphicFamilyOn f L s hVA g t)
    (i j : ι) {W : Opens X.toRingedSpace.carrier} (hWi : W ≤ V i) (hWj : W ≤ V j)
    (c : X.presheaf.obj (op W))
    (hc : L.val.restrictₛₗ (homOfLE hWi).op (t i)
      = c • L.val.restrictₛₗ (homOfLE hWj).op (t j)) :
    ((Stacks.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X)
        (AlgebraicGeometry.Scheme.totalQuotientSheaf X)).obj.map (homOfLE (hWi.trans (hVA i))).op).hom
          (((Scheme.ringSheafPullbackOfFlat f).hom.app (op (A i))).hom (g i))
      = ((AlgebraicGeometry.toTotalQuotientRingSheaf X).hom.app (op W)).hom c *
        ((Stacks.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X)
          (AlgebraicGeometry.Scheme.totalQuotientSheaf X)).obj.map (homOfLE (hWj.trans (hVA j))).op).hom
            (((Scheme.ringSheafPullbackOfFlat f).hom.app (op (A j))).hom (g j)) := by
  have key : ∀ (k : ι) (hWk : W ≤ V k),
      (((AlgebraicGeometry.meromorphicSectionSheaf X.sheaf L).unitHomEquiv.symm s).val.app (op W)).hom
          (((Stacks.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X)
            (AlgebraicGeometry.Scheme.totalQuotientSheaf X)).obj.map (homOfLE (hWk.trans (hVA k))).op).hom
              (((Scheme.ringSheafPullbackOfFlat f).hom.app (op (A k))).hom (g k)))
        = (((AlgebraicGeometry.toMeromorphicSectionSheafAsModule X L).val.app (op W)).hom
            (L.val.restrictₛₗ (homOfLE hWk).op (t k)) :
              ↑((AlgebraicGeometry.meromorphicSectionSheaf X.sheaf L).val.obj (op W))) := by
    intro k hWk
    have hsplit : (AlgebraicGeometry.meromorphicSectionSheaf X.sheaf L).val.restrictₛₗ
          (homOfLE (hWk.trans (hVA k))).op
          ((pullbackMeromorphicMul f L s).val.app (op (A k)) (g k))
        = (AlgebraicGeometry.meromorphicSectionSheafAsModule X L).val.restrictₛₗ (homOfLE hWk).op
            ((AlgebraicGeometry.meromorphicSectionSheafAsModule X L).val.restrictₛₗ (homOfLE (hVA k)).op
              ((pullbackMeromorphicMul f L s).val.app (op (A k)) (g k))) :=
      (AlgebraicGeometry.meromorphicSectionSheaf X.sheaf L).val.map_comp_apply
        (homOfLE (hVA k)).op (homOfLE hWk).op _
    rw [← restrict_pullbackMeromorphicMul_val_app f L s (A k) (hWk.trans (hVA k)) (g k), hsplit,
      ht k]
    exact (PresheafOfModules.naturality_apply (AlgebraicGeometry.toMeromorphicSectionSheafAsModule X L).val
      (homOfLE hWk).op (t k)).symm
  have hlin : ∀ (y : ↑(L.val.obj (op W)))
      (v : ↑((AlgebraicGeometry.meromorphicSectionSheaf X.sheaf L).val.obj (op W))),
      ((AlgebraicGeometry.toMeromorphicSectionSheafAsModule X L).val.app (op W)).hom y = v →
      ((AlgebraicGeometry.toMeromorphicSectionSheafAsModule X L).val.app (op W)).hom (c • y)
        = ((AlgebraicGeometry.toTotalQuotientRingSheaf X).hom.app (op W)).hom c • v := by
    rintro y v rfl
    exact LinearMap.map_smul ((AlgebraicGeometry.toMeromorphicSectionSheafAsModule X L).val.app (op W)).hom c y
  have hmul : ∀ (z : ↑((Stacks.Sheaves.Differentials.ringSheaf
        (J := Opens.grothendieckTopology X) (AlgebraicGeometry.Scheme.totalQuotientSheaf X)).obj.obj (op W)))
      (v : ↑((AlgebraicGeometry.meromorphicSectionSheaf X.sheaf L).val.obj (op W))),
      (((AlgebraicGeometry.meromorphicSectionSheaf X.sheaf L).unitHomEquiv.symm s).val.app (op W)).hom z = v →
      (((AlgebraicGeometry.meromorphicSectionSheaf X.sheaf L).unitHomEquiv.symm s).val.app (op W)).hom
          (((AlgebraicGeometry.toTotalQuotientRingSheaf X).hom.app (op W)).hom c * z)
        = ((AlgebraicGeometry.toTotalQuotientRingSheaf X).hom.app (op W)).hom c • v := by
    rintro z v rfl
    rw [← smul_eq_mul]
    exact map_smul _ _ _
  have hstep := hlin (L.val.restrictₛₗ (homOfLE hWj).op (t j)) _ rfl
  exact CategoryTheory.SheafOfModules.app_injective_of_mono hs (op W)
    (((key i hWi).trans (congrArg (fun y =>
        ((AlgebraicGeometry.toMeromorphicSectionSheafAsModule X L).val.app (op W)).hom y) hc)).trans
      (hstep.trans (hmul _ _ (key j hWj)).symm))

include hVA in
/-- **The uniqueness clause of [Stacks, Tag 0BD7] on the local ring of the base.** As
`Stacks.InvertiblePullback.exists_isUnit_mul_germ_eq_of_isPullMeromorphicFamily`, for a family
whose members live on arbitrary opens `V i` of the preimages. -/
theorem exists_isUnit_mul_germ_eq_of_isPullMeromorphicFamilyOn
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (hs : AlgebraicGeometry.IsRegularMeromorphicSection X.sheaf L s)
    (ht : IsPullMeromorphicFamilyOn f L s hVA g t)
    (i j : ι) {W : Opens X.toRingedSpace.carrier} {x : X} (hxW : x ∈ W)
    (hWi : W ≤ V i) (hWj : W ≤ V j)
    (c : X.presheaf.obj (op W)) (hcu : IsUnit c)
    (hc : L.val.restrictₛₗ (homOfLE hWi).op (t i)
      = c • L.val.restrictₛₗ (homOfLE hWj).op (t j))
    (hxi : f.base x ∈ A i) (hxj : f.base x ∈ A j) :
    ∃ v : ↑(Y.presheaf.stalk (f.base x)), IsUnit v ∧
      (AlgebraicGeometry.Scheme.totalQuotientSheaf Y).presheaf.germ (A i) (f.base x) hxi (g i)
        = AlgebraicGeometry.toTotalQuotientStalk Y (f.base x) v *
          (AlgebraicGeometry.Scheme.totalQuotientSheaf Y).presheaf.germ (A j) (f.base x) hxj (g j) := by
  have hpull : ∀ (k : ι) (hWk : W ≤ (f ⁻¹ᵁ A k : X.Opens)) (hxk : f.base x ∈ A k),
      (AlgebraicGeometry.Scheme.totalQuotientSheaf X).presheaf.germ W x hxW
          (((Stacks.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X)
            (AlgebraicGeometry.Scheme.totalQuotientSheaf X)).obj.map (homOfLE hWk).op).hom
              (((Scheme.ringSheafPullbackOfFlat f).hom.app (op (A k))).hom (g k)))
        = AlgebraicGeometry.totalQuotientStalkMap f x
            ((AlgebraicGeometry.Scheme.totalQuotientSheaf Y).presheaf.germ (A k) (f.base x) hxk (g k)) := by
    intro k hWk hxk
    rw [AlgebraicGeometry.totalQuotientStalkMap_germ f x (A k) hxk (g k)]
    exact TopCat.Presheaf.germ_res_apply (AlgebraicGeometry.Scheme.totalQuotientSheaf X).presheaf (homOfLE hWk) x hxW _
  have hkappa : (AlgebraicGeometry.Scheme.totalQuotientSheaf X).presheaf.germ W x hxW
        (((AlgebraicGeometry.toTotalQuotientRingSheaf X).hom.app (op W)).hom c)
      = AlgebraicGeometry.toTotalQuotientStalk X x (X.presheaf.germ W x hxW c) :=
    (TopCat.Presheaf.stalkFunctor_map_germ_apply W x hxW (AlgebraicGeometry.Scheme.toTotalQuotientSheaf X).hom c).symm
  have hgerm : AlgebraicGeometry.totalQuotientStalkMap f x
        ((AlgebraicGeometry.Scheme.totalQuotientSheaf Y).presheaf.germ (A i) (f.base x) hxi (g i))
      = AlgebraicGeometry.toTotalQuotientStalk X x (X.presheaf.germ W x hxW c) *
        AlgebraicGeometry.totalQuotientStalkMap f x
          ((AlgebraicGeometry.Scheme.totalQuotientSheaf Y).presheaf.germ (A j) (f.base x) hxj (g j)) := by
    rw [← hpull i (hWi.trans (hVA i)) hxi, ← hpull j (hWj.trans (hVA j)) hxj, ← hkappa]
    exact (congrArg (ConcreteCategory.hom ((AlgebraicGeometry.Scheme.totalQuotientSheaf X).presheaf.germ W x hxW))
        (restrict_pullback_eq_mul_of_isPullMeromorphicFamilyOn f L s hVA g t hs ht
          i j hWi hWj c hc)).trans
      (map_mul (ConcreteCategory.hom ((AlgebraicGeometry.Scheme.totalQuotientSheaf X).presheaf.germ W x hxW)) _ _)
  obtain ⟨p, q, d, hd, hpd, hqd⟩ := AlgebraicGeometry.exists_mul_toTotalQuotientStalk_eq₂ Y (f.base x)
    ((AlgebraicGeometry.Scheme.totalQuotientSheaf Y).presheaf.germ (A i) (f.base x) hxi (g i))
    ((AlgebraicGeometry.Scheme.totalQuotientSheaf Y).presheaf.germ (A j) (f.base x) hxj (g j))
  have hK : ∀ (a : ↑((AlgebraicGeometry.Scheme.totalQuotientSheaf Y).presheaf.stalk (f.base x)))
      (e r : ↑(Y.presheaf.stalk (f.base x))),
      a * AlgebraicGeometry.toTotalQuotientStalk Y (f.base x) e = AlgebraicGeometry.toTotalQuotientStalk Y (f.base x) r →
      AlgebraicGeometry.totalQuotientStalkMap f x a * AlgebraicGeometry.toTotalQuotientStalk X x ((f.stalkMap x).hom e)
        = AlgebraicGeometry.toTotalQuotientStalk X x ((f.stalkMap x).hom r) := by
    intro a e r h
    rw [← AlgebraicGeometry.totalQuotientStalkMap_toTotalQuotientStalk f x e,
      ← AlgebraicGeometry.totalQuotientStalkMap_toTotalQuotientStalk f x r,
      ← map_mul (AlgebraicGeometry.totalQuotientStalkMap f x), h]
  have hPi := hK _ d p hpd
  have hPj := hK _ d q hqd
  have hnum : AlgebraicGeometry.toTotalQuotientStalk X x ((f.stalkMap x).hom p)
      = AlgebraicGeometry.toTotalQuotientStalk X x
          (ConcreteCategory.hom (X.presheaf.germ W x hxW) c * (f.stalkMap x).hom q) := by
    rw [map_mul (AlgebraicGeometry.toTotalQuotientStalk X x), ← hPj, ← hPi, hgerm, mul_assoc]
  obtain ⟨v, hv, hvpq⟩ := AlgebraicGeometry.exists_isUnit_mul_eq_of_isUnit_stalkMap f x p q
    (hcu.map (ConcreteCategory.hom (X.presheaf.germ W x hxW)))
    (AlgebraicGeometry.toTotalQuotientStalk_injective X x hnum)
  exact ⟨v, hv, AlgebraicGeometry.eq_mul_of_numerator_eq_mul Y (f.base x) hd hpd hqd hvpq⟩

end Stacks.InvertiblePullback

end
