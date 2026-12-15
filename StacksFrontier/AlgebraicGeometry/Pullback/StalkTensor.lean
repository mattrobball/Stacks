module

public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.RingTheory.Flat.Localization
public import StacksFrontier.AlgebraicGeometry.Pullback.StalkFromSpecStalk

/-!
# The local rings of a fibre product over an affine base

Let `A → B` be a homomorphism of commutative rings, let `X` be a scheme over `Spec A` and let

```
W = X ×_{Spec A} Spec B
```

be the base change of `X` along `Spec B → Spec A`, with first projection `pr : W ⟶ X`. Fix a
point `w` of `W` and let `x = pr w` be its image. **Then the local ring of `W` at `w` is a
localization of `𝒪_{X, x} ⊗[A] B` at a prime ideal**, namely at the contraction of its own
maximal ideal along the canonical map

```
𝒪_{X, x} ⊗[A] B → 𝒪_{W, w}
```

whose two components are the map on local rings induced by `pr` and the structure map of `W` as
a `B`-scheme. In particular the local rings of a base change are not merely tensor products of
local rings: one must still localize, because a tensor product of a local ring with another ring
has in general many primes above the maximal ideal, one for each point of the fibre.

The proof is a flatness argument rather than a computation with affine opens. The canonical map
is realized geometrically: `𝒪_{X, x} ⊗[A] B` is the pushout of `A → 𝒪_{X, x}` with `A → B` in
the category of commutative rings, so `Spec (𝒪_{X, x} ⊗[A] B)` is the fibre product of
`Spec 𝒪_{X, x} → X` with `W → X`. That morphism `Spec (𝒪_{X, x} ⊗[A] B) ⟶ W` is a base change
of the canonical morphism `Spec 𝒪_{X, x} ⟶ X`, which is flat and a preimmersion; hence so is it,
and a flat preimmersion is an isomorphism on local rings. Comparing local rings at the closed
point of `Spec 𝒪_{W, w}` and using that the local rings of an affine scheme are localizations of
its ring of sections then gives the assertion.

## Main results

* `AlgebraicGeometry.exists_isLocalization_atPrime_stalk_tensorProduct`: the local ring of
  `X ×_{Spec A} Spec B` at a point `w` is a localization of `𝒪_{X, pr w} ⊗[A] B` at a prime,
  for the canonical ring map out of the tensor product, which is recorded together with its
  restrictions to the two tensor factors.
* `AlgebraicGeometry.specMap_stalkStructureMap`: the structure map `A → 𝒪_{X, x}` of a scheme
  over `Spec A` has `Spec` the canonical morphism `Spec 𝒪_{X, x} ⟶ X` followed by the structure
  morphism. This is the step used to read the structure map off the points of `Spec A`.

## Implementation notes

The tensor product is used in place of an abstract pushout: `CommRingCat.isPushout_tensorProduct`
exhibits `𝒪_{X, x} ⊗[A] B` as a pushout square in `CommRingCat` whose two legs are
`Algebra.TensorProduct.includeLeftRingHom` and `Algebra.TensorProduct.includeRight`, so the
canonical map and the two compatibilities in the statement are the universal map of that square
and its defining equations, and no identification of a pushout with a tensor product is needed.

The `A`-algebra structure on `𝒪_{X, x}` appearing in the statement is the one coming from the
morphism `X ⟶ Spec A`, written as the germ at `x` of the map on global sections; this is the
only `A`-algebra structure available, and it must be named in the statement because the tensor
product depends on it.

## References

* [Stacks Project, Tag 0C4Y](https://stacks.math.columbia.edu/tag/0C4Y), which is the case of a
  field extension `A → B`
-/

namespace Stacks
@[expose] public section

open CategoryTheory CategoryTheory.Limits

open scoped TensorProduct

universe u

namespace AlgebraicGeometry
open scoped _root_.AlgebraicGeometry

/-- For a morphism `f : X ⟶ Spec R` and a point `x` of `X`, the composite
`R → Γ(X, ⊤) → 𝒪_{X, x}` of the map on global sections with the germ at `x` has `Spec` the
canonical morphism `Spec 𝒪_{X, x} ⟶ X` followed by `f`. In other words, `Spec 𝒪_{X, x} ⟶ X`
is a morphism of schemes over `Spec R`. -/
lemma specMap_stalkStructureMap {R : CommRingCat.{u}} {X : AlgebraicGeometry.Scheme.{u}}
    (f : X ⟶ AlgebraicGeometry.Spec R) (x : X) :
    AlgebraicGeometry.Spec.map ((AlgebraicGeometry.Scheme.ΓSpecIso R).inv ≫ f.appTop ≫ X.presheaf.germ ⊤ x trivial) =
      X.fromSpecStalk x ≫ f := by
  rw [AlgebraicGeometry.Spec.map_comp, AlgebraicGeometry.Spec.map_comp, ← AlgebraicGeometry.Scheme.fromSpecStalk_toSpecΓ]
  simp only [Category.assoc]
  rw [← AlgebraicGeometry.Scheme.toSpecΓ_naturality_assoc]
  simp only [AlgebraicGeometry.toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

/-- If `g : Spec 𝒪_{W, w} ⟶ Y` composed with a flat preimmersion `v : Y ⟶ W` is the canonical
morphism `Spec 𝒪_{W, w} ⟶ W`, then `g` identifies the local ring of `Y` at the image of the
closed point with `𝒪_{W, w}`. -/
lemma isIso_stalkClosedPointTo_of_comp_eq_fromSpecStalk {W Y : AlgebraicGeometry.Scheme.{u}} {w : W}
    (g : AlgebraicGeometry.Spec (W.presheaf.stalk w) ⟶ Y) (v : Y ⟶ W) [AlgebraicGeometry.Flat v] [AlgebraicGeometry.IsPreimmersion v]
    (h : g ≫ v = W.fromSpecStalk w) : IsIso (AlgebraicGeometry.Scheme.stalkClosedPointTo g) := by
  have hgv : IsIso (AlgebraicGeometry.Scheme.stalkClosedPointTo (g ≫ v)) := by
    rw [h, AlgebraicGeometry.Scheme.stalkClosedPointTo_fromSpecStalk]
    infer_instance
  rw [AlgebraicGeometry.Scheme.stalkClosedPointTo_comp] at hgv
  exact (@isIso_comp_left_iff _ _ _ _ _ _ _ (isIso_stalkMap_of_flat_isPreimmersion v _)).mp hgv

/-- If a ring map `Φ : P ⟶ R` to a local ring identifies the local ring of `Spec P` at the image
of the closed point with `R`, then `R` is the localization of `P` at the contraction of its
maximal ideal. -/
lemma isLocalization_atPrime_of_isIso_stalkClosedPointTo {P R : CommRingCat.{u}}
    [IsLocalRing R] (Φ : P ⟶ R) [IsIso (AlgebraicGeometry.Scheme.stalkClosedPointTo (AlgebraicGeometry.Spec.map Φ))] :
    letI := Φ.hom.toAlgebra
    IsLocalization.AtPrime R (Ideal.comap Φ.hom (IsLocalRing.maximalIdeal R)) := by
  let q : AlgebraicGeometry.Spec P := AlgebraicGeometry.Spec.map Φ (IsLocalRing.closedPoint R)
  let ρ : (AlgebraicGeometry.Spec P).presheaf.stalk q ⟶ R := AlgebraicGeometry.Scheme.stalkClosedPointTo (AlgebraicGeometry.Spec.map Φ)
  have : IsIso ρ := ‹_›
  let : Algebra P ((AlgebraicGeometry.Spec P).presheaf.stalk q) := AlgebraicGeometry.StructureSheaf.stalkAlgebra P q
  have hmap : CommRingCat.ofHom (algebraMap P ((AlgebraicGeometry.Spec P).presheaf.stalk q)) ≫ ρ = Φ := by
    change ((AlgebraicGeometry.Scheme.ΓSpecIso P).inv ≫ (AlgebraicGeometry.Spec P).presheaf.germ ⊤ q trivial) ≫ ρ = Φ
    rw [Category.assoc, AlgebraicGeometry.Scheme.germ_stalkClosedPointTo_Spec]
    simp
  let : Algebra P R := Φ.hom.toAlgebra
  let ae : ((AlgebraicGeometry.Spec P).presheaf.stalk q : Type u) ≃ₐ[P] R :=
    AlgEquiv.ofCommutes (asIso ρ).commRingCatIsoToRingEquiv
      (fun r => DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp hmap) r)
  have : q.asIdeal.IsPrime := q.isPrime
  have : IsLocalization.AtPrime ((AlgebraicGeometry.Spec P).presheaf.stalk q) q.asIdeal :=
    AlgebraicGeometry.StructureSheaf.IsLocalization.to_stalk P q
  exact IsLocalization.isLocalization_of_algEquiv q.asIdeal.primeCompl ae

/-- **The local ring of a fibre product over an affine base is a localization of a tensor
product at a prime ideal.** Let `A → B` be a homomorphism of commutative rings, let
`f : X ⟶ Spec A` be a scheme over `Spec A`, let `W = X ×_{Spec A} Spec B` with projections
`pr : W ⟶ X` and `sn : W ⟶ Spec B`, and let `w` be a point of `W`. There is a ring
homomorphism `ψ : 𝒪_{X, pr w} ⊗[A] B → 𝒪_{W, w}` restricting on the left factor to the map on
local rings induced by `pr` and on the right factor to the structure map of `W` over `Spec B`,
and `ψ` exhibits `𝒪_{W, w}` as the localization of `𝒪_{X, pr w} ⊗[A] B` at the prime ideal
obtained by contracting the maximal ideal of `𝒪_{W, w}` along `ψ`. -/
theorem exists_isLocalization_atPrime_stalk_tensorProduct
    (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    (X : AlgebraicGeometry.Scheme.{u}) (f : X ⟶ AlgebraicGeometry.Spec (.of A))
    (w : (pullback f (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap A B))) : AlgebraicGeometry.Scheme.{u})) :
    let W := (pullback f (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap A B))) : AlgebraicGeometry.Scheme.{u})
    let pr : W ⟶ X := pullback.fst f (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap A B)))
    let sn : W ⟶ AlgebraicGeometry.Spec (.of B) := pullback.snd f (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap A B)))
    letI : Algebra A (X.presheaf.stalk (pr w)) :=
      ((AlgebraicGeometry.Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop ≫
        X.presheaf.germ ⊤ (pr w) trivial).hom.toAlgebra
    ∃ ψ : X.presheaf.stalk (pr w) ⊗[A] B →+* W.presheaf.stalk w,
      ψ.comp Algebra.TensorProduct.includeLeftRingHom = (pr.stalkMap w).hom ∧
      ψ.comp Algebra.TensorProduct.includeRight.toRingHom =
        ((AlgebraicGeometry.Scheme.ΓSpecIso (.of B)).inv ≫ sn.appTop ≫ W.presheaf.germ ⊤ w trivial).hom ∧
      letI : Algebra (X.presheaf.stalk (pr w) ⊗[A] B) (W.presheaf.stalk w) := ψ.toAlgebra
      IsLocalization.AtPrime (W.presheaf.stalk w)
        (Ideal.comap ψ (IsLocalRing.maximalIdeal (W.presheaf.stalk w))) := by
  let b : CommRingCat.of A ⟶ CommRingCat.of B := CommRingCat.ofHom (algebraMap A B)
  let W := (pullback f (AlgebraicGeometry.Spec.map b) : AlgebraicGeometry.Scheme.{u})
  let pr : W ⟶ X := pullback.fst f (AlgebraicGeometry.Spec.map b)
  let sn : W ⟶ AlgebraicGeometry.Spec (.of B) := pullback.snd f (AlgebraicGeometry.Spec.map b)
  let a : CommRingCat.of A ⟶ X.presheaf.stalk (pr w) :=
    (AlgebraicGeometry.Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop ≫ X.presheaf.germ ⊤ (pr w) trivial
  let c : CommRingCat.of B ⟶ W.presheaf.stalk w :=
    (AlgebraicGeometry.Scheme.ΓSpecIso (.of B)).inv ≫ sn.appTop ≫ W.presheaf.germ ⊤ w trivial
  let : Algebra A (X.presheaf.stalk (pr w)) := a.hom.toAlgebra
  let P : CommRingCat.{u} := CommRingCat.of (X.presheaf.stalk (pr w) ⊗[A] B)
  let il : X.presheaf.stalk (pr w) ⟶ P :=
    CommRingCat.ofHom (R := X.presheaf.stalk (pr w))
      (S := X.presheaf.stalk (pr w) ⊗[A] B) Algebra.TensorProduct.includeLeftRingHom
  let ir : CommRingCat.of B ⟶ P :=
    CommRingCat.ofHom (R := B) (S := X.presheaf.stalk (pr w) ⊗[A] B)
      Algebra.TensorProduct.includeRight.toRingHom
  have hpo : IsPushout a b il ir :=
    CommRingCat.isPushout_tensorProduct A (X.presheaf.stalk (pr w)) B
  have ha : AlgebraicGeometry.Spec.map a = X.fromSpecStalk (pr w) ≫ f := specMap_stalkStructureMap f (pr w)
  have hc : AlgebraicGeometry.Spec.map c = W.fromSpecStalk w ≫ sn := specMap_stalkStructureMap sn w
  have hab : a ≫ pr.stalkMap w = b ≫ c := by
    apply AlgebraicGeometry.Spec.map_injective
    simp only [AlgebraicGeometry.Spec.map_comp, ha, hc, ← Category.assoc]
    rw [AlgebraicGeometry.Scheme.SpecMap_stalkMap_fromSpecStalk, Category.assoc, Category.assoc]
    exact congrArg (W.fromSpecStalk w ≫ ·) pullback.condition
  let Φ : P ⟶ W.presheaf.stalk w := hpo.desc (pr.stalkMap w) c hab
  have hleft : il ≫ Φ = pr.stalkMap w := hpo.inl_desc _ _ _
  have hright : ir ≫ Φ = c := hpo.inr_desc _ _ _
  refine ⟨Φ.hom, congrArg CommRingCat.Hom.hom hleft, congrArg CommRingCat.Hom.hom hright, ?_⟩
  let v : AlgebraicGeometry.Spec P ⟶ W := pullback.lift
    (AlgebraicGeometry.Spec.map il ≫ X.fromSpecStalk (pr w)) (AlgebraicGeometry.Spec.map ir) (by
      rw [Category.assoc, ← ha, ← AlgebraicGeometry.Spec.map_comp, ← AlgebraicGeometry.Spec.map_comp, hpo.w])
  have hvleft : v ≫ pr = AlgebraicGeometry.Spec.map il ≫ X.fromSpecStalk (pr w) := pullback.lift_fst _ _ _
  have hvright : v ≫ sn = AlgebraicGeometry.Spec.map ir := pullback.lift_snd _ _ _
  have hv : IsPullback v (AlgebraicGeometry.Spec.map il) pr (X.fromSpecStalk (pr w)) := by
    refine IsPullback.of_right (h₁₂ := sn) (h₂₂ := f) (v₁₃ := AlgebraicGeometry.Spec.map b) ?_ hvleft
      (IsPullback.of_hasPullback f (AlgebraicGeometry.Spec.map b)).flip
    rw [hvright, ← ha]
    exact (AlgebraicGeometry.isPullback_SpecMap_of_isPushout a b il ir hpo).flip
  have : AlgebraicGeometry.Flat v :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hv.flip (flat_fromSpecStalk X (pr w))
  have : AlgebraicGeometry.IsPreimmersion v :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hv.flip inferInstance
  have hfac : AlgebraicGeometry.Spec.map Φ ≫ v = W.fromSpecStalk w := by
    apply pullback.hom_ext
    · rw [Category.assoc, hvleft, ← Category.assoc, ← AlgebraicGeometry.Spec.map_comp, hleft,
        AlgebraicGeometry.Scheme.SpecMap_stalkMap_fromSpecStalk]
    · rw [Category.assoc, hvright, ← AlgebraicGeometry.Spec.map_comp, hright, hc]
  have := isIso_stalkClosedPointTo_of_comp_eq_fromSpecStalk _ v hfac
  exact isLocalization_atPrime_of_isIso_stalkClosedPointTo Φ

end AlgebraicGeometry

end
end Stacks
