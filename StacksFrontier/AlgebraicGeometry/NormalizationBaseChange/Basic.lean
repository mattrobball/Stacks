module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.Functorial
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.Scheme
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.Normalization
public import StacksCore.Tactic.StacksAttribute
public import StacksFrontier.Topology.Irreducible.GenericPoints

/-!
# Normalization and extension of the ground field

Let `X` be a scheme locally of finite type over a field `k` and let `K/k` be an extension of
fields.  The normalization of the base change `X_K` maps canonically to the base change of the
normalization of `X`.

The construction is the one of the source: a flat morphism carries generic points to generic
points, so it induces a morphism on the coproducts of the generic-point residue spectra, and
functoriality of relative normalization then supplies a morphism of normalizations over it.
Applying this to the projection `X_K ⟶ X`, which is flat because `Spec K ⟶ Spec k` is, and
pairing the result with the structure morphism of `X_K` gives the comparison morphism into the
fibre product.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.genericPointResidueSpectrumMap` is the morphism of generic-point
  residue spectra induced by a flat morphism.
* `AlgebraicGeometry.normalizationSchemeMap` is the morphism of normalizations induced by a flat
  morphism.
* `AlgebraicGeometry.baseChangeNormalization` is the base change to `K` of the normalization
  morphism of `X`.
* `AlgebraicGeometry.normalizationBaseChangeComparison` is the canonical comparison from the
  normalization after base change to the base change of the normalization.

## Main results

* `AlgebraicGeometry.mem_genericPoints_of_generalizingMap`: a map along which generalizations
  lift carries generic points to generic points.
* `AlgebraicGeometry.normalizationSchemeMap_normalization`: the induced morphism of
  normalizations commutes with the normalization morphisms.
* `AlgebraicGeometry.normalizationBaseChangeComparison_comp_fst` and
  `AlgebraicGeometry.normalizationBaseChangeComparison_comp_snd` identify the two projections of
  the comparison, and
  `AlgebraicGeometry.normalizationBaseChangeComparison_comp_baseChangeNormalization` identifies
  its composite with the base-changed normalization morphism.

## Implementation notes

Schemes over a field are represented as objects of the over category, and base change is the
pullback functor on that category.  Local finite type over a field implies local
Noetherianness, which supplies the finiteness of irreducible components of quasi-compact opens
required to normalize; this is
`AlgebraicGeometry.finite_irreducibleComponents_of_locallyOfFiniteType`.

The source deduces that the projection `X_K ⟶ X` carries generic points to generic points from
the fact that it is surjective, open and generizing.  Openness is not needed: lifting
generalizations alone gives the conclusion, and a flat morphism lifts generalizations by
`AlgebraicGeometry.Flat.generalizingMap`.  Flatness of the projection is base change from
`Spec K ⟶ Spec k`, which is flat because every module over a field is flat.

The two remaining assertions of Tag 0C3N — that the comparison is a universal homeomorphism in
general, and an isomorphism for a separable extension — are not proved here.

## References

* [Stacks Project, Tag 0C3N](https://stacks.math.columbia.edu/tag/0C3N)
-/

namespace Stacks
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits _root_.TopologicalSpace

universe u

namespace AlgebraicGeometry
open scoped _root_.AlgebraicGeometry

/-! ### Generic points and lifting of generalizations -/

/-- A map along which generalizations lift carries generic points of irreducible components to
generic points of irreducible components. -/
theorem mem_genericPoints_of_generalizingMap
    {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] [T0Space S] [T0Space T]
    [QuasiSober S] [QuasiSober T] {f : S → T} (hf : GeneralizingMap f)
    {x : S} (hx : x ∈ genericPoints S) : f x ∈ genericPoints T := by
  refine (TopologicalSpace.mem_genericPoints_iff_forall_specializes_eq (f x)).2 fun y hy ↦ ?_
  obtain ⟨x', hx', rfl⟩ := hf hy
  simp [(TopologicalSpace.mem_genericPoints_iff_forall_specializes_eq x).1 hx x' hx']

namespace Scheme
open scoped _root_.AlgebraicGeometry.Scheme

variable {X Y : AlgebraicGeometry.Scheme.{u}}

/-- A flat morphism of schemes carries generic points of irreducible components to generic
points of irreducible components. -/
@[ega "IV 2.3.4" "(iii), special case", sga "3 X 5.14.0" "more general"]
theorem Hom.mem_genericPoints_of_flat (f : X ⟶ Y) [AlgebraicGeometry.Flat f]
    {x : X} (hx : x ∈ genericPoints X) : f x ∈ genericPoints Y :=
  mem_genericPoints_of_generalizingMap (AlgebraicGeometry.Flat.generalizingMap f) hx

/-! ### Functoriality of the generic-point residue spectrum -/

/-- The morphism of generic-point residue spectra induced by a flat morphism: on the summand at
a generic point `η` it is the residue-field morphism at `η`, landing in the summand at the
image of `η`. -/
noncomputable def Hom.genericPointResidueSpectrumMap (f : X ⟶ Y) [AlgebraicGeometry.Flat f] :
    genericPointResidueSpectrum X ⟶ genericPointResidueSpectrum Y :=
  Sigma.desc fun η : genericPoints X ↦
    AlgebraicGeometry.Spec.map (f.residueFieldMap η.val) ≫
      Sigma.ι (fun ξ : genericPoints Y ↦ AlgebraicGeometry.Spec (.of (Y.residueField ξ.val)))
        ⟨f η.val, (mem_genericPoints_of_flat f η.property)⟩

/-- The restriction of `AlgebraicGeometry.Scheme.Hom.genericPointResidueSpectrumMap` to the
summand at a generic point. -/
theorem Hom.ι_genericPointResidueSpectrumMap (f : X ⟶ Y) [AlgebraicGeometry.Flat f] (η : genericPoints X) :
    Sigma.ι (fun η : genericPoints X ↦ AlgebraicGeometry.Spec (.of (X.residueField η.val))) η ≫
        (genericPointResidueSpectrumMap f) =
      AlgebraicGeometry.Spec.map (f.residueFieldMap η.val) ≫
        Sigma.ι (fun ξ : genericPoints Y ↦ AlgebraicGeometry.Spec (.of (Y.residueField ξ.val)))
          ⟨f η.val, (mem_genericPoints_of_flat f η.property)⟩ :=
  Sigma.ι_comp_desc _ _

/-- The induced morphism of generic-point residue spectra lies over the given morphism. -/
theorem Hom.genericPointResidueSpectrumMap_fromGenericPointResidueFields (f : X ⟶ Y) [AlgebraicGeometry.Flat f] :
    (genericPointResidueSpectrumMap f) ≫ fromGenericPointResidueFields Y =
      fromGenericPointResidueFields X ≫ f :=
  Sigma.hom_ext _ _ fun η ↦
    (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ fromGenericPointResidueFields Y)
          ((ι_genericPointResidueSpectrumMap f η))).trans <|
        (Category.assoc _ _ _).trans <|
          (congrArg (AlgebraicGeometry.Spec.map (f.residueFieldMap η.val) ≫ ·)
              (genericPointResidueSpectrum_ι_fromGenericPointResidueFields Y
                ⟨f η.val, (mem_genericPoints_of_flat f η.property)⟩)).trans <|
            (AlgebraicGeometry.Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f η.val).trans <|
              (congrArg (· ≫ f)
                  (genericPointResidueSpectrum_ι_fromGenericPointResidueFields X η)).symm.trans
                (Category.assoc _ _ _)

end Scheme

/-! ### Functoriality of the normalization of a scheme along a flat morphism -/

variable {X Y : AlgebraicGeometry.Scheme.{u}}

/-- The morphism of normalizations induced by a flat morphism of schemes whose quasi-compact
opens have finitely many irreducible components. -/
noncomputable def normalizationSchemeMap (f : X ⟶ Y) [AlgebraicGeometry.Flat f]
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite)
    (hY : ∀ U : Y.Opens, IsCompact (U : Set Y) → (irreducibleComponents U).Finite) :
    (Scheme.normalizationScheme X hX) ⟶ (Scheme.normalizationScheme Y hY) :=
  letI := Scheme.quasiCompactFromGenericPointResidueFields X hX
  letI := Scheme.quasiSeparatedFromGenericPointResidueFields X
  letI := Scheme.quasiCompactFromGenericPointResidueFields Y hY
  letI := Scheme.quasiSeparatedFromGenericPointResidueFields Y
  Scheme.Hom.normalizationMap (Scheme.fromGenericPointResidueFields Y)
    (Scheme.fromGenericPointResidueFields X) (Scheme.Hom.genericPointResidueSpectrumMap f) f
    (Scheme.Hom.genericPointResidueSpectrumMap_fromGenericPointResidueFields f)

/-- The induced morphism of normalizations commutes with the normalization morphisms. -/
theorem normalizationSchemeMap_normalization (f : X ⟶ Y) [AlgebraicGeometry.Flat f]
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite)
    (hY : ∀ U : Y.Opens, IsCompact (U : Set Y) → (irreducibleComponents U).Finite) :
    normalizationSchemeMap f hX hY ≫ (Scheme.normalization Y hY) = (Scheme.normalization X hX) ≫ f :=
  let := Scheme.quasiCompactFromGenericPointResidueFields X hX
  let := Scheme.quasiSeparatedFromGenericPointResidueFields X
  let := Scheme.quasiCompactFromGenericPointResidueFields Y hY
  let := Scheme.quasiSeparatedFromGenericPointResidueFields Y
  Scheme.Hom.normalizationMap_fromNormalization _ _ _ _ _

/-! ### The comparison for an extension of the ground field -/

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- `Spec` of an algebra over a field is flat, because every module over a field is flat.  In
particular this applies to an extension of fields. -/
theorem flat_specMap_algebraMap (k K : Type u) [Field k] [CommRing K] [Algebra k K] :
    AlgebraicGeometry.Flat (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
  rw [AlgebraicGeometry.Flat.SpecMap_iff]
  exact RingHom.flat_algebraMap_iff.mpr inferInstance

/-- The projection of a base change along an extension of fields is flat. -/
theorem flat_pullback_fst_specMap_algebraMap (X : Over (AlgebraicGeometry.Spec (.of k))) :
    AlgebraicGeometry.Flat (pullback.fst X.hom (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap k K)))) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @AlgebraicGeometry.Flat)
    (IsPullback.of_hasPullback X.hom
      (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap k K)))).flip (flat_specMap_algebraMap k K)

/-- The base change to `K` of the normalization morphism of `X`. -/
noncomputable def baseChangeNormalization
    (X : Over (AlgebraicGeometry.Spec (.of k))) [AlgebraicGeometry.LocallyOfFiniteType X.hom] :
    let σ := AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap k K))
    let hX := finite_irreducibleComponents_of_locallyOfFiniteType k X.hom
    ((Over.pullback σ).obj (Over.mk ((Scheme.normalization X.left hX) ≫ X.hom))).left ⟶
      ((Over.pullback σ).obj X).left :=
  ((Over.pullback (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap k K)))).map
    (Over.homMk ((Scheme.normalization X.left
      (finite_irreducibleComponents_of_locallyOfFiniteType k X.hom))))).left

/-- **Stacks Project, Tag 0C3N.** The canonical morphism from the normalization after extending
the ground field to the base change of the original normalization. -/
@[stacks 0C3N "canonical morphism"]
noncomputable def normalizationBaseChangeComparison
    (X : Over (AlgebraicGeometry.Spec (.of k))) [AlgebraicGeometry.LocallyOfFiniteType X.hom] :
    let σ := AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap k K))
    let Y := (Over.pullback σ).obj X
    letI : AlgebraicGeometry.LocallyOfFiniteType Y.hom := by
      dsimp [Y, σ]
      infer_instance
    let hX := finite_irreducibleComponents_of_locallyOfFiniteType k X.hom
    let hY := finite_irreducibleComponents_of_locallyOfFiniteType K Y.hom
    (Scheme.normalizationScheme Y.left) hY ⟶
      ((Over.pullback σ).obj
        (Over.mk ((Scheme.normalization X.left hX) ≫ X.hom))).left := by
  intro σ Y hX hY
  letI := flat_pullback_fst_specMap_algebraMap (K := K) X
  change (Scheme.normalizationScheme Y.left hY) ⟶ pullback ((Scheme.normalization X.left hX) ≫ X.hom) σ
  refine pullback.lift (normalizationSchemeMap (pullback.fst X.hom σ) hY hX)
    ((Scheme.normalization Y.left hY) ≫ Y.hom) ?_
  rw [← Category.assoc, normalizationSchemeMap_normalization, Category.assoc,
    Category.assoc, pullback.condition]
  rfl

/-- **Stacks Project, Tag 0C3N.** The projection of the comparison to the original normalization
is the canonical map induced by functoriality of relative normalization.  The map on
generic-point residue spectra is over the projection `X_K ⟶ X`. -/
@[stacks 0C3N "projection to the original normalization"]
theorem normalizationBaseChangeComparison_comp_fst
    (X : Over (AlgebraicGeometry.Spec (.of k))) [AlgebraicGeometry.LocallyOfFiniteType X.hom] :
    let σ := AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap k K))
    let Y := (Over.pullback σ).obj X
    letI : AlgebraicGeometry.LocallyOfFiniteType Y.hom := by
      dsimp [Y, σ]
      infer_instance
    let hX := finite_irreducibleComponents_of_locallyOfFiniteType k X.hom
    let hY := finite_irreducibleComponents_of_locallyOfFiniteType K Y.hom
    let fX := Scheme.fromGenericPointResidueFields X.left
    let fY := Scheme.fromGenericPointResidueFields Y.left
    letI : AlgebraicGeometry.QuasiCompact fX := Scheme.quasiCompactFromGenericPointResidueFields X.left hX
    letI : AlgebraicGeometry.QuasiSeparated fX := Scheme.quasiSeparatedFromGenericPointResidueFields X.left
    letI : AlgebraicGeometry.QuasiCompact fY := Scheme.quasiCompactFromGenericPointResidueFields Y.left hY
    letI : AlgebraicGeometry.QuasiSeparated fY := Scheme.quasiSeparatedFromGenericPointResidueFields Y.left
    ∃ (gY : Scheme.genericPointResidueSpectrum Y.left ⟶
        Scheme.genericPointResidueSpectrum X.left)
      (sq : gY ≫ fX = fY ≫ pullback.fst X.hom σ),
      normalizationBaseChangeComparison X ≫
          pullback.fst ((Scheme.normalization X.left hX) ≫ X.hom) σ =
        Scheme.Hom.normalizationMap fX fY gY (pullback.fst X.hom σ) sq := by
  intro σ Y hX hY fX fY
  have := flat_pullback_fst_specMap_algebraMap (K := K) X
  exact ⟨(Scheme.Hom.genericPointResidueSpectrumMap (pullback.fst X.hom σ)),
    (Scheme.Hom.genericPointResidueSpectrumMap_fromGenericPointResidueFields (pullback.fst X.hom σ)),
    pullback.lift_fst (f := (Scheme.normalization X.left hX) ≫ X.hom) (g := σ) _ _ _⟩

/-- **Stacks Project, Tag 0C3N.** The projection of the comparison to `Spec K` is the structural
morphism of the normalized base change.  Together with the preceding projection formula, this
characterizes the map into the fibre product. -/
@[stacks 0C3N "projection to the extended base field"]
theorem normalizationBaseChangeComparison_comp_snd
    (X : Over (AlgebraicGeometry.Spec (.of k))) [AlgebraicGeometry.LocallyOfFiniteType X.hom] :
    let σ := AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap k K))
    let Y := (Over.pullback σ).obj X
    letI : AlgebraicGeometry.LocallyOfFiniteType Y.hom := by
      dsimp [Y, σ]
      infer_instance
    let hX := finite_irreducibleComponents_of_locallyOfFiniteType k X.hom
    normalizationBaseChangeComparison X ≫
        pullback.snd ((Scheme.normalization X.left hX) ≫ X.hom) σ =
      (Scheme.normalization Y.left (finite_irreducibleComponents_of_locallyOfFiniteType K Y.hom)) ≫
        Y.hom := by
  intro σ Y hX
  have := flat_pullback_fst_specMap_algebraMap (K := K) X
  exact pullback.lift_snd (f := (Scheme.normalization X.left hX) ≫ X.hom) (g := σ) _ _ _

/-- **Stacks Project, Tag 0C3N.** The canonical comparison commutes with the normalization
morphisms to the base-changed scheme. -/
@[stacks 0C3N "compatibility with normalization morphisms"]
theorem normalizationBaseChangeComparison_comp_baseChangeNormalization
    (X : Over (AlgebraicGeometry.Spec (.of k))) [AlgebraicGeometry.LocallyOfFiniteType X.hom] :
    let σ := AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap k K))
    let Y := (Over.pullback σ).obj X
    letI : AlgebraicGeometry.LocallyOfFiniteType Y.hom := by
      dsimp [Y, σ]
      infer_instance
    normalizationBaseChangeComparison X ≫ baseChangeNormalization X =
      (Scheme.normalization Y.left (finite_irreducibleComponents_of_locallyOfFiniteType K Y.hom)) := by
  intro σ Y
  let hX := finite_irreducibleComponents_of_locallyOfFiniteType k X.hom
  have := flat_pullback_fst_specMap_algebraMap (K := K) X
  have hfst : baseChangeNormalization X ≫
      pullback.fst X.hom (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap k K))) =
        pullback.fst ((Scheme.normalization X.left hX) ≫ X.hom)
            (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap k K))) ≫
          (Scheme.normalization X.left hX) :=
    pullback.lift_fst _ _ _
  have hsnd : baseChangeNormalization X ≫
      pullback.snd X.hom (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap k K))) =
        pullback.snd ((Scheme.normalization X.left hX) ≫ X.hom)
          (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
    pullback.lift_snd _ _ _
  obtain ⟨gY, sq, hcomp⟩ := normalizationBaseChangeComparison_comp_fst (K := K) X
  simp only [Y, σ]
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, hfst, ← Category.assoc, hcomp,
      Scheme.Hom.normalizationMap_fromNormalization]
  · rw [Category.assoc, hsnd, normalizationBaseChangeComparison_comp_snd (K := K) X]
    rfl

end AlgebraicGeometry

end
end Stacks
