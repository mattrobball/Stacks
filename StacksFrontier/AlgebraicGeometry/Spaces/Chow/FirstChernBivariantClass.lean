module

public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.BivariantCanonical
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.ChowCohomologyAlgebra
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.FlatPullbackFirstChernCapCanonical
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.GysinFlatPullbackSquareCanonical
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.ProperPushforwardFirstChernCapCanonical
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.RefinedGysinFirstChernCap
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.RelativeDimensionIso

/-!
# The first Chern class as a bivariant class

In Situation 0EDT let `X/B` be good and let `ℒ` be an invertible `𝒪_X`-module. Stacks 0ERM
asserts that `c₁(f^*ℒ) ∩ -` is a bivariant class of degree `1`. This module constructs the cap
operation `c₁ ∩ - : CH_k(Y') ⟶ CH_{k-1}(X')` on every good test space `g : Y' ⟶ X` and proves its
three compatibilities, the fields of Stacks 0ERJ at `f = 𝟙 X` and `p = 1`.

## Main definitions

* `AlgebraicGeometry.Space.firstChernBivariantCap`: the cap operation of Stacks 0ERM on a test
  space.
* `AlgebraicGeometry.Space.firstChernBivariantClass`: **Stacks 0ERM**, `c₁(f^*ℒ) ∩ -` as a
  bivariant class of degree `1` over the constructed Chow groups
  (`AlgebraicGeometry.Space.BivariantClassCanonical`).

## Main results

* `AlgebraicGeometry.Space.firstChernBivariantCap_proper_naturality`,
  `AlgebraicGeometry.Space.firstChernBivariantCap_flat_naturality` and
  `AlgebraicGeometry.Space.firstChernBivariantCap_gysin_naturality`: the fields (1), (2) and (3)
  of Stacks 0ERJ for the cap operation, at `f = 𝟙 X` and `p = 1`.

## References

* [Stacks Project, Tag 0ERM](https://stacks.math.columbia.edu/tag/0ERM)
* [Stacks Project, Tag 0ERB](https://stacks.math.columbia.edu/tag/0ERB)
* [Stacks Project, Tag 0EPD](https://stacks.math.columbia.edu/tag/0EPD)
* [Stacks Project, Tag 0EQR](https://stacks.math.columbia.edu/tag/0EQR)
* [Stacks Project, Tag 0EQT](https://stacks.math.columbia.edu/tag/0EQT)
* [Stacks Project, Tag 0ER6](https://stacks.math.columbia.edu/tag/0ER6)
* [Stacks Project, Tag 0ERJ](https://stacks.math.columbia.edu/tag/0ERJ)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

universe v u

namespace AlgebraicGeometry.Space

attribute [local instance] Stacks.AlgebraicGeometry.Space.pointTopology

/-! ### The cap operation of Stacks 0ERM and proper pushforward -/

section Cap

open CategoryTheory.Limits

variable (D : Stacks.AlgebraicGeometry.Space.BaseSpaceDimensionSituation.{u})

/-- Transporting a class along an equality of degrees is transporting a representative. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.chowGroupCanonicalDegreeCongr_chowClassCanonical {Y : D.Ambient}
    (sY : Y ⟶ D.space) (hY : D.IsGood sY) {k l : ℤ} (h : k = l) (x : Stacks.AlgebraicGeometry.Space.CycleGroup D sY k) :
    Stacks.AlgebraicGeometry.Space.chowGroupCanonicalDegreeCongr D sY hY h (Stacks.AlgebraicGeometry.Space.chowClassCanonical.{u + 1} D sY hY k x) =
      Stacks.AlgebraicGeometry.Space.chowClassCanonical.{u + 1} D sY hY l (Stacks.AlgebraicGeometry.Space.cycleGroupDegreeCongr D sY h x) := by
  subst h
  rfl

/-- Proper pushforward commutes with the transport along an equality of degrees. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.properCyclePushforward_cycleGroupDegreeCongr {Y Z : D.Ambient} (sY : Y ⟶ D.space)
    (hY : D.IsGood sY) (sZ : Z ⟶ D.space) (hZ : D.IsGood sZ) {q : Y ⟶ Z} (hqB : q ≫ sZ = sY)
    (hq : Stacks.AlgebraicGeometry.Space.IsQuasiCompact D.site D.base D.base_mem q) {k l : ℤ} (h : k = l)
    (x : Stacks.AlgebraicGeometry.Space.CycleGroup D sY k) :
    Stacks.AlgebraicGeometry.Space.properCyclePushforward D sY hY sZ hZ hqB hq l (Stacks.AlgebraicGeometry.Space.cycleGroupDegreeCongr D sY h x) =
      Stacks.AlgebraicGeometry.Space.cycleGroupDegreeCongr D sZ h (Stacks.AlgebraicGeometry.Space.properCyclePushforward D sY hY sZ hZ hqB hq k x) := by
  subst h
  rfl

/-- Flat pullback commutes with the transport along equalities of degrees. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.flatPullbackMap_cycleGroupDegreeCongr {Y Z : D.Ambient} (sY : Y ⟶ D.space)
    (hY : D.IsGood sY) (sZ : Z ⟶ D.space) (hZ : D.IsGood sZ) (q : Y ⟶ Z) (hqB : q ≫ sZ = sY)
    (r : ℕ) (hq : Stacks.AlgebraicGeometry.Space.IsFlat D.site D.base D.base_mem q)
    (hr : Stacks.AlgebraicGeometry.Space.HasRelativeDimension r D.site D.base D.base_mem q) {m m' n n' : ℤ} (hm : m = m')
    (hn : n = n') (hmn : m + (r : ℤ) = n) (hmn' : m' + (r : ℤ) = n') (x : Stacks.AlgebraicGeometry.Space.CycleGroup D sZ m) :
    Stacks.AlgebraicGeometry.Space.cycleGroupDegreeCongr D sY hn (Stacks.AlgebraicGeometry.Space.flatPullbackMap D sY hY sZ hZ q hqB r hq hr m n hmn x) =
      Stacks.AlgebraicGeometry.Space.flatPullbackMap D sY hY sZ hZ q hqB r hq hr m' n' hmn' (Stacks.AlgebraicGeometry.Space.cycleGroupDegreeCongr D sZ hm x) := by
  subst hm hn
  rfl

/-- Flat pullback of cycles along the identity is the identity. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.flatPullbackMap_id {Y : D.Ambient} (sY : Y ⟶ D.space) (hY : D.IsGood sY)
    (hfl : Stacks.AlgebraicGeometry.Space.IsFlat D.site D.base D.base_mem (𝟙 Y))
    (hr : Stacks.AlgebraicGeometry.Space.HasRelativeDimension 0 D.site D.base D.base_mem (𝟙 Y)) (k : ℤ)
    (hkk : k + ((0 : ℕ) : ℤ) = k) (α : Stacks.AlgebraicGeometry.Space.CycleGroup D sY k) :
    Stacks.AlgebraicGeometry.Space.flatPullbackMap D sY hY sY hY (𝟙 Y) (Category.id_comp sY) 0 hfl hr k k hkk α = α := by
  have hmult : ∀ W T : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace D.site D.base D.base_mem Y,
      Stacks.AlgebraicGeometry.Space.flatPullbackMult D sY hY sY hY (𝟙 Y) (Category.id_comp sY) 0 hfl hr W T =
        Stacks.AlgebraicGeometry.Space.integralCycleCoeff D W T := fun W T => by
    change Stacks.AlgebraicGeometry.Space.cycleCoeffOfClosedSubspace D sY hY (W.subspace.preimage (𝟙 Y)) _ _
      (Stacks.AlgebraicGeometry.Space.canonicalGeometricPoint D.site D.base D.base_mem _) T = _
    rw [Stacks.AlgebraicGeometry.Space.cycleCoeffOfClosedSubspace_eq_of_subfunctor_eq D sY hY _ _ W.isClosedSubspace
        (Subfunctor.preimage_id _),
      Stacks.AlgebraicGeometry.Space.cycleCoeffOfClosedSubspace_integralClosedSubspace D sY hY W _ (by simp)]
  refine Subtype.ext (funext fun T => ?_)
  rw [Stacks.AlgebraicGeometry.Space.flatPullbackMap_apply, finsum_eq_single _ T fun W hW => by
      rw [hmult, Stacks.AlgebraicGeometry.Space.integralCycleCoeff, ite_eq_right (Ne.symm hW), mul_zero],
    hmult, Stacks.AlgebraicGeometry.Space.integralCycleCoeff, ite_eq_left rfl, mul_one]

/-- **Stacks 0EQR at a representative, into an arbitrary degree.**  The form of
`AlgebraicGeometry.Space.chowClassCanonical_flatPullbackMap_firstChernCapCycleMap` whose target
degree `n` is only propositionally `k + r`. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.chowClassCanonical_flatPullbackMap_firstChernCapCycleMap_of_eq {Y Z : D.Ambient}
    (sY : Y ⟶ D.space) (hY : D.IsGood sY) (sZ : Z ⟶ D.space) (hZ : D.IsGood sZ) (q : Y ⟶ Z)
    (hqB : q ≫ sZ = sY) (r : ℕ) (hq : Stacks.AlgebraicGeometry.Space.IsFlat D.site D.base D.base_mem q)
    (hr : Stacks.AlgebraicGeometry.Space.HasRelativeDimension r D.site D.base D.base_mem q)
    (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} D.site D.base D.base_mem Z hZ.1)
    (hM : Stacks.AlgebraicGeometry.Space.IsInvertibleModule (⟨Z, hZ.1⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces D.site D.base D.base_mem) M) (k n : ℤ)
    (hkn : k + (r : ℤ) = n) (hkn' : k + 1 + (r : ℤ) = n + 1) (x : Stacks.AlgebraicGeometry.Space.CycleGroup D sZ (k + 1)) :
    Stacks.AlgebraicGeometry.Space.chowClassCanonical.{u + 1} D sY hY n
        (Stacks.AlgebraicGeometry.Space.flatPullbackMap D sY hY sZ hZ q hqB r hq hr k n hkn
          (Stacks.AlgebraicGeometry.Space.firstChernCapCycleMap D sZ hZ k (Stacks.AlgebraicGeometry.Space.canonicalFirstChernRule D sZ hZ M hM k) x)) =
      Stacks.AlgebraicGeometry.Space.canonicalFirstChernCapCanonical.{u + 1} D sY hY
        ((Stacks.AlgebraicGeometry.Space.modulePullback D.site D.base D.base_mem
          (ObjectProperty.homMk q : (⟨Y, hY.1⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces D.site D.base D.base_mem) ⟶
            ⟨Z, hZ.1⟩)).obj M)
        (Stacks.AlgebraicGeometry.Space.modulePullbackInvertible
          (ObjectProperty.homMk q : (⟨Y, hY.1⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces D.site D.base D.base_mem) ⟶
            ⟨Z, hZ.1⟩) M hM) n
        (Stacks.AlgebraicGeometry.Space.flatPullbackMap D sY hY sZ hZ q hqB r hq hr (k + 1) (n + 1) hkn' x) := by
  subst hkn
  exact Stacks.AlgebraicGeometry.Space.chowClassCanonical_flatPullbackMap_firstChernCapCycleMap D sY hY sZ hZ q hqB r hq hr M hM
    k x

variable {X : D.Ambient} (sX : X ⟶ D.space) (hX : D.IsGood sX)

/-- The identification `Y' ≅ X' = X ×_X Y'` of a test space `g : Y' ⟶ X` with its base change
along `𝟙 X`, the inverse of the second projection. -/
def _root_.Stacks.AlgebraicGeometry.Space.firstChernBivariantTestIso {Y' : D.Ambient} (g : Y' ⟶ X) : Y' ≅ pullback (𝟙 X) g :=
  (asIso (pullback.snd (𝟙 X) g)).symm

/-- The identification `Y' ≅ X'` is one over the base. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.firstChernBivariantTestIso_hom_comp {Y' : D.Ambient} (g : Y' ⟶ X) :
    (Stacks.AlgebraicGeometry.Space.firstChernBivariantTestIso D g).hom ≫ (pullback.fst (𝟙 X) g ≫ sX) = g ≫ sX := by
  rw [← Category.assoc, ← Category.comp_id (pullback.fst (𝟙 X) g), pullback.condition]
  simp [Stacks.AlgebraicGeometry.Space.firstChernBivariantTestIso]

/-- The projection `X' = X ×_X Y' ⟶ X`, as a morphism of algebraic spaces. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.firstChernBivariantFst {Y' : D.Ambient} (g : Y' ⟶ X)
    (hX' : D.IsGood (pullback.fst (𝟙 X) g ≫ sX)) :
    (⟨pullback (𝟙 X) g, hX'.1⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces D.site D.base D.base_mem) ⟶ ⟨X, hX.1⟩ :=
  ObjectProperty.homMk (pullback.fst (𝟙 X) g)

variable (L : Stacks.AlgebraicGeometry.Space.Modules.{u, u} D.site D.base D.base_mem X hX.1)
    (hL : Stacks.AlgebraicGeometry.Space.IsInvertibleModule (⟨X, hX.1⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces D.site D.base D.base_mem) L)

/-- **The cap operation of Stacks 0ERM** on a good test space `g : Y' ⟶ X`:
`c₁(g^*ℒ) ∩ - : CH_k(Y') ⟶ CH_{k-1}(X')`, `X' = X ×_X Y'`.  It is the pushforward along the
isomorphism `Y' ≅ X'` (Stacks 0EQC), followed by the cap product with the first Chern class of
the inverse image of `ℒ` to `X'` (Stacks 0EQY), the Chow groups being those of Stacks 0EQ6 at the
canonical embeddings of Stacks 0ENK. -/
def _root_.Stacks.AlgebraicGeometry.Space.firstChernBivariantCap {Y' : D.Ambient} (g : Y' ⟶ X) (hY' : D.IsGood (g ≫ sX))
    (hX' : D.IsGood (pullback.fst (𝟙 X) g ≫ sX)) (k : ℤ) :
    Stacks.AlgebraicGeometry.Space.chowGroupCanonical.{u + 1} D (g ≫ sX) hY' k →+
      Stacks.AlgebraicGeometry.Space.chowGroupCanonical.{u + 1} D (pullback.fst (𝟙 X) g ≫ sX) hX' (k - 1) :=
  (Stacks.AlgebraicGeometry.Space.canonicalFirstChernCapCanonicalChowMap D (pullback.fst (𝟙 X) g ≫ sX) hX' (k - 1)
      ((Stacks.AlgebraicGeometry.Space.modulePullback D.site D.base D.base_mem (Stacks.AlgebraicGeometry.Space.firstChernBivariantFst D sX hX g hX')).obj L)
      (Stacks.AlgebraicGeometry.Space.modulePullbackInvertible (Stacks.AlgebraicGeometry.Space.firstChernBivariantFst D sX hX g hX') L hL)).comp
    ((Stacks.AlgebraicGeometry.Space.chowGroupCanonicalDegreeCongr D _ hX' (Int.sub_add_cancel k 1).symm).toAddMonoidHom.comp
      (Stacks.AlgebraicGeometry.Space.chowGroupCanonicalProperPushforward.{u + 1} D (g ≫ sX) hY' (pullback.fst (𝟙 X) g ≫ sX)
        hX' (Stacks.AlgebraicGeometry.Space.firstChernBivariantTestIso_hom_comp D sX g)
        (Stacks.AlgebraicGeometry.Space.isProper_of_isIso D.site D.base D.base_mem (Stacks.AlgebraicGeometry.Space.firstChernBivariantTestIso D g).hom) k))

/-- The cap operation of Stacks 0ERM on the class of a cycle. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.firstChernBivariantCap_chowClassCanonical {Y' : D.Ambient} (g : Y' ⟶ X)
    (hY' : D.IsGood (g ≫ sX)) (hX' : D.IsGood (pullback.fst (𝟙 X) g ≫ sX)) (k : ℤ)
    (α : Stacks.AlgebraicGeometry.Space.CycleGroup D (g ≫ sX) k) :
    Stacks.AlgebraicGeometry.Space.firstChernBivariantCap D sX hX L hL g hY' hX' k (Stacks.AlgebraicGeometry.Space.chowClassCanonical.{u + 1} D _ hY' k α) =
      Stacks.AlgebraicGeometry.Space.canonicalFirstChernCapCanonical.{u + 1} D (pullback.fst (𝟙 X) g ≫ sX) hX'
        ((Stacks.AlgebraicGeometry.Space.modulePullback D.site D.base D.base_mem (Stacks.AlgebraicGeometry.Space.firstChernBivariantFst D sX hX g hX')).obj L)
        (Stacks.AlgebraicGeometry.Space.modulePullbackInvertible (Stacks.AlgebraicGeometry.Space.firstChernBivariantFst D sX hX g hX') L hL) (k - 1)
        (Stacks.AlgebraicGeometry.Space.cycleGroupDegreeCongr D _ (Int.sub_add_cancel k 1).symm
          (Stacks.AlgebraicGeometry.Space.properCyclePushforward D (g ≫ sX) hY' (pullback.fst (𝟙 X) g ≫ sX) hX'
            (Stacks.AlgebraicGeometry.Space.firstChernBivariantTestIso_hom_comp D sX g)
            (Stacks.AlgebraicGeometry.Space.isProper_of_isIso D.site D.base D.base_mem
              (Stacks.AlgebraicGeometry.Space.firstChernBivariantTestIso D g).hom).2.1.2 k α)) := by
  rw [Stacks.AlgebraicGeometry.Space.firstChernBivariantCap, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    Stacks.AlgebraicGeometry.Space.chowGroupCanonicalProperPushforward_chowClassCanonical, AddEquiv.coe_toAddMonoidHom,
    Stacks.AlgebraicGeometry.Space.chowGroupCanonicalDegreeCongr_chowClassCanonical]
  rfl

/-- A base change square of test spaces gives a pullback square of the identifications
`Y' ≅ X'`. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.isPullback_firstChernBivariantTestIso {Y' Y'' : D.Ambient} (g : Y' ⟶ X)
    (h : Y'' ⟶ Y') (h' : pullback (𝟙 X) (h ≫ g) ⟶ pullback (𝟙 X) g)
    (sq : IsPullback (pullback.snd (𝟙 X) (h ≫ g)) h' h (pullback.snd (𝟙 X) g)) :
    IsPullback h (Stacks.AlgebraicGeometry.Space.firstChernBivariantTestIso D (h ≫ g)).hom
      (Stacks.AlgebraicGeometry.Space.firstChernBivariantTestIso D g).hom h' := by
  refine IsPullback.of_vert_isIso ⟨?_⟩
  have hw : (Stacks.AlgebraicGeometry.Space.firstChernBivariantTestIso D (h ≫ g)).inv ≫ h =
      h' ≫ (Stacks.AlgebraicGeometry.Space.firstChernBivariantTestIso D g).inv := sq.w
  rw [← Iso.inv_comp_eq, ← Category.assoc, hw, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The cap product with the first Chern class of the inverse image of `ℒ` to `X''` is the one
with the inverse image along `q : X'' ⟶ X'` of the inverse image of `ℒ` to `X'`. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.chowClassCanonical_firstChernCapCycleMap_modulePullback_firstChernBivariantFst
    {Y' Y'' : D.Ambient} (g : Y' ⟶ X) (g' : Y'' ⟶ X) (hX' : D.IsGood (pullback.fst (𝟙 X) g ≫ sX))
    (hX'' : D.IsGood (pullback.fst (𝟙 X) g' ≫ sX))
    (q : (⟨pullback (𝟙 X) g', hX''.1⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces D.site D.base D.base_mem) ⟶
      ⟨pullback (𝟙 X) g, hX'.1⟩)
    (hq : q ≫ Stacks.AlgebraicGeometry.Space.firstChernBivariantFst D sX hX g hX' = Stacks.AlgebraicGeometry.Space.firstChernBivariantFst D sX hX g' hX'')
    (k : ℤ) (z : Stacks.AlgebraicGeometry.Space.CycleGroup D (pullback.fst (𝟙 X) g' ≫ sX) (k + 1)) :
    Stacks.AlgebraicGeometry.Space.chowClassCanonical.{u + 1} D _ hX'' k
        (Stacks.AlgebraicGeometry.Space.firstChernCapCycleMap D _ hX'' k (Stacks.AlgebraicGeometry.Space.canonicalFirstChernRule D _ hX''
          ((Stacks.AlgebraicGeometry.Space.modulePullback D.site D.base D.base_mem q).obj
            ((Stacks.AlgebraicGeometry.Space.modulePullback D.site D.base D.base_mem
              (Stacks.AlgebraicGeometry.Space.firstChernBivariantFst D sX hX g hX')).obj L))
          (Stacks.AlgebraicGeometry.Space.modulePullbackInvertible q _
            (Stacks.AlgebraicGeometry.Space.modulePullbackInvertible (Stacks.AlgebraicGeometry.Space.firstChernBivariantFst D sX hX g hX') L hL)) k) z) =
      Stacks.AlgebraicGeometry.Space.chowClassCanonical.{u + 1} D _ hX'' k
        (Stacks.AlgebraicGeometry.Space.firstChernCapCycleMap D _ hX'' k (Stacks.AlgebraicGeometry.Space.canonicalFirstChernRule D _ hX''
          ((Stacks.AlgebraicGeometry.Space.modulePullback D.site D.base D.base_mem
            (Stacks.AlgebraicGeometry.Space.firstChernBivariantFst D sX hX g' hX'')).obj L)
          (Stacks.AlgebraicGeometry.Space.modulePullbackInvertible (Stacks.AlgebraicGeometry.Space.firstChernBivariantFst D sX hX g' hX'') L hL) k) z) :=
  Stacks.AlgebraicGeometry.Space.canonicalFirstChernCapCanonical_congr_iso hX'' _ _ _ _
    ((Stacks.AlgebraicGeometry.Space.modulePullbackCompIso D.site D.base D.base_mem q
      (Stacks.AlgebraicGeometry.Space.firstChernBivariantFst D sX hX g hX')).app L ≪≫ eqToIso (by rw [hq])) k z

/-- **Stacks 0ERJ (1) for the cap operation of Stacks 0ERM: compatibility with proper
pushforward.**  For good test spaces `Y'' --h--> Y' --g--> X` with `h` proper, and
`h' : X'' ⟶ X'` the induced proper morphism of base changes, there is a cycle `β` representing
`c₁ ∩ [α]` on `X''` such that `c₁ ∩ [h_*α] = [h'_*β]` on `X'`.  This is the shape of the field
`proper_naturality` of Stacks 0ERJ, at `f = 𝟙 X` and `p = 1`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.firstChernBivariantCap_proper_naturality {Y' Y'' : D.Ambient} (g : Y' ⟶ X)
    (hY' : D.IsGood (g ≫ sX)) (hX' : D.IsGood (pullback.fst (𝟙 X) g ≫ sX)) (h : Y'' ⟶ Y')
    (hY'' : D.IsGood ((h ≫ g) ≫ sX)) (hX'' : D.IsGood (pullback.fst (𝟙 X) (h ≫ g) ≫ sX))
    (hh : Stacks.AlgebraicGeometry.Space.IsProper D.site D.base D.base_mem h) (h' : pullback (𝟙 X) (h ≫ g) ⟶ pullback (𝟙 X) g)
    (sq : IsPullback (pullback.snd (𝟙 X) (h ≫ g)) h' h (pullback.snd (𝟙 X) g))
    (hfst : h' ≫ pullback.fst (𝟙 X) g = pullback.fst (𝟙 X) (h ≫ g))
    (hh' : Stacks.AlgebraicGeometry.Space.IsProper D.site D.base D.base_mem h') (k : ℤ) (α : Stacks.AlgebraicGeometry.Space.CycleGroup D ((h ≫ g) ≫ sX) k) :
    ∃ β : Stacks.AlgebraicGeometry.Space.CycleGroup D (pullback.fst (𝟙 X) (h ≫ g) ≫ sX) (k - 1),
      Stacks.AlgebraicGeometry.Space.firstChernBivariantCap D sX hX L hL (h ≫ g) hY'' hX'' k
          (Stacks.AlgebraicGeometry.Space.chowClassCanonical.{u + 1} D ((h ≫ g) ≫ sX) hY'' k α) =
        Stacks.AlgebraicGeometry.Space.chowClassCanonical.{u + 1} D (pullback.fst (𝟙 X) (h ≫ g) ≫ sX) hX'' (k - 1) β ∧
      Stacks.AlgebraicGeometry.Space.firstChernBivariantCap D sX hX L hL g hY' hX' k
          (Stacks.AlgebraicGeometry.Space.chowClassCanonical.{u + 1} D (g ≫ sX) hY' k
            (Stacks.AlgebraicGeometry.Space.properCyclePushforward D ((h ≫ g) ≫ sX) hY'' (g ≫ sX) hY'
              (Category.assoc h g sX).symm hh.2.1.2 k α)) =
        Stacks.AlgebraicGeometry.Space.chowClassCanonical.{u + 1} D (pullback.fst (𝟙 X) g ≫ sX) hX' (k - 1)
          (Stacks.AlgebraicGeometry.Space.properCyclePushforward D (pullback.fst (𝟙 X) (h ≫ g) ≫ sX) hX''
            (pullback.fst (𝟙 X) g ≫ sX) hX' (by rw [← Category.assoc, hfst]) hh'.2.1.2 (k - 1)
            β) := by
  have he' := Stacks.AlgebraicGeometry.Space.isProper_of_isIso D.site D.base D.base_mem (Stacks.AlgebraicGeometry.Space.firstChernBivariantTestIso D g).hom
  have he'' := Stacks.AlgebraicGeometry.Space.isProper_of_isIso D.site D.base D.base_mem
    (Stacks.AlgebraicGeometry.Space.firstChernBivariantTestIso D (h ≫ g)).hom
  have hhB : h' ≫ pullback.fst (𝟙 X) g ≫ sX = pullback.fst (𝟙 X) (h ≫ g) ≫ sX := by
    rw [← Category.assoc, hfst]
  set z := Stacks.AlgebraicGeometry.Space.cycleGroupDegreeCongr D _ (Int.sub_add_cancel k 1).symm
    (Stacks.AlgebraicGeometry.Space.properCyclePushforward D ((h ≫ g) ≫ sX) hY'' (pullback.fst (𝟙 X) (h ≫ g) ≫ sX) hX''
      (Stacks.AlgebraicGeometry.Space.firstChernBivariantTestIso_hom_comp D sX (h ≫ g)) he''.2.1.2 k α) with hz
  refine ⟨Stacks.AlgebraicGeometry.Space.firstChernCapCycleMap D _ hX'' (k - 1) (Stacks.AlgebraicGeometry.Space.canonicalFirstChernRule D _ hX''
      ((Stacks.AlgebraicGeometry.Space.modulePullback D.site D.base D.base_mem (Stacks.AlgebraicGeometry.Space.firstChernBivariantFst D sX hX (h ≫ g) hX'')).obj
        L) (Stacks.AlgebraicGeometry.Space.modulePullbackInvertible (Stacks.AlgebraicGeometry.Space.firstChernBivariantFst D sX hX (h ≫ g) hX'') L hL) (k - 1))
      z, ?_, ?_⟩
  · rw [Stacks.AlgebraicGeometry.Space.firstChernBivariantCap_chowClassCanonical, Stacks.AlgebraicGeometry.Space.canonicalFirstChernCapCanonical,
      AddMonoidHom.comp_apply]
  rw [Stacks.AlgebraicGeometry.Space.firstChernBivariantCap_chowClassCanonical]
  have hsq := (Stacks.AlgebraicGeometry.Space.isPullback_firstChernBivariantTestIso D g h h' sq).w
  have hcomm : Stacks.AlgebraicGeometry.Space.properCyclePushforward D (g ≫ sX) hY' (pullback.fst (𝟙 X) g ≫ sX) hX'
        (Stacks.AlgebraicGeometry.Space.firstChernBivariantTestIso_hom_comp D sX g) he'.2.1.2 k
        (Stacks.AlgebraicGeometry.Space.properCyclePushforward D ((h ≫ g) ≫ sX) hY'' (g ≫ sX) hY'
          (Category.assoc h g sX).symm hh.2.1.2 k α) =
      Stacks.AlgebraicGeometry.Space.properCyclePushforward D (pullback.fst (𝟙 X) (h ≫ g) ≫ sX) hX''
        (pullback.fst (𝟙 X) g ≫ sX) hX' hhB hh'.2.1.2 k
        (Stacks.AlgebraicGeometry.Space.properCyclePushforward D ((h ≫ g) ≫ sX) hY'' (pullback.fst (𝟙 X) (h ≫ g) ≫ sX) hX''
          (Stacks.AlgebraicGeometry.Space.firstChernBivariantTestIso_hom_comp D sX (h ≫ g)) he''.2.1.2 k α) := by
    rw [Stacks.AlgebraicGeometry.Space.properCyclePushforward_comp D _ _ _ hY'' hY' hX' (Category.assoc h g sX).symm
        (Stacks.AlgebraicGeometry.Space.firstChernBivariantTestIso_hom_comp D sX g) hh he',
      Stacks.AlgebraicGeometry.Space.properCyclePushforward_comp D _ _ _ hY'' hX'' hX'
        (Stacks.AlgebraicGeometry.Space.firstChernBivariantTestIso_hom_comp D sX (h ≫ g)) hhB he'' hh']
    exact Stacks.AlgebraicGeometry.Space.properCyclePushforward_congr D _ hY'' _ hX' hsq _ _ _ _ k α
  rw [hcomm, ← Stacks.AlgebraicGeometry.Space.properCyclePushforward_cycleGroupDegreeCongr, ← hz]
  let q : (⟨pullback (𝟙 X) (h ≫ g), hX''.1⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces D.site D.base D.base_mem) ⟶
      ⟨pullback (𝟙 X) g, hX'.1⟩ := ObjectProperty.homMk h'
  have hq : Stacks.AlgebraicGeometry.Space.IsProper D.site D.base D.base_mem q.hom := hh'
  rw [← Stacks.AlgebraicGeometry.Space.chowClassCanonical_properPushforward_canonicalFirstChernCap_of_component D hX'' hX'
    q hhB hq
    ((Stacks.AlgebraicGeometry.Space.modulePullback D.site D.base D.base_mem (Stacks.AlgebraicGeometry.Space.firstChernBivariantFst D sX hX g hX')).obj L)
    (Stacks.AlgebraicGeometry.Space.modulePullbackInvertible (Stacks.AlgebraicGeometry.Space.firstChernBivariantFst D sX hX g hX') L hL) (k - 1)
    (fun β hβ => Stacks.AlgebraicGeometry.Space.isRationallyEquivalentToZeroCanonical_properCyclePushforward D _ hX'' _ hX' hhB
      hq (k - 1) β hβ) z,
    ← Stacks.AlgebraicGeometry.Space.chowGroupCanonicalProperPushforward_chowClassCanonical D _ hX'' _ hX' hhB hq,
    ← Stacks.AlgebraicGeometry.Space.chowGroupCanonicalProperPushforward_chowClassCanonical D _ hX'' _ hX' hhB hq,
    Stacks.AlgebraicGeometry.Space.chowClassCanonical_firstChernCapCycleMap_modulePullback_firstChernBivariantFst D sX hX L hL g
      (h ≫ g) hX' hX'' q (ObjectProperty.hom_ext _ hfst)]

/-- **Stacks 0ERJ (2) for the cap operation of Stacks 0ERM: compatibility with flat pullback.**
For good test spaces `Y'' --h--> Y' --g--> X` with `h` flat of relative dimension `r`, and
`h' : X'' ⟶ X'` the induced flat morphism of base changes, there is a cycle `β` representing
`c₁ ∩ [α]` on `X'` such that `c₁ ∩ [h^*α] = [h'^*β]` on `X''`.  This is the shape of the field
`flat_naturality` of Stacks 0ERJ, at `f = 𝟙 X` and `p = 1`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.firstChernBivariantCap_flat_naturality {Y' Y'' : D.Ambient} (g : Y' ⟶ X)
    (hY' : D.IsGood (g ≫ sX)) (hX' : D.IsGood (pullback.fst (𝟙 X) g ≫ sX)) (h : Y'' ⟶ Y')
    (hY'' : D.IsGood ((h ≫ g) ≫ sX)) (hX'' : D.IsGood (pullback.fst (𝟙 X) (h ≫ g) ≫ sX))
    (hh : Stacks.AlgebraicGeometry.Space.IsFlat D.site D.base D.base_mem h) (r : ℕ)
    (hr : Stacks.AlgebraicGeometry.Space.HasRelativeDimension r D.site D.base D.base_mem h)
    (h' : pullback (𝟙 X) (h ≫ g) ⟶ pullback (𝟙 X) g)
    (sq : IsPullback (pullback.snd (𝟙 X) (h ≫ g)) h' h (pullback.snd (𝟙 X) g))
    (hfst : h' ≫ pullback.fst (𝟙 X) g = pullback.fst (𝟙 X) (h ≫ g))
    (hh' : Stacks.AlgebraicGeometry.Space.IsFlat D.site D.base D.base_mem h')
    (hr' : Stacks.AlgebraicGeometry.Space.HasRelativeDimension r D.site D.base D.base_mem h') (k : ℤ)
    (α : Stacks.AlgebraicGeometry.Space.CycleGroup D (g ≫ sX) k) :
    ∃ β : Stacks.AlgebraicGeometry.Space.CycleGroup D (pullback.fst (𝟙 X) g ≫ sX) (k - 1),
      Stacks.AlgebraicGeometry.Space.firstChernBivariantCap D sX hX L hL g hY' hX' k
          (Stacks.AlgebraicGeometry.Space.chowClassCanonical.{u + 1} D (g ≫ sX) hY' k α) =
        Stacks.AlgebraicGeometry.Space.chowClassCanonical.{u + 1} D (pullback.fst (𝟙 X) g ≫ sX) hX' (k - 1) β ∧
      Stacks.AlgebraicGeometry.Space.firstChernBivariantCap D sX hX L hL (h ≫ g) hY'' hX'' (k + (r : ℤ))
          (Stacks.AlgebraicGeometry.Space.chowClassCanonical.{u + 1} D ((h ≫ g) ≫ sX) hY'' (k + (r : ℤ))
            (Stacks.AlgebraicGeometry.Space.flatPullbackMap D ((h ≫ g) ≫ sX) hY'' (g ≫ sX) hY' h
              (Category.assoc h g sX).symm r hh hr k (k + (r : ℤ)) rfl α)) =
        Stacks.AlgebraicGeometry.Space.chowClassCanonical.{u + 1} D (pullback.fst (𝟙 X) (h ≫ g) ≫ sX) hX''
          (k + (r : ℤ) - 1)
          (Stacks.AlgebraicGeometry.Space.flatPullbackMap D (pullback.fst (𝟙 X) (h ≫ g) ≫ sX) hX''
            (pullback.fst (𝟙 X) g ≫ sX) hX' h' (by rw [← Category.assoc, hfst]) r hh' hr'
            (k - 1) (k + (r : ℤ) - 1) (by omega) β) := by
  have he' := Stacks.AlgebraicGeometry.Space.isProper_of_isIso D.site D.base D.base_mem (Stacks.AlgebraicGeometry.Space.firstChernBivariantTestIso D g).hom
  have hhB : h' ≫ pullback.fst (𝟙 X) g ≫ sX = pullback.fst (𝟙 X) (h ≫ g) ≫ sX := by
    rw [← Category.assoc, hfst]
  set x := Stacks.AlgebraicGeometry.Space.cycleGroupDegreeCongr D _ (Int.sub_add_cancel k 1).symm
    (Stacks.AlgebraicGeometry.Space.properCyclePushforward D (g ≫ sX) hY' (pullback.fst (𝟙 X) g ≫ sX) hX'
      (Stacks.AlgebraicGeometry.Space.firstChernBivariantTestIso_hom_comp D sX g) he'.2.1.2 k α) with hx
  refine ⟨Stacks.AlgebraicGeometry.Space.firstChernCapCycleMap D _ hX' (k - 1) (Stacks.AlgebraicGeometry.Space.canonicalFirstChernRule D _ hX'
      ((Stacks.AlgebraicGeometry.Space.modulePullback D.site D.base D.base_mem (Stacks.AlgebraicGeometry.Space.firstChernBivariantFst D sX hX g hX')).obj L)
      (Stacks.AlgebraicGeometry.Space.modulePullbackInvertible (Stacks.AlgebraicGeometry.Space.firstChernBivariantFst D sX hX g hX') L hL) (k - 1)) x, ?_, ?_⟩
  · rw [Stacks.AlgebraicGeometry.Space.firstChernBivariantCap_chowClassCanonical, Stacks.AlgebraicGeometry.Space.canonicalFirstChernCapCanonical,
      AddMonoidHom.comp_apply]
  rw [Stacks.AlgebraicGeometry.Space.firstChernBivariantCap_chowClassCanonical]
  have hpb := Stacks.AlgebraicGeometry.Space.isPullback_firstChernBivariantTestIso D g h h' sq
  have h0EPD := Stacks.AlgebraicGeometry.Space.flatPullback_properPushforward_unconditional D ((h ≫ g) ≫ sX) hY'' (g ≫ sX) hY'
    (pullback.fst (𝟙 X) (h ≫ g) ≫ sX) hX'' (pullback.fst (𝟙 X) g ≫ sX) hX'
    (Category.assoc h g sX).symm (Stacks.AlgebraicGeometry.Space.firstChernBivariantTestIso_hom_comp D sX (h ≫ g))
    (Stacks.AlgebraicGeometry.Space.firstChernBivariantTestIso_hom_comp D sX g) hhB r hh' hr' hpb he' k (k + (r : ℤ)) rfl α
  rw [← h0EPD, Stacks.AlgebraicGeometry.Space.flatPullbackMap_cycleGroupDegreeCongr D _ hX'' _ hX' h' hhB r hh' hr'
      (Int.sub_add_cancel k 1).symm (by omega : k + (r : ℤ) = k + (r : ℤ) - 1 + 1) rfl (by omega),
    ← hx, Stacks.AlgebraicGeometry.Space.chowClassCanonical_flatPullbackMap_firstChernCapCycleMap_of_eq D _ hX'' _ hX' h' hhB r
      hh' hr' _ _ (k - 1) (k + (r : ℤ) - 1) (by omega) (by omega) x]
  exact (Stacks.AlgebraicGeometry.Space.chowClassCanonical_firstChernCapCycleMap_modulePullback_firstChernBivariantFst D sX hX L
    hL g (h ≫ g) hX' hX'' (ObjectProperty.homMk h') (ObjectProperty.hom_ext _ hfst)
    (k + (r : ℤ) - 1) _).symm

end Cap

/-! ### The cap operation of Stacks 0ERM and the refined Gysin maps -/

section GysinNaturality

open CategoryTheory.Limits

variable (D : Stacks.AlgebraicGeometry.Space.BaseSpaceDimensionSituation.{u})

/-- Two transports along equalities of degrees compose to the transport along the composite. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.cycleGroupDegreeCongr_cycleGroupDegreeCongr {Y : D.Ambient} (sY : Y ⟶ D.space)
    {a b c : ℤ} (h₁ : a = b) (h₂ : b = c) (x : Stacks.AlgebraicGeometry.Space.CycleGroup D sY a) :
    Stacks.AlgebraicGeometry.Space.cycleGroupDegreeCongr D sY h₂ (Stacks.AlgebraicGeometry.Space.cycleGroupDegreeCongr D sY h₁ x) =
      Stacks.AlgebraicGeometry.Space.cycleGroupDegreeCongr D sY (h₁.trans h₂) x := by
  subst h₁ h₂
  rfl

/-- The cap product of Stacks 0EQJ at the canonical rule commutes with the transport along an
equality of degrees. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.cycleGroupDegreeCongr_firstChernCapCycleMap {Y : D.Ambient} (sY : Y ⟶ D.space)
    (hY : D.IsGood sY) (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} D.site D.base D.base_mem Y hY.1)
    (hM : Stacks.AlgebraicGeometry.Space.IsInvertibleModule (⟨Y, hY.1⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces D.site D.base D.base_mem) M)
    {m n : ℤ} (h : m = n) (h₁ : m + 1 = n + 1) (x : Stacks.AlgebraicGeometry.Space.CycleGroup D sY (m + 1)) :
    Stacks.AlgebraicGeometry.Space.cycleGroupDegreeCongr D sY h
        (Stacks.AlgebraicGeometry.Space.firstChernCapCycleMap D sY hY m (Stacks.AlgebraicGeometry.Space.canonicalFirstChernRule D sY hY M hM m) x) =
      Stacks.AlgebraicGeometry.Space.firstChernCapCycleMap D sY hY n (Stacks.AlgebraicGeometry.Space.canonicalFirstChernRule D sY hY M hM n)
        (Stacks.AlgebraicGeometry.Space.cycleGroupDegreeCongr D sY h₁ x) := by
  subst h
  rfl

/-- **Stacks 0EQT along a proper `q`, for an inverse image of `ℒ` through `q`.**  Let
`q : P ⟶ Q` be proper over the base, `i : Q ⟶ R` and `f : R ⟶ T` morphisms of algebraic spaces,
`f' : P ⟶ T` with `q ≫ i ≫ f = f'`, and `ℒ` invertible on `T`.  Then for `y ∈ Z_{k+1}(P)`

  `[q_*(c₁(f'^*ℒ) ∩ y)] = c₁(i^*f^*ℒ) ∩ [q_* y]`   in `CH_k(Q)`. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.chowClassCanonical_properCyclePushforward_firstChernCapCycleMap_modulePullback
    {P Q : D.Ambient} (sP : P ⟶ D.space) (hP : D.IsGood sP) (sQ : Q ⟶ D.space)
    (hQ : D.IsGood sQ) {R T : Stacks.AlgebraicGeometry.AlgebraicSpaces D.site D.base D.base_mem}
    (q : (⟨P, hP.1⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces D.site D.base D.base_mem) ⟶ ⟨Q, hQ.1⟩)
    (hqB : q.hom ≫ sQ = sP) (hq : Stacks.AlgebraicGeometry.Space.IsProper D.site D.base D.base_mem q.hom)
    (i : (⟨Q, hQ.1⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces D.site D.base D.base_mem) ⟶ R) (f : R ⟶ T)
    (f' : (⟨P, hP.1⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces D.site D.base D.base_mem) ⟶ T)
    (hcomp : (q ≫ i) ≫ f = f') (L : Stacks.AlgebraicGeometry.Space.Modules.{u, u} D.site D.base D.base_mem T.obj T.property)
    (hL : Stacks.AlgebraicGeometry.Space.IsInvertibleModule T L) (k : ℤ) (y : Stacks.AlgebraicGeometry.Space.CycleGroup D sP (k + 1)) :
    Stacks.AlgebraicGeometry.Space.chowClassCanonical.{u + 1} D sQ hQ k
        (Stacks.AlgebraicGeometry.Space.properCyclePushforward D sP hP sQ hQ hqB hq.2.1.2 k
          (Stacks.AlgebraicGeometry.Space.firstChernCapCycleMap D sP hP k (Stacks.AlgebraicGeometry.Space.canonicalFirstChernRule D sP hP
            ((Stacks.AlgebraicGeometry.Space.modulePullback D.site D.base D.base_mem f').obj L)
            (Stacks.AlgebraicGeometry.Space.modulePullbackInvertible f' L hL) k) y)) =
      Stacks.AlgebraicGeometry.Space.canonicalFirstChernCapCanonical.{u + 1} D sQ hQ
        ((Stacks.AlgebraicGeometry.Space.modulePullback D.site D.base D.base_mem i).obj
          ((Stacks.AlgebraicGeometry.Space.modulePullback D.site D.base D.base_mem f).obj L))
        (Stacks.AlgebraicGeometry.Space.modulePullbackInvertible i _ (Stacks.AlgebraicGeometry.Space.modulePullbackInvertible f L hL)) k
        (Stacks.AlgebraicGeometry.Space.properCyclePushforward D sP hP sQ hQ hqB hq.2.1.2 (k + 1) y) := by
  have e : (Stacks.AlgebraicGeometry.Space.modulePullback D.site D.base D.base_mem q).obj
        ((Stacks.AlgebraicGeometry.Space.modulePullback D.site D.base D.base_mem i).obj
          ((Stacks.AlgebraicGeometry.Space.modulePullback D.site D.base D.base_mem f).obj L)) ≅
      (Stacks.AlgebraicGeometry.Space.modulePullback D.site D.base D.base_mem f').obj L :=
    (Stacks.AlgebraicGeometry.Space.modulePullbackCompIso D.site D.base D.base_mem q i).app _ ≪≫
      (Stacks.AlgebraicGeometry.Space.modulePullbackCompIso D.site D.base D.base_mem (q ≫ i) f).app L ≪≫
      eqToIso (by rw [hcomp])
  have hc := Stacks.AlgebraicGeometry.Space.canonicalFirstChernCapCanonical_congr_iso hP _ _
    (Stacks.AlgebraicGeometry.Space.modulePullbackInvertible q _ (Stacks.AlgebraicGeometry.Space.modulePullbackInvertible i _ (Stacks.AlgebraicGeometry.Space.modulePullbackInvertible f L hL)))
    (Stacks.AlgebraicGeometry.Space.modulePullbackInvertible f' L hL) e k y
  rw [Stacks.AlgebraicGeometry.Space.canonicalFirstChernCapCanonical, Stacks.AlgebraicGeometry.Space.canonicalFirstChernCapCanonical, AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply] at hc
  rw [← Stacks.AlgebraicGeometry.Space.chowClassCanonical_properPushforward_canonicalFirstChernCap_of_component D hP hQ q hqB hq
    _ _ k (fun β hβ => Stacks.AlgebraicGeometry.Space.isRationallyEquivalentToZeroCanonical_properCyclePushforward D _ hP _ hQ
      hqB hq k β hβ) y]
  exact congrArg (Stacks.AlgebraicGeometry.Space.chowGroupCanonicalProperPushforward.{u + 1} D _ hP _ hQ hqB hq k) hc.symm

variable {X : D.Ambient} (sX : X ⟶ D.space) (hX : D.IsGood sX)

/-- The projection `X' = X ×_X Y' ⟶ Y'` is a morphism over the base. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.pullbackSnd_id_comp {Y' : D.Ambient} (g : Y' ⟶ X) :
    pullback.snd (𝟙 X) g ≫ g ≫ sX = pullback.fst (𝟙 X) g ≫ sX := by
  rw [← Category.assoc, ← pullback.condition, Category.comp_id]

/-- **Pushing forward along `Y' ≅ X'` is the flat pullback along `X' ⟶ Y'`**, the projection
`X' = X ×_X Y' ⟶ Y'` being an isomorphism, flat of relative dimension `0`. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.properCyclePushforward_firstChernBivariantTestIso {Y' : D.Ambient}
    (g : Y' ⟶ X) (hY' : D.IsGood (g ≫ sX)) (hX' : D.IsGood (pullback.fst (𝟙 X) g ≫ sX))
    (n : ℤ) (x : Stacks.AlgebraicGeometry.Space.CycleGroup D (g ≫ sX) n) :
    Stacks.AlgebraicGeometry.Space.properCyclePushforward D (g ≫ sX) hY' (pullback.fst (𝟙 X) g ≫ sX) hX'
        (Stacks.AlgebraicGeometry.Space.firstChernBivariantTestIso_hom_comp D sX g)
        (Stacks.AlgebraicGeometry.Space.isProper_of_isIso D.site D.base D.base_mem
          (Stacks.AlgebraicGeometry.Space.firstChernBivariantTestIso D g).hom).2.1.2 n x =
      Stacks.AlgebraicGeometry.Space.flatPullbackMap D (pullback.fst (𝟙 X) g ≫ sX) hX' (g ≫ sX) hY' (pullback.snd (𝟙 X) g)
        (Stacks.AlgebraicGeometry.Space.pullbackSnd_id_comp D sX g) 0
        (Stacks.AlgebraicGeometry.Space.isFlat_of_isEtale D.site D.base D.base_mem
          (Stacks.AlgebraicGeometry.Space.isEtale_of_isIso D.site D.base D.base_mem (pullback.snd (𝟙 X) g)))
        (Stacks.AlgebraicGeometry.Space.hasRelativeDimension_zero_of_isIso D.site D.base D.base_mem (pullback.snd (𝟙 X) g)
          hY'.1) n n (Int.add_zero n) x := by
  have hid := Stacks.AlgebraicGeometry.Space.flatPullbackMap_id D (g ≫ sX) hY'
    (Stacks.AlgebraicGeometry.Space.isFlat_of_isEtale D.site D.base D.base_mem (Stacks.AlgebraicGeometry.Space.isEtale_of_isIso D.site D.base D.base_mem (𝟙 Y')))
    (Stacks.AlgebraicGeometry.Space.hasRelativeDimension_zero_of_isIso D.site D.base D.base_mem (𝟙 Y') hY'.1) n (Int.add_zero n) x
  have hab : (Stacks.AlgebraicGeometry.Space.firstChernBivariantTestIso D g).hom ≫ pullback.snd (𝟙 X) g = 𝟙 Y' := by
    simp [Stacks.AlgebraicGeometry.Space.firstChernBivariantTestIso]
  exact (congrArg _ hid.symm).trans <| Stacks.AlgebraicGeometry.Space.properCyclePushforward_flatPullbackMap_of_isIso D (g ≫ sX)
    hY' (pullback.fst (𝟙 X) g ≫ sX) hX' (g ≫ sX) hY' hab (Category.id_comp _)
    (Stacks.AlgebraicGeometry.Space.pullbackSnd_id_comp D sX g) (Stacks.AlgebraicGeometry.Space.firstChernBivariantTestIso_hom_comp D sX g)
    (Stacks.AlgebraicGeometry.Space.isProper_of_isIso D.site D.base D.base_mem (Stacks.AlgebraicGeometry.Space.firstChernBivariantTestIso D g).hom).2.1.2 0
    _ _ _ _ n n (Int.add_zero n) x

variable (L : Stacks.AlgebraicGeometry.Space.Modules.{u, u} D.site D.base D.base_mem X hX.1)
    (hL : Stacks.AlgebraicGeometry.Space.IsInvertibleModule (⟨X, hX.1⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces D.site D.base D.base_mem) L)
    {Y' : D.Ambient} (g : Y' ⟶ X) (hY' : D.IsGood (g ≫ sX))
    (hX' : D.IsGood (pullback.fst (𝟙 X) g ≫ sX))
    (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} D.site D.base D.base_mem Y' hY'.1) (t : M.sections)
    (hM : Stacks.AlgebraicGeometry.Space.IsInvertibleSheaf D (g ≫ sX) hY' M)

local notation "𝔻" => Stacks.AlgebraicGeometry.Space.vanishingLocus D (g ≫ sX) hY' M t
local notation "h𝔻" => Stacks.AlgebraicGeometry.Space.isGood_vanishingLocus D (g ≫ sX) hY' M t
local notation "𝕃'" => Stacks.AlgebraicGeometry.Space.pullbackSheaf D (g ≫ sX) hY' (pullback.fst (𝟙 X) g ≫ sX) hX'
  (ObjectProperty.homMk (pullback.snd (𝟙 X) g)) M
local notation "𝕤'" => Stacks.AlgebraicGeometry.Space.pullbackGlobalSection D (g ≫ sX) hY' (pullback.fst (𝟙 X) g ≫ sX) hX'
  (ObjectProperty.homMk (pullback.snd (𝟙 X) g)) M t
local notation "h𝕃'" => Stacks.AlgebraicGeometry.Space.isInvertibleSheaf_pullbackSheaf D (g ≫ sX) hY'
  (pullback.fst (𝟙 X) g ≫ sX) hX' (ObjectProperty.homMk (pullback.snd (𝟙 X) g)) M hM
local notation "𝔼'" => Stacks.AlgebraicGeometry.Space.vanishingLocus D (pullback.fst (𝟙 X) g ≫ sX) hX'
  (Stacks.AlgebraicGeometry.Space.pullbackSheaf D (g ≫ sX) hY' (pullback.fst (𝟙 X) g ≫ sX) hX'
    (ObjectProperty.homMk (pullback.snd (𝟙 X) g)) M)
  (Stacks.AlgebraicGeometry.Space.pullbackGlobalSection D (g ≫ sX) hY' (pullback.fst (𝟙 X) g ≫ sX) hX'
    (ObjectProperty.homMk (pullback.snd (𝟙 X) g)) M t)
local notation "h𝔼'" => Stacks.AlgebraicGeometry.Space.isGood_vanishingLocus D (pullback.fst (𝟙 X) g ≫ sX) hX'
  (Stacks.AlgebraicGeometry.Space.pullbackSheaf D (g ≫ sX) hY' (pullback.fst (𝟙 X) g ≫ sX) hX'
    (ObjectProperty.homMk (pullback.snd (𝟙 X) g)) M)
  (Stacks.AlgebraicGeometry.Space.pullbackGlobalSection D (g ≫ sX) hY' (pullback.fst (𝟙 X) g ≫ sX) hX'
    (ObjectProperty.homMk (pullback.snd (𝟙 X) g)) M t)

/-- **The pushforward along `X'' ≅ E'` of the pushed-forward Gysin pullback is a flat pullback.**
With `g₀ : E' ⟶ D'` the projection of Stacks 0ER3, `iso_*(e''_* w) = g₀^* w` for every cycle `w`
on `D'`, where `e'' : D' ≅ X''`. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.properCyclePushforward_iso_firstChernBivariantTestIso
    (hXd : D.IsGood (pullback.fst (𝟙 X) ((𝔻).val.ι ≫ g) ≫ sX))
    (iso : pullback (𝟙 X) ((𝔻).val.ι ≫ g) ≅ (𝔼').val.toFunctor)
    (hbase : iso.hom ≫ ((𝔼').val.ι ≫ pullback.fst (𝟙 X) g ≫ sX) =
      pullback.fst (𝟙 X) ((𝔻).val.ι ≫ g) ≫ sX)
    (hisoProper : Stacks.AlgebraicGeometry.Space.IsProper D.site D.base D.base_mem iso.hom)
    (g₀ : (𝔼').val.toFunctor ⟶ (𝔻).val.toFunctor)
    (hab : iso.hom ≫ g₀ = pullback.snd (𝟙 X) ((𝔻).val.ι ≫ g))
    (hg₀B : g₀ ≫ (𝔻).val.ι ≫ g ≫ sX = (𝔼').val.ι ≫ pullback.fst (𝟙 X) g ≫ sX)
    (hg₀f : Stacks.AlgebraicGeometry.Space.IsFlat D.site D.base D.base_mem g₀)
    (hg₀r : Stacks.AlgebraicGeometry.Space.HasRelativeDimension 0 D.site D.base D.base_mem g₀) (k : ℤ)
    (w : Stacks.AlgebraicGeometry.Space.CycleGroup D ((𝔻).val.ι ≫ g ≫ sX) k) :
    Stacks.AlgebraicGeometry.Space.properCyclePushforward D (pullback.fst (𝟙 X) ((𝔻).val.ι ≫ g) ≫ sX) hXd
        ((𝔼').val.ι ≫ pullback.fst (𝟙 X) g ≫ sX) h𝔼' hbase hisoProper.2.1.2 (k - 1 + 1)
        (Stacks.AlgebraicGeometry.Space.cycleGroupDegreeCongr D _ (Int.sub_add_cancel k 1).symm
          (Stacks.AlgebraicGeometry.Space.properCyclePushforward D (((𝔻).val.ι ≫ g) ≫ sX) h𝔻
            (pullback.fst (𝟙 X) ((𝔻).val.ι ≫ g) ≫ sX) hXd
            (Stacks.AlgebraicGeometry.Space.firstChernBivariantTestIso_hom_comp D sX ((𝔻).val.ι ≫ g))
            (Stacks.AlgebraicGeometry.Space.isProper_of_isIso D.site D.base D.base_mem
              (Stacks.AlgebraicGeometry.Space.firstChernBivariantTestIso D ((𝔻).val.ι ≫ g)).hom).2.1.2 k w)) =
      Stacks.AlgebraicGeometry.Space.flatPullbackMap D ((𝔼').val.ι ≫ pullback.fst (𝟙 X) g ≫ sX) h𝔼' ((𝔻).val.ι ≫ g ≫ sX) h𝔻 g₀
        hg₀B 0 hg₀f hg₀r k (k - 1 + 1) (Int.add_zero k |>.trans (Int.sub_add_cancel k 1).symm)
        w :=
  (Stacks.AlgebraicGeometry.Space.properCyclePushforward_cycleGroupDegreeCongr D _ hXd _ h𝔼' hbase hisoProper.2.1.2
    (Int.sub_add_cancel k 1).symm _).trans <|
  (congrArg (fun x => Stacks.AlgebraicGeometry.Space.cycleGroupDegreeCongr D _ (Int.sub_add_cancel k 1).symm
    (Stacks.AlgebraicGeometry.Space.properCyclePushforward D _ hXd _ h𝔼' hbase hisoProper.2.1.2 k x))
    (Stacks.AlgebraicGeometry.Space.properCyclePushforward_firstChernBivariantTestIso D sX ((𝔻).val.ι ≫ g) h𝔻 hXd k w)).trans <|
  (congrArg (Stacks.AlgebraicGeometry.Space.cycleGroupDegreeCongr D _ (Int.sub_add_cancel k 1).symm)
    (Stacks.AlgebraicGeometry.Space.properCyclePushforward_flatPullbackMap_of_isIso D _ hXd _ h𝔼' _ h𝔻 hab
      (Stacks.AlgebraicGeometry.Space.pullbackSnd_id_comp D sX _) hg₀B hbase hisoProper.2.1.2 0 _ _ hg₀f hg₀r k k
      (Int.add_zero k) w)).trans <|
  Stacks.AlgebraicGeometry.Space.flatPullbackMap_cycleGroupDegreeCongr D _ h𝔼' _ h𝔻 _ _ 0 hg₀f hg₀r (rfl : k = k)
    (Int.sub_add_cancel k 1).symm (Int.add_zero k) _ w

include hL in
/-- **The Gysin square of Stacks 0ERJ (3) for the cap operation of Stacks 0ERM, in
`CH_{k-1}(E')`.**  For `a = e'_* α = (X' ⟶ Y')^* α` on `X'` and `y = e''_*(i^* α)` on `X''` (with
`iso_* y = g₀^*(i^*α)`),

  `[iso_*(c₁(fst''^*ℒ) ∩ y)] = [(i')^*(c₁(fst'^*ℒ) ∩ a)]`. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.chowClassCanonical_properCyclePushforward_firstChernCap_eq_gysin
    (hXd : D.IsGood (pullback.fst (𝟙 X) ((𝔻).val.ι ≫ g) ≫ sX))
    (iso : pullback (𝟙 X) ((𝔻).val.ι ≫ g) ≅ (𝔼').val.toFunctor)
    (hbase : iso.hom ≫ ((𝔼').val.ι ≫ pullback.fst (𝟙 X) g ≫ sX) =
      pullback.fst (𝟙 X) ((𝔻).val.ι ≫ g) ≫ sX)
    (hisoProper : Stacks.AlgebraicGeometry.Space.IsProper D.site D.base D.base_mem iso.hom)
    (hfst : iso.hom ≫ (𝔼').val.ι ≫ pullback.fst (𝟙 X) g = pullback.fst (𝟙 X) ((𝔻).val.ι ≫ g))
    (g₀ : (𝔼').val.toFunctor ⟶ (𝔻).val.toFunctor)
    (hsq : IsPullback g₀ (𝔼').val.ι (𝔻).val.ι (pullback.snd (𝟙 X) g))
    (hsndf : Stacks.AlgebraicGeometry.Space.IsFlat D.site D.base D.base_mem (pullback.snd (𝟙 X) g))
    (hsndr : Stacks.AlgebraicGeometry.Space.HasRelativeDimension 0 D.site D.base D.base_mem (pullback.snd (𝟙 X) g))
    (hg₀f : Stacks.AlgebraicGeometry.Space.IsFlat D.site D.base D.base_mem g₀)
    (hg₀r : Stacks.AlgebraicGeometry.Space.HasRelativeDimension 0 D.site D.base D.base_mem g₀) (k : ℤ)
    (α : Stacks.AlgebraicGeometry.Space.CycleGroup D (g ≫ sX) (k + 1))
    (a : Stacks.AlgebraicGeometry.Space.CycleGroup D (pullback.fst (𝟙 X) g ≫ sX) (k - 1 + 1 + 1))
    (ha : a = Stacks.AlgebraicGeometry.Space.flatPullbackMap D (pullback.fst (𝟙 X) g ≫ sX) hX' (g ≫ sX) hY'
      (pullback.snd (𝟙 X) g) (Stacks.AlgebraicGeometry.Space.pullbackSnd_id_comp D sX g) 0 hsndf hsndr (k + 1) (k - 1 + 1 + 1)
      ((Int.add_zero (k + 1)).trans (congrArg (· + 1) (Int.sub_add_cancel k 1).symm)) α)
    (y : Stacks.AlgebraicGeometry.Space.CycleGroup D (pullback.fst (𝟙 X) ((𝔻).val.ι ≫ g) ≫ sX) (k - 1 + 1))
    (hy : Stacks.AlgebraicGeometry.Space.properCyclePushforward D (pullback.fst (𝟙 X) ((𝔻).val.ι ≫ g) ≫ sX) hXd
        ((𝔼').val.ι ≫ pullback.fst (𝟙 X) g ≫ sX) h𝔼' hbase hisoProper.2.1.2 (k - 1 + 1) y =
      Stacks.AlgebraicGeometry.Space.flatPullbackMap D ((𝔼').val.ι ≫ pullback.fst (𝟙 X) g ≫ sX) h𝔼' ((𝔻).val.ι ≫ g ≫ sX) h𝔻 g₀
        (Stacks.AlgebraicGeometry.Space.comp_structure_of_isPullback D (g ≫ sX) (pullback.fst (𝟙 X) g ≫ sX)
          (Stacks.AlgebraicGeometry.Space.pullbackSnd_id_comp D sX g) hsq) 0 hg₀f hg₀r k (k - 1 + 1)
        (Int.add_zero k |>.trans (Int.sub_add_cancel k 1).symm)
        (Stacks.AlgebraicGeometry.Space.gysinCycleMap D (g ≫ sX) 𝔻 h𝔻 k (Stacks.AlgebraicGeometry.Space.sectionGysinRule D (g ≫ sX) hY' M t k hM) α)) :
    Stacks.AlgebraicGeometry.Space.chowClassCanonical.{u + 1} D ((𝔼').val.ι ≫ pullback.fst (𝟙 X) g ≫ sX) h𝔼' (k - 1)
        (Stacks.AlgebraicGeometry.Space.properCyclePushforward D (pullback.fst (𝟙 X) ((𝔻).val.ι ≫ g) ≫ sX) hXd
          ((𝔼').val.ι ≫ pullback.fst (𝟙 X) g ≫ sX) h𝔼' hbase hisoProper.2.1.2 (k - 1)
          (Stacks.AlgebraicGeometry.Space.firstChernCapCycleMap D _ hXd (k - 1) (Stacks.AlgebraicGeometry.Space.canonicalFirstChernRule D _ hXd
            ((Stacks.AlgebraicGeometry.Space.modulePullback D.site D.base D.base_mem
              (Stacks.AlgebraicGeometry.Space.firstChernBivariantFst D sX hX ((𝔻).val.ι ≫ g) hXd)).obj L)
            (Stacks.AlgebraicGeometry.Space.modulePullbackInvertible (Stacks.AlgebraicGeometry.Space.firstChernBivariantFst D sX hX ((𝔻).val.ι ≫ g) hXd) L hL)
            (k - 1)) y)) =
      Stacks.AlgebraicGeometry.Space.chowClassCanonical.{u + 1} D ((𝔼').val.ι ≫ pullback.fst (𝟙 X) g ≫ sX) h𝔼' (k - 1)
        (Stacks.AlgebraicGeometry.Space.gysinCycleMap D (pullback.fst (𝟙 X) g ≫ sX) 𝔼' h𝔼' (k - 1)
          (Stacks.AlgebraicGeometry.Space.sectionGysinRule D (pullback.fst (𝟙 X) g ≫ sX) hX' 𝕃' 𝕤' (k - 1) h𝕃')
          (Stacks.AlgebraicGeometry.Space.firstChernCapCycleMap D _ hX' (k - 1 + 1) (Stacks.AlgebraicGeometry.Space.canonicalFirstChernRule D _ hX'
            ((Stacks.AlgebraicGeometry.Space.modulePullback D.site D.base D.base_mem (Stacks.AlgebraicGeometry.Space.firstChernBivariantFst D sX hX g hX')).obj L)
            (Stacks.AlgebraicGeometry.Space.modulePullbackInvertible (Stacks.AlgebraicGeometry.Space.firstChernBivariantFst D sX hX g hX') L hL) (k - 1 + 1))
            a)) := by
  have hN := Stacks.AlgebraicGeometry.Space.modulePullbackInvertible (Stacks.AlgebraicGeometry.Space.firstChernBivariantFst D sX hX g hX') L hL
  have hNE := Stacks.AlgebraicGeometry.Space.isInvertibleModule_closedSubspaceRestrictSheaf D (pullback.fst (𝟙 X) g ≫ sX) hX'
    𝔼' _ hN
  have h0ERB := Stacks.AlgebraicGeometry.Space.chowClassCanonical_gysinCycleMap_firstChernCapCycleMap.{u, u + 1} D
    (pullback.fst (𝟙 X) g ≫ sX) hX' 𝕃' h𝕃' 𝕤' _ hN (k - 1) a
  refine Eq.trans ?_ h0ERB.symm
  have h6₀ := Stacks.AlgebraicGeometry.Space.chowClassCanonical_gysinCycleMap_flatPullbackMap_of_isPullback D (g ≫ sX) hY'
    (pullback.fst (𝟙 X) g ≫ sX) hX' (Stacks.AlgebraicGeometry.Space.pullbackSnd_id_comp D sX g) 0 hsndf hsndr M t hM hsq k
    (k - 1 + 1) (Int.add_zero k |>.trans (Int.sub_add_cancel k 1).symm)
    ((Int.add_zero (k + 1)).trans (congrArg (· + 1) (Int.sub_add_cancel k 1).symm)) α
  rw [← ha, ← hy] at h6₀
  have h6 := congrArg (Stacks.AlgebraicGeometry.Space.canonicalFirstChernCapCanonicalChowMap D
    ((𝔼').val.ι ≫ pullback.fst (𝟙 X) g ≫ sX) h𝔼' (k - 1)
      (Stacks.AlgebraicGeometry.Space.closedSubspaceRestrictSheaf D (pullback.fst (𝟙 X) g ≫ sX) hX'
        ((Stacks.AlgebraicGeometry.Space.modulePullback D.site D.base D.base_mem (Stacks.AlgebraicGeometry.Space.firstChernBivariantFst D sX hX g hX')).obj L)
        𝔼') hNE) h6₀
  rw [Stacks.AlgebraicGeometry.Space.canonicalFirstChernCapCanonicalChowMap_chowClassCanonical,
    Stacks.AlgebraicGeometry.Space.canonicalFirstChernCapCanonicalChowMap_chowClassCanonical] at h6
  refine Eq.trans ?_ h6.symm
  exact Stacks.AlgebraicGeometry.Space.chowClassCanonical_properCyclePushforward_firstChernCapCycleMap_modulePullback D
    _ hXd _ h𝔼' (ObjectProperty.homMk iso.hom) hbase hisoProper
    (Stacks.AlgebraicGeometry.Space.closedSubspaceInclusion D.site D.base D.base_mem ⟨pullback (𝟙 X) g, hX'.1⟩ 𝔼')
    (Stacks.AlgebraicGeometry.Space.firstChernBivariantFst D sX hX g hX') (Stacks.AlgebraicGeometry.Space.firstChernBivariantFst D sX hX ((𝔻).val.ι ≫ g) hXd)
    (ObjectProperty.hom_ext _ hfst) L hL (k - 1) y

/-- **Stacks 0ERJ (3) for the cap operation of Stacks 0ERM: compatibility with the refined Gysin
maps.**  Let `g : Y' ⟶ X` be a good test space, `(ℳ, t, i : D' → Y')` a triple as in Stacks 0ER1
on it, `E' ⊆ X' = X ×_X Y'` the vanishing locus of the pulled-back section, identified with
`X'' = X ×_X D'` by `iso` over `X'`.  For every `α ∈ Z_{k+1}(Y')` there are cycles `β` on `X'`
and `γ` on `X''` with

  `c₁ ∩ [α] = [β]`,   `c₁ ∩ [i^*α] = [γ]`   and   `[iso_* γ] = [(i')^* β]`  in `CH_{k-1}(E')`,

where `c₁ ∩ -` is `AlgebraicGeometry.Space.firstChernBivariantCap` and `i^*`, `(i')^*` are the
refined Gysin maps of Stacks 0ER1.  This is the shape of the field `gysin_naturality` of Stacks
0ERJ at `f = 𝟙 X` and `p = 1`, with the transport of `CH_{k-1+1}` to `CH_{k+1-1}` written on Chow
groups (`AlgebraicGeometry.Space.chowGroupCanonicalDegreeCongr`). -/
theorem _root_.Stacks.AlgebraicGeometry.Space.firstChernBivariantCap_gysin_naturality
    (hXd : D.IsGood (pullback.fst (𝟙 X) ((𝔻).val.ι ≫ g) ≫ sX))
    (iso : pullback (𝟙 X) ((𝔻).val.ι ≫ g) ≅ (𝔼').val.toFunctor)
    (hiso : iso.hom ≫ (𝔼').val.ι = Stacks.AlgebraicGeometry.Space.bivariantBaseChangeMap D (𝟙 X) g (𝔻).val.ι)
    (hbase : iso.hom ≫ ((𝔼').val.ι ≫ pullback.fst (𝟙 X) g ≫ sX) =
      pullback.fst (𝟙 X) ((𝔻).val.ι ≫ g) ≫ sX)
    (hisoProper : Stacks.AlgebraicGeometry.Space.IsProper D.site D.base D.base_mem iso.hom) (k : ℤ)
    (α : Stacks.AlgebraicGeometry.Space.CycleGroup D (g ≫ sX) (k + 1)) :
    ∃ (β : Stacks.AlgebraicGeometry.Space.CycleGroup D (pullback.fst (𝟙 X) g ≫ sX) (k - 1 + 1))
      (γ : Stacks.AlgebraicGeometry.Space.CycleGroup D (pullback.fst (𝟙 X) ((𝔻).val.ι ≫ g) ≫ sX) (k - 1)),
      Stacks.AlgebraicGeometry.Space.firstChernBivariantCap D sX hX L hL g hY' hX' (k + 1)
          (Stacks.AlgebraicGeometry.Space.chowClassCanonical.{u + 1} D (g ≫ sX) hY' (k + 1) α) =
        Stacks.AlgebraicGeometry.Space.chowGroupCanonicalDegreeCongr D (pullback.fst (𝟙 X) g ≫ sX) hX'
          ((Int.sub_add_cancel k 1).trans (Int.add_sub_cancel k 1).symm)
          (Stacks.AlgebraicGeometry.Space.chowClassCanonical.{u + 1} D (pullback.fst (𝟙 X) g ≫ sX) hX' (k - 1 + 1) β) ∧
      Stacks.AlgebraicGeometry.Space.firstChernBivariantCap D sX hX L hL ((𝔻).val.ι ≫ g) h𝔻 hXd k
          (Stacks.AlgebraicGeometry.Space.chowClassCanonical.{u + 1} D ((𝔻).val.ι ≫ g ≫ sX) h𝔻 k
            (Stacks.AlgebraicGeometry.Space.gysinCycleMap D (g ≫ sX) 𝔻 h𝔻 k (Stacks.AlgebraicGeometry.Space.sectionGysinRule D (g ≫ sX) hY' M t k hM) α)) =
        Stacks.AlgebraicGeometry.Space.chowClassCanonical.{u + 1} D (pullback.fst (𝟙 X) ((𝔻).val.ι ≫ g) ≫ sX) hXd (k - 1) γ ∧
      Stacks.AlgebraicGeometry.Space.chowClassCanonical.{u + 1} D ((𝔼').val.ι ≫ pullback.fst (𝟙 X) g ≫ sX) h𝔼' (k - 1)
          (Stacks.AlgebraicGeometry.Space.properCyclePushforward D (pullback.fst (𝟙 X) ((𝔻).val.ι ≫ g) ≫ sX) hXd
            ((𝔼').val.ι ≫ pullback.fst (𝟙 X) g ≫ sX) h𝔼' hbase hisoProper.2.1.2 (k - 1) γ) =
        Stacks.AlgebraicGeometry.Space.chowClassCanonical.{u + 1} D ((𝔼').val.ι ≫ pullback.fst (𝟙 X) g ≫ sX) h𝔼' (k - 1)
          (Stacks.AlgebraicGeometry.Space.gysinCycleMap D (pullback.fst (𝟙 X) g ≫ sX) 𝔼' h𝔼' (k - 1)
            (Stacks.AlgebraicGeometry.Space.sectionGysinRule D (pullback.fst (𝟙 X) g ≫ sX) hX' 𝕃' 𝕤' (k - 1) h𝕃') β) := by
  have he' := Stacks.AlgebraicGeometry.Space.isProper_of_isIso D.site D.base D.base_mem (Stacks.AlgebraicGeometry.Space.firstChernBivariantTestIso D g).hom
  have hN := Stacks.AlgebraicGeometry.Space.modulePullbackInvertible (Stacks.AlgebraicGeometry.Space.firstChernBivariantFst D sX hX g hX') L hL
  have hsndf := Stacks.AlgebraicGeometry.Space.isFlat_of_isEtale D.site D.base D.base_mem
    (Stacks.AlgebraicGeometry.Space.isEtale_of_isIso D.site D.base D.base_mem (pullback.snd (𝟙 X) g))
  have hsndr := Stacks.AlgebraicGeometry.Space.hasRelativeDimension_zero_of_isIso D.site D.base D.base_mem
    (pullback.snd (𝟙 X) g) hY'.1
  have ha := (congrArg (Stacks.AlgebraicGeometry.Space.cycleGroupDegreeCongr D _ (congrArg (· + 1) (Int.sub_add_cancel k 1).symm))
      (Stacks.AlgebraicGeometry.Space.properCyclePushforward_firstChernBivariantTestIso D sX g hY' hX' (k + 1) α)).trans
    (Stacks.AlgebraicGeometry.Space.flatPullbackMap_cycleGroupDegreeCongr D _ hX' _ hY' _ (Stacks.AlgebraicGeometry.Space.pullbackSnd_id_comp D sX g) 0 hsndf
      hsndr (rfl : k + 1 = k + 1) (congrArg (· + 1) (Int.sub_add_cancel k 1).symm)
      (Int.add_zero _)
      ((Int.add_zero (k + 1)).trans (congrArg (· + 1) (Int.sub_add_cancel k 1).symm)) α)
  obtain ⟨g₀, hsq⟩ := Stacks.AlgebraicGeometry.Space.exists_isPullback_vanishingLocus_pullbackSheaf D (g ≫ sX) hY'
    (pullback.fst (𝟙 X) g ≫ sX) hX' (ObjectProperty.homMk (pullback.snd (𝟙 X) g)) M t hM
  have hg₀ := Stacks.AlgebraicGeometry.Space.isFlat_and_hasRelativeDimension_gysinPullbackProjection D (g ≫ sX) hY'
    (pullback.fst (𝟙 X) g ≫ sX) hX' (Stacks.AlgebraicGeometry.Space.pullbackSnd_id_comp D sX g) 0 hsndf hsndr M t hsq
  have hab : iso.hom ≫ g₀ = pullback.snd (𝟙 X) ((𝔻).val.ι ≫ g) := by
    rw [← cancel_mono (𝔻).val.ι, Category.assoc, hsq.w, ← Category.assoc, hiso]
    simp
  have hfst : iso.hom ≫ (𝔼').val.ι ≫ pullback.fst (𝟙 X) g =
      pullback.fst (𝟙 X) ((𝔻).val.ι ≫ g) := by
    rw [← Category.assoc, hiso]
    simp
  have hy := Stacks.AlgebraicGeometry.Space.properCyclePushforward_iso_firstChernBivariantTestIso D sX g hY' hX' M t hXd iso
    hbase hisoProper g₀ hab (Stacks.AlgebraicGeometry.Space.comp_structure_of_isPullback D (g ≫ sX) (pullback.fst (𝟙 X) g ≫ sX)
      (Stacks.AlgebraicGeometry.Space.pullbackSnd_id_comp D sX g) hsq) hg₀.1 hg₀.2 k
    (Stacks.AlgebraicGeometry.Space.gysinCycleMap D (g ≫ sX) 𝔻 h𝔻 k (Stacks.AlgebraicGeometry.Space.sectionGysinRule D (g ≫ sX) hY' M t k hM) α)
  refine ⟨_, _, ?_, ?_, Stacks.AlgebraicGeometry.Space.chowClassCanonical_properCyclePushforward_firstChernCap_eq_gysin D sX hX
    L hL g hY' hX' M t hM hXd iso hbase hisoProper hfst g₀ hsq hsndf hsndr hg₀.1 hg₀.2 k α _ ha _
    hy⟩
  · rw [Stacks.AlgebraicGeometry.Space.firstChernBivariantCap_chowClassCanonical, Stacks.AlgebraicGeometry.Space.chowGroupCanonicalDegreeCongr_chowClassCanonical,
      Stacks.AlgebraicGeometry.Space.canonicalFirstChernCapCanonical, AddMonoidHom.comp_apply,
      Stacks.AlgebraicGeometry.Space.cycleGroupDegreeCongr_firstChernCapCycleMap D _ hX' _ hN
        ((Int.sub_add_cancel k 1).trans (Int.add_sub_cancel k 1).symm)
        (congrArg (· + 1) ((Int.sub_add_cancel k 1).trans (Int.add_sub_cancel k 1).symm)),
      Stacks.AlgebraicGeometry.Space.cycleGroupDegreeCongr_cycleGroupDegreeCongr]
  · exact Stacks.AlgebraicGeometry.Space.firstChernBivariantCap_chowClassCanonical D sX hX L hL ((𝔻).val.ι ≫ g) h𝔻 hXd k _

end GysinNaturality

/-! ### Stacks 0ERM -/

section Registration

variable (D : Stacks.AlgebraicGeometry.Space.BaseSpaceDimensionSituation.{u}) {X : D.Ambient} (sX : X ⟶ D.space)
    (hX : D.IsGood sX) (L : Stacks.AlgebraicGeometry.Space.Modules.{u, u} D.site D.base D.base_mem X hX.1)
    (hL : Stacks.AlgebraicGeometry.Space.IsInvertibleModule (⟨X, hX.1⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces D.site D.base D.base_mem) L)

/-- In Situation 0EDT let `X/B` be good and let `ℒ` be an invertible `𝒪_X`-module. Then the
rule that to `f : X' ⟶ X` assigns `c₁(f^*ℒ) ∩ - : CH_k(X') ⟶ CH_{k-1}(X')` is a bivariant class
of degree `1`, in the sense of Stacks 0ERJ (`AlgebraicGeometry.Space.BivariantClassCanonical` for
`𝟙 X`, over the constructed Chow groups `AlgebraicGeometry.Space.chowGroupCanonical` of
Stacks 0EQ6). The cap operation is `AlgebraicGeometry.Space.firstChernBivariantCap`. -/
@[stacks 0ERM "the rule f : X' → X ↦ c_1(f^*L) ∩ - : CH_k(X') → CH_{k-1}(X'), for X/B good and
L an invertible O_X-module, is a bivariant class of degree 1"]
def _root_.Stacks.AlgebraicGeometry.Space.firstChernBivariantClass :
    Stacks.AlgebraicGeometry.Space.BivariantClassCanonical.{u + 1} D sX hX sX hX (𝟙 X) (Category.id_comp sX) 1 where
  cap g hY' hX' k := Stacks.AlgebraicGeometry.Space.firstChernBivariantCap D sX hX L hL g hY' hX' k
  proper_naturality g hY' hX' h hY'' hX'' hh h' sq hfst hh' k α :=
    Stacks.AlgebraicGeometry.Space.firstChernBivariantCap_proper_naturality D sX hX L hL g hY' hX' h hY'' hX'' hh h' sq hfst
      hh' k α
  flat_naturality g hY' hX' h hY'' hX'' hh r hr h' sq hfst hh' hr' k α :=
    Stacks.AlgebraicGeometry.Space.firstChernBivariantCap_flat_naturality D sX hX L hL g hY' hX' h hY'' hX'' hh r hr h' sq hfst
      hh' hr' k α
  gysin_naturality g hY' hX' M t hM hXd iso hiso hbase hisoProper k α := by
    obtain ⟨β, γ, h₁, h₂, h₃⟩ := Stacks.AlgebraicGeometry.Space.firstChernBivariantCap_gysin_naturality D sX hX L hL g hY' hX'
      M t hM hXd iso hiso hbase hisoProper k α
    exact ⟨β, γ, h₁.trans (Stacks.AlgebraicGeometry.Space.chowGroupCanonicalDegreeCongr_chowClassCanonical D _ hX' _ β), h₂, h₃⟩

end Registration

end AlgebraicGeometry.Space

end
