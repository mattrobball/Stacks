module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.Topology.Constructible
public import StacksCore.Tactic.StacksAttribute
public import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleQuasiFinite
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.FiniteFlat
public import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.DegreeStratification
public import StacksFrontier.AlgebraicGeometry.Schemes.ZariskiAndSeparation.Separated
public import StacksFrontier.Topology.Stratification.Partition
import StacksFrontier.AlgebraicGeometry.Properties.DimensionZero

/-!
# Finite étale stratification of an étale morphism

Let `f : U ⟶ X` be an étale morphism of quasi-compact and quasi-separated schemes. Then `X` is
partitioned into constructible locally closed subschemes over each of which `f` becomes finite
étale.

For a *separated* `f` this is the stratification of the target by the degree of the fibres,
[Stacks Project, Tag 07RZ]: the morphism is flat, locally of finite presentation and locally
quasi-finite, so the locus where the fibre degree is `r` is the difference of two closed subsets
and carries an immersed subscheme whose inclusion is quasi-compact; the base change to it is
finite locally free of degree `r`, hence finite. Quasi-compactness of the source bounds the
fibre degrees, [Stacks Project, Tag 03JA], so only finitely many strata are nonempty and the
complement of each step of the filtration is retrocompact — which is what makes the strata
constructible and not merely locally closed.

In general `f` is covered by finitely many affine opens, each separated over `X`, and the
separated case applies to every pairwise intersection of the members of that cover. Passing to
the common refinement of the resulting partitions gives a partition over whose strata all those
pairwise intersections become finite. Over such a stratum the base change of `f` is separated,
by the affine-intersection criterion [Stacks Project, Tag 01KP], and universally closed, so being
also locally quasi-finite it is finite.

## Main results

* `AlgebraicGeometry.exists_constructible_partition_finite_etale`: a partition of `X` into
  constructible locally closed strata over each of which `f` is finite étale.

## Implementation notes

A stratum is recorded by an immersion into `X` with the prescribed image, rather than as a
subset alone, so that the base change of `f` to it is a morphism of schemes. The partition is a
`Set (Set X)` satisfying `IsTopologicalPartition`, whose covering clause is the statement that
every point of `X` lies in exactly one part.

## References

* [Stacks Project, Tag 03S0](https://stacks.math.columbia.edu/tag/03S0)
* [Stacks Project, Tag 07RZ](https://stacks.math.columbia.edu/tag/07RZ)
* [Stacks Project, Tag 03JA](https://stacks.math.columbia.edu/tag/03JA)
* [Stacks Project, Tag 01KP](https://stacks.math.columbia.edu/tag/01KP)
-/

namespace Stacks
@[expose] public noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits

universe u

namespace AlgebraicGeometry
open scoped _root_.AlgebraicGeometry

/-! ### The separated case -/

/-- The image of a quasi-compact immersion is retrocompact. -/
private lemma isRetrocompact_range_of_isImmersion_of_quasiCompact {T S : AlgebraicGeometry.Scheme.{u}}
    (i : T ⟶ S) [AlgebraicGeometry.IsImmersion i] [AlgebraicGeometry.QuasiCompact i] : IsRetrocompact (Set.range i.base) := by
  intro K hKcompact hKopen
  have hpre : IsCompact (i.base ⁻¹' K) :=
    (AlgebraicGeometry.Scheme.Hom.isSpectralMap i).isCompact_preimage_of_isOpen hKopen hKcompact
  have himg : IsCompact (i.base '' (i.base ⁻¹' K)) := hpre.image i.continuous
  rwa [Set.image_preimage_eq_inter_range, Set.inter_comm] at himg

/-- The case of a separated `f`: the strata are the loci of constant fibre degree,
[Stacks Project, Tag 07RZ]. -/
private theorem exists_constructible_partition_finite_etale_of_isSeparated
    {U X : AlgebraicGeometry.Scheme.{u}} [CompactSpace U] [QuasiSeparatedSpace U]
    [CompactSpace X] [QuasiSeparatedSpace X] (f : U ⟶ X) [AlgebraicGeometry.Etale f] [AlgebraicGeometry.IsSeparated f] :
    ∃ P : Set (Set X), IsTopologicalPartition P ∧
      (∀ S ∈ P, Topology.IsConstructible S) ∧
      (∀ S ∈ P, ∃ (Y : AlgebraicGeometry.Scheme.{u}) (i : Y ⟶ X),
        AlgebraicGeometry.IsImmersion i ∧ Set.range i.base = S ∧
          AlgebraicGeometry.IsFinite (pullback.fst i f) ∧ AlgebraicGeometry.Etale (pullback.fst i f)) := by
  classical
  obtain ⟨_, _⟩ := locallyQuasiFinite_of_etale f
  obtain ⟨N, hN⟩ := hasUniversallyBoundedFibers_of_locallyQuasiFinite f
  obtain ⟨Z, Y, i, hZclosed, hZ0, hZstep, hZunion, himm, hqc, hrange, huniv⟩ :=
    exists_quasiCompact_stratification_of_finiteLocallyFree_rank f
  have hZmono : Monotone Z := monotone_nat_of_le_succ hZstep
  have hmem : ∀ (x : X) (r : ℕ),
      Stacks.Morphisms.IsFiniteLocallyFreeOfRank (f.fiberToSpecResidueField x) r ↔
        x ∈ Z (r + 1) \ Z r := by
    intro x r
    have h := huniv r (AlgebraicGeometry.Spec (X.residueField x)) (X.fromSpecResidueField x)
    rwa [show Set.range (X.fromSpecResidueField x).base = {x} from
      X.range_fromSpecResidueField x, Set.singleton_subset_iff] at h
  have hcov : ∀ x : X, ∃ r : ℕ, r ≤ N.toNat ∧ x ∈ Z (r + 1) \ Z r := by
    intro x
    obtain ⟨r, hle, hrank⟩ := hN x
    exact ⟨r, by omega, (hmem x r).mp hrank⟩
  have hdisj : ∀ {r r' : ℕ} {x : X}, x ∈ Z (r + 1) \ Z r → x ∈ Z (r' + 1) \ Z r' → r = r' := by
    intro r r' x hx hx'
    by_contra hne
    rcases Nat.lt_or_ge r r' with h | h
    · exact hx'.2 (hZmono (by omega) hx.1)
    · exact hx.2 (hZmono (by omega : r' + 1 ≤ r) hx'.1)
  have hretro : ∀ r : ℕ, IsRetrocompact (Z (r + 1) \ Z r) := by
    intro r
    have := himm r
    have := hqc r
    rw [← hrange r]
    exact isRetrocompact_range_of_isImmersion_of_quasiCompact (i r)
  have hcompl : ∀ k : ℕ, (Z k)ᶜ = ⋃ r ∈ Set.Ico k (N.toNat + 1), (Z (r + 1) \ Z r) := by
    intro k
    ext x
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_Ico, exists_prop]
    constructor
    · intro hx
      obtain ⟨r, hrn, hxr⟩ := hcov x
      refine ⟨r, ⟨?_, by omega⟩, hxr⟩
      by_contra hlt
      exact hx (hZmono (by omega) hxr.1)
    · rintro ⟨r, ⟨hkr, -⟩, hxr⟩
      exact fun hxk => hxr.2 (hZmono hkr hxk)
  have hconstrZ : ∀ k : ℕ, Topology.IsConstructible (Z k) := by
    intro k
    refine Topology.IsConstructible.of_compl ?_
    refine IsRetrocompact.isConstructible (hZclosed k).isOpen_compl ?_
    rw [hcompl k]
    exact IsRetrocompact.biUnion (Set.finite_Ico k (N.toNat + 1)) fun r _ => hretro r
  refine ⟨{S | ∃ r : ℕ, S = Z (r + 1) \ Z r ∧ S.Nonempty}, ⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · rintro ⟨r, -, hne⟩
    exact Set.not_nonempty_empty hne
  · intro x
    obtain ⟨r, -, hxr⟩ := hcov x
    refine ⟨Z (r + 1) \ Z r, ⟨⟨r, rfl, ⟨x, hxr⟩⟩, hxr⟩, ?_⟩
    rintro S ⟨⟨r', rfl, -⟩, hxs⟩
    rw [hdisj hxs hxr]
  · rintro S ⟨r, rfl, -⟩
    have := himm r
    rw [← hrange r]
    exact (i r).isLocallyClosed_range
  · rintro S ⟨r, rfl, -⟩
    exact (hconstrZ (r + 1)).sdiff (hconstrZ r)
  · rintro S ⟨r, rfl, -⟩
    have h₁ : Stacks.Morphisms.IsFiniteLocallyFreeOfRank (pullback.fst (i r) f) r :=
      (rank_pullback_symmetry f (i r) r).mpr ((huniv r (Y r) (i r)).mpr (hrange r).le)
    have hlf : Stacks.Morphisms.IsFiniteLocallyFree (pullback.fst (i r) f) :=
      Stacks.Morphisms.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ r
    have hfin :=
      (Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation
        (pullback.fst (i r) f)).mp hlf
    exact ⟨Y r, i r, himm r, hrange r, hfin.1, inferInstance⟩

/-! ### Reduction of the general case to the separated one -/

/-- A closed-map property can be checked on a finite open cover of the source. -/
private theorem isClosedMap_of_finite_openCover
    {U X : AlgebraicGeometry.Scheme.{u}} (f : U ⟶ X) (𝒰 : U.OpenCover) [Finite 𝒰.I₀]
    (hclosed : ∀ i, IsClosedMap (𝒰.f i ≫ f).base) : IsClosedMap f.base := by
  intro C hC
  have himage : f.base '' C = ⋃ i, (𝒰.f i ≫ f).base '' ((𝒰.f i).base ⁻¹' C) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨z, hz⟩ := 𝒰.covers y
      exact Set.mem_iUnion.2 ⟨𝒰.idx y, z, by simpa [hz] using hy, by simp [hz]⟩
    · intro hx
      obtain ⟨i, z, hzC, hzx⟩ := Set.mem_iUnion.1 hx
      exact ⟨𝒰.f i z, hzC, hzx⟩
  rw [himage]
  exact isClosed_iUnion_of_finite fun i => hclosed i _
    (hC.preimage (AlgebraicGeometry.Scheme.Hom.continuous (𝒰.f i)))

/-- Universal closedness can be checked on a finite open cover of the source. -/
private theorem universallyClosed_of_finite_openCover
    {U X : AlgebraicGeometry.Scheme.{u}} (f : U ⟶ X) (𝒰 : U.OpenCover) [Finite 𝒰.I₀]
    (hfinite : ∀ i, AlgebraicGeometry.IsFinite (𝒰.f i ≫ f)) : AlgebraicGeometry.UniversallyClosed f := by
  rw [AlgebraicGeometry.universallyClosed_eq]
  intro U' X' i₁ i₂ f' hpb
  let 𝒱 := 𝒰.pullback₁ i₁
  have : Finite 𝒱.I₀ := inferInstanceAs (Finite 𝒰.I₀)
  have (i : 𝒱.I₀) : AlgebraicGeometry.IsFinite (𝒱.f i ≫ f') := by
    have hpb₁ : IsPullback (𝒱.f i) (pullback.snd i₁ (𝒰.f i)) i₁ (𝒰.f i) :=
      IsPullback.of_hasPullback i₁ (𝒰.f i)
    exact MorphismProperty.of_isPullback (hpb₁.paste_horiz hpb).flip (hfinite i)
  exact isClosedMap_of_finite_openCover f' 𝒱 fun i => AlgebraicGeometry.Scheme.Hom.isClosedMap _

/-- A morphism with quasi-compact source has a finite open cover of its source on which the
restrictions are separated. The members of the cover are chosen affine and over affine opens of
the target. -/
private theorem exists_finite_openCover_separated_restrictions
    {U X : AlgebraicGeometry.Scheme.{u}} [CompactSpace U] (f : U ⟶ X) :
    ∃ 𝒰 : AlgebraicGeometry.Scheme.OpenCover.{u} U, Finite 𝒰.I₀ ∧
      (∀ i, AlgebraicGeometry.IsAffine (𝒰.X i)) ∧ ∀ i, AlgebraicGeometry.IsSeparated (𝒰.f i ≫ f) := by
  classical
  let V := X.affineCover
  let C := V.pullback₁ f
  let A := AlgebraicGeometry.Scheme.OpenCover.affineRefinement C
  let B := A.openCover
  let 𝒰 := B.finiteSubcover
  let e := AlgebraicGeometry.Scheme.OpenCover.fromAffineRefinement C
  refine ⟨𝒰, inferInstance, ?_, ?_⟩
  · intro i
    let l := B.idx i.val
    change AlgebraicGeometry.IsAffine (B.X l)
    exact AlgebraicGeometry.Scheme.isAffine_affineOpenCover _ A l
  · intro i
    let l := B.idx i.val
    let j : V.I₀ := e.s₀ l
    let h : B.X l ⟶ V.X j := e.h₀ l ≫ V.pullbackHom f j
    have hfactor : h ≫ V.f j = 𝒰.f i ≫ f := by
      dsimp [h]
      rw [Category.assoc, AlgebraicGeometry.Scheme.Cover.pullbackHom_map, ← Category.assoc, e.w₀ l]
      rfl
    have : AlgebraicGeometry.IsAffine (B.X l) := AlgebraicGeometry.Scheme.isAffine_affineOpenCover _ A _
    have : AlgebraicGeometry.IsAffine (V.X j) := AlgebraicGeometry.Scheme.isAffine_affineOpenCover X X.affineOpenCover j
    have : AlgebraicGeometry.IsSeparated h := AlgebraicGeometry.IsSeparated.of_isAffineHom h
    have : AlgebraicGeometry.IsSeparated (X.affineCover.f j) := inferInstance
    have : AlgebraicGeometry.IsSeparated (V.f j) := inferInstance
    rw [← hfactor]
    exact (AlgebraicGeometry.IsSeparated.comp_iff (f := h) (g := V.f j)).2 inferInstance

/-- The common refinement of a finite family of partitions, omitting empty intersections. -/
private def topologicalCommonRefinement {T : Type*} [TopologicalSpace T]
    {ι : Type*} [Fintype ι] (P : ι → Set (Set T)) : Set (Set T) :=
  {S | ∃ t : ι → Set T, (∀ i, t i ∈ P i) ∧ S = ⋂ i, t i ∧ S.Nonempty}

/-- The common refinement of finitely many topological partitions is a topological
partition. -/
private theorem isTopologicalPartition_topologicalCommonRefinement
    {T : Type*} [TopologicalSpace T] {ι : Type*} [Fintype ι]
    (P : ι → Set (Set T)) (hP : ∀ i, IsTopologicalPartition (P i)) :
    IsTopologicalPartition (topologicalCommonRefinement P) := by
  classical
  have hempty : ∅ ∉ topologicalCommonRefinement P := by
    rintro ⟨t, -, -, hne⟩
    exact Set.not_nonempty_empty hne
  have huniq : ∀ x : T, ∃! S ∈ topologicalCommonRefinement P, x ∈ S := by
    intro x
    choose t htmem hxt using fun i => ((hP i).1.2 x).exists
    refine ⟨⋂ i, t i, ⟨⟨t, htmem, rfl, ⟨x, Set.mem_iInter.mpr hxt⟩⟩,
      Set.mem_iInter.mpr hxt⟩, ?_⟩
    rintro S ⟨⟨t', ht'mem, hEq, -⟩, hxS⟩
    have htt' : t = t' := by
      funext i
      exact ((hP i).1.2 x).unique ⟨htmem i, hxt i⟩
        ⟨ht'mem i, (Set.mem_iInter.mp (hEq ▸ hxS)) i⟩
    rw [hEq, htt']
  have hlocallyClosed : ∀ S ∈ topologicalCommonRefinement P, IsLocallyClosed S := by
    rintro S ⟨t, ht, rfl, hne⟩
    choose O Z hO hZ htOZ using fun i => (hP i).2 (t i) (ht i)
    refine ⟨⋂ i, O i, ⋂ i, Z i, isOpen_iInter_of_finite hO, isClosed_iInter hZ, ?_⟩
    ext x
    simp [htOZ, forall_and]
  exact ⟨⟨hempty, huniq⟩, hlocallyClosed⟩

/-- A finite intersection of immersion ranges is represented by an immersion, with its canonical
maps to all the factors. -/
private theorem exists_common_intersection_immersion
    {X : AlgebraicGeometry.Scheme.{u}} {ι : Type*} (T : ι → Set X) (Y : ι → AlgebraicGeometry.Scheme.{u})
    (j : ∀ i, Y i ⟶ X) (hj : ∀ i, AlgebraicGeometry.IsImmersion (j i))
    (hrange : ∀ i, Set.range (j i).base = T i) (I : Finset ι) :
    ∃ (Z : AlgebraicGeometry.Scheme.{u}) (k : Z ⟶ X), AlgebraicGeometry.IsImmersion k ∧
      Set.range k.base = Set.iInter (fun i : {i // i ∈ I} => T i.val) ∧
      ∀ i, i ∈ I → ∃ h : Z ⟶ Y i, h ≫ j i = k := by
  classical
  induction I using Finset.induction_on with
  | empty =>
      refine ⟨X, 𝟙 X, inferInstance, ?_, ?_⟩
      · ext x
        simp
      · simp
  | @insert a I ha hI =>
      obtain ⟨Z, k, hk, hr, hfac⟩ := hI
      let Z' := pullback k (j a)
      let k' : Z' ⟶ X := pullback.fst k (j a) ≫ k
      refine ⟨Z', k', inferInstance, ?_, ?_⟩
      · change Set.range (pullback.fst k (j a) ≫ k).base = _
        rw [AlgebraicGeometry.Scheme.Pullback.range_fst_comp, hr, hrange a]
        ext x
        simp only [Set.mem_inter_iff, Set.mem_iInter]
        constructor
        · rintro ⟨hxI, hxa⟩ i
          rcases Finset.mem_insert.mp i.property with hia | hi
          · rw [hia]
            exact hxa
          · exact hxI ⟨i.val, hi⟩
        · intro hx
          refine ⟨?_, hx ⟨a, Finset.mem_insert_self ..⟩⟩
          intro i
          exact hx ⟨i.val, Finset.mem_insert_of_mem i.property⟩
      · intro i hi
        by_cases hia : i = a
        · subst i
          refine ⟨pullback.snd k (j a), ?_⟩
          simpa [k'] using (pullback.condition (f := k) (g := j a)).symm
        · have hiI : i ∈ I := (Finset.mem_insert.mp hi).resolve_left hia
          obtain ⟨h, hh⟩ := hfac i hiI
          refine ⟨pullback.fst k (j a) ≫ h, ?_⟩
          simp [k', Category.assoc, hh]

/-- Pullback along a composite agrees with the iterated pullback for finiteness. -/
private lemma isFinite_pullback_comp
    {A B C D : AlgebraicGeometry.Scheme.{u}} (f : A ⟶ C) (g : B ⟶ C) (h : D ⟶ B)
    [AlgebraicGeometry.IsFinite (pullback.fst g f)] : AlgebraicGeometry.IsFinite (pullback.fst (h ≫ g) f) := by
  let q := pullback.fst h (pullback.fst g f)
  let r := pullback.snd h (pullback.fst g f) ≫ pullback.snd g f
  have H : IsPullback q r (h ≫ g) f :=
    (IsPullback.of_hasPullback h (pullback.fst g f)).paste_vert
      (IsPullback.of_hasPullback g f)
  let e := H.isoPullback
  have he : e.hom ≫ pullback.fst (h ≫ g) f = q := H.isoPullback_hom_fst
  have hq : AlgebraicGeometry.IsFinite q := inferInstance
  have : AlgebraicGeometry.IsFinite e.inv := inferInstance
  have hcomp : AlgebraicGeometry.IsFinite (e.inv ≫ q) := inferInstance
  have he' : e.inv ≫ q = pullback.fst (h ≫ g) f := by
    rw [← he]
    simp
  rwa [he'] at hcomp

/-- Finiteness of the pullback over an open chart gives finiteness of the corresponding member
of the pulled-back open cover. -/
private lemma isFinite_openPullback_chart
    {U X Z : AlgebraicGeometry.Scheme.{u}} (f : U ⟶ X) (k : Z ⟶ X) (V : U.Opens)
    [AlgebraicGeometry.IsFinite (pullback.fst k (V.ι ≫ f))] :
    AlgebraicGeometry.IsFinite (pullback.fst (pullback.snd k f) V.ι ≫ pullback.fst k f) := by
  let qP := pullback.fst (pullback.snd k f) V.ι
  let qV := pullback.snd (pullback.snd k f) V.ι
  let qZ := qP ≫ pullback.fst k f
  have H : IsPullback qZ qV k (V.ι ≫ f) :=
    (((IsPullback.of_hasPullback (pullback.snd k f) V.ι).flip).paste_vert
      (IsPullback.of_hasPullback k f).flip).flip
  let e := H.isoPullback
  have he : e.hom ≫ pullback.fst k (V.ι ≫ f) = qZ := H.isoPullback_hom_fst
  have hcomp : AlgebraicGeometry.IsFinite (e.hom ≫ pullback.fst k (V.ι ≫ f)) := inferInstance
  rwa [he] at hcomp

/-- An open chart inside a finite scheme over the same base is closed in that chart: the finite
map to the base cancels across the finite, hence separated, chart map. -/
private lemma isClosedImmersion_of_isOpenImmersion_of_finite_comp
    {A B C : AlgebraicGeometry.Scheme.{u}} (g : A ⟶ B) (h : B ⟶ C)
    [AlgebraicGeometry.IsOpenImmersion g] [AlgebraicGeometry.IsFinite (g ≫ h)] [AlgebraicGeometry.IsSeparated h] :
    AlgebraicGeometry.IsClosedImmersion g :=
  (AlgebraicGeometry.IsClosedImmersion.iff_isFinite_and_mono g).2 ⟨AlgebraicGeometry.IsFinite.of_comp g h, inferInstance⟩

/-- If all pairwise overlaps of an open cover are finite over the base, so is each member. -/
private lemma isFinite_pullback_opensRange_of_pairwise
    {U X T : AlgebraicGeometry.Scheme.{u}} (f : U ⟶ X) (k : T ⟶ X) (𝒰 : U.OpenCover)
    (hfinite : ∀ i j, AlgebraicGeometry.IsFinite
      (pullback.fst k (((𝒰.f i).opensRange ⊓ (𝒰.f j).opensRange).ι ≫ f))) (i : 𝒰.I₀) :
    AlgebraicGeometry.IsFinite (pullback.fst k ((𝒰.f i).opensRange.ι ≫ f)) := by
  rw [← inf_idem (𝒰.f i).opensRange]
  exact hfinite i i

/-- Pairwise finite chart overlaps make an étale map separated over an affine base: the chart
intersections are finite over the base, hence closed in each finite chart, and the
affine-intersection criterion then applies. -/
private lemma separated_of_pairwise_finite_affineTarget
    {U X T : AlgebraicGeometry.Scheme.{u}} (f : U ⟶ X) (k : T ⟶ X)
    (𝒰 : U.OpenCover) [Finite 𝒰.I₀] [AlgebraicGeometry.IsAffine T]
    (hfinite : ∀ i j, AlgebraicGeometry.IsFinite
      (pullback.fst k (((𝒰.f i).opensRange ⊓ (𝒰.f j).opensRange).ι ≫ f))) :
    AlgebraicGeometry.IsSeparated (pullback.fst k f) := by
  classical
  let V := pullback k f
  let p := pullback.fst k f
  let q := pullback.snd k f
  apply isSeparated_of_affine_intersections p
  intro x y hxy
  let i := 𝒰.idx (q x)
  let j := 𝒰.idx (q y)
  let A : U.Opens := (𝒰.f i).opensRange
  let B : U.Opens := (𝒰.f j).opensRange
  let A' : V.Opens := q ⁻¹ᵁ A
  let B' : V.Opens := q ⁻¹ᵁ B
  let C' : V.Opens := A' ⊓ B'
  have hfi : AlgebraicGeometry.IsFinite (pullback.fst k (A.ι ≫ f)) :=
    isFinite_pullback_opensRange_of_pairwise f k 𝒰 hfinite i
  have hfj : AlgebraicGeometry.IsFinite (pullback.fst k (B.ι ≫ f)) :=
    isFinite_pullback_opensRange_of_pairwise f k 𝒰 hfinite j
  have hfij : AlgebraicGeometry.IsFinite (pullback.fst k ((A ⊓ B).ι ≫ f)) := hfinite i j
  have hfinι : ∀ {Y : AlgebraicGeometry.Scheme.{u}} (a : Y ⟶ V) [AlgebraicGeometry.IsOpenImmersion a], AlgebraicGeometry.IsFinite (a ≫ p) →
      ∀ {W : V.Opens}, a.opensRange = W → AlgebraicGeometry.IsFinite (W.ι ≫ p) := by
    intro Y a _ hfin W ha
    have hrange : Set.range a.base = Set.range W.ι.base := by
      rw [← AlgebraicGeometry.Scheme.Hom.coe_opensRange, ha]
      simp
    let e := AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq a W.ι hrange
    have he : e.hom ≫ W.ι = a := AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq_hom_fac a W.ι hrange
    have : AlgebraicGeometry.IsFinite (e.hom ≫ W.ι ≫ p) := by
      rwa [← Category.assoc, he]
    simpa using (inferInstance : AlgebraicGeometry.IsFinite (e.inv ≫ e.hom ≫ W.ι ≫ p))
  have hpre : ∀ O : U.Opens, AlgebraicGeometry.IsFinite (pullback.fst k (O.ι ≫ f)) →
      AlgebraicGeometry.IsAffineOpen (q ⁻¹ᵁ O) ∧ AlgebraicGeometry.IsFinite ((q ⁻¹ᵁ O).ι ≫ p) := by
    intro O _
    let a := pullback.fst q O.ι
    have ha : a.opensRange = q ⁻¹ᵁ O := by
      simp [a, AlgebraicGeometry.Scheme.Hom.opensRange_pullbackFst]
    have hfin : AlgebraicGeometry.IsFinite (a ≫ p) := isFinite_openPullback_chart f k O
    have : AlgebraicGeometry.IsAffineHom (a ≫ p) := inferInstance
    have : AlgebraicGeometry.IsAffine (pullback q O.ι) := AlgebraicGeometry.isAffine_of_isAffineHom (a ≫ p)
    refine ⟨?_, hfinι a hfin ha⟩
    rw [← ha]
    exact AlgebraicGeometry.isAffineOpen_opensRange a
  have hA : AlgebraicGeometry.IsAffineOpen A' ∧ AlgebraicGeometry.IsFinite (A'.ι ≫ p) := hpre A hfi
  have hBaff : AlgebraicGeometry.IsAffineOpen B' := (hpre B hfj).1
  have hC : AlgebraicGeometry.IsAffineOpen C' ∧ AlgebraicGeometry.IsFinite (C'.ι ≫ p) := hpre (A ⊓ B) hfij
  let g : C'.toScheme ⟶ A'.toScheme := V.homOfLE (U := C') (V := A') inf_le_left
  let h : A'.toScheme ⟶ T := A'.ι ≫ p
  have hcomp : AlgebraicGeometry.IsFinite (g ≫ h) := by
    have hgh : g ≫ A'.ι = C'.ι := V.homOfLE_ι inf_le_left
    have hgh' : g ≫ h = C'.ι ≫ p := by
      simpa [h] using congrArg (fun t => t ≫ p) hgh
    rw [hgh']
    exact hC.2
  have : AlgebraicGeometry.IsFinite (A'.ι ≫ p) := hA.2
  have : AlgebraicGeometry.IsSeparated h := by infer_instance
  have hgClosed : AlgebraicGeometry.IsClosedImmersion g :=
    isClosedImmersion_of_isOpenImmersion_of_finite_comp g h
  have hclosed : IsClosed ((A'.ι ⁻¹ᵁ C' : A'.toScheme.Opens) : Set A'.toScheme) := by
    rw [← AlgebraicGeometry.Scheme.opensRange_homOfLE]
    simpa [AlgebraicGeometry.Scheme.Hom.coe_opensRange] using hgClosed.isClosedEmbedding.isClosed_range
  have hsec : Function.Surjective (sectionTensorMap V A' B') :=
    sectionTensorMap_surjective_of_isClosed_inf V hA.1 hC.1 hclosed
  exact ⟨A', B', ⊤, 𝒰.covers (q x), 𝒰.covers (q y), hA.1, hBaff, AlgebraicGeometry.isAffineOpen_top T, le_top,
    le_top, hC.1, hsec⟩

/-- The affine-base separatedness argument is local on the target. -/
private lemma separated_of_pairwise_finite
    {U X T : AlgebraicGeometry.Scheme.{u}} (f : U ⟶ X) (k : T ⟶ X)
    (𝒰 : U.OpenCover) [Finite 𝒰.I₀]
    (hfinite : ∀ i j, AlgebraicGeometry.IsFinite
      (pullback.fst k (((𝒰.f i).opensRange ⊓ (𝒰.f j).opensRange).ι ≫ f))) :
    AlgebraicGeometry.IsSeparated (pullback.fst k f) := by
  rw [AlgebraicGeometry.IsZariskiLocalAtTarget.iff_of_iSup_eq_top
    (P := @AlgebraicGeometry.IsSeparated) (fun W : T.affineOpens => W.val) (AlgebraicGeometry.iSup_affineOpens_eq_top T)]
  intro W
  let kW := W.val.ι ≫ k
  have hfiniteW (i j : 𝒰.I₀) : AlgebraicGeometry.IsFinite
      (pullback.fst kW (((𝒰.f i).opensRange ⊓ (𝒰.f j).opensRange).ι ≫ f)) := by
    let g := ((𝒰.f i).opensRange ⊓ (𝒰.f j).opensRange).ι ≫ f
    have : AlgebraicGeometry.IsFinite (pullback.fst k g) := hfinite i j
    exact isFinite_pullback_comp g k W.val.ι
  have hsep : AlgebraicGeometry.IsSeparated (pullback.fst kW f) :=
    separated_of_pairwise_finite_affineTarget f kW 𝒰 hfiniteW
  let p := pullback.fst k f
  let q := pullback.snd k f
  let e₁ : Arrow.mk (pullback.snd p W.val.ι) ≅ Arrow.mk (pullback.fst W.val.ι p) :=
    Arrow.isoMk (pullbackSymmetry p W.val.ι) (Iso.refl _) (pullbackSymmetry_hom_comp_fst _ _)
  have H : IsPullback (pullback.fst W.val.ι p) (pullback.snd W.val.ι p ≫ q) kW f :=
    (IsPullback.of_hasPullback W.val.ι p).paste_vert (IsPullback.of_hasPullback k f)
  let e₂ : Arrow.mk (pullback.fst W.val.ι p) ≅ Arrow.mk (pullback.fst kW f) :=
    Arrow.isoMk H.isoPullback (Iso.refl _) H.isoPullback_hom_fst
  let e₃ := AlgebraicGeometry.morphismRestrictOpensRange p W.val.ι
  have hEq : W.val.ι.opensRange = W.val := by
    ext x
    simp
  let e₄ := AlgebraicGeometry.morphismRestrictEq p hEq
  have hlocalRange : AlgebraicGeometry.IsSeparated (p ∣_ W.val.ι.opensRange) :=
    (MorphismProperty.arrow_mk_iso_iff (P := @AlgebraicGeometry.IsSeparated)
      (e₃.trans (e₁.trans e₂))).mpr hsep
  exact (MorphismProperty.arrow_mk_iso_iff (P := @AlgebraicGeometry.IsSeparated) e₄).mp hlocalRange

/-- Simultaneously stratify all the affine source charts and their pairwise intersections so
that each chart intersection becomes finite over every stratum. -/
private theorem exists_pairwise_finite_partition
    {U X : AlgebraicGeometry.Scheme.{u}} [CompactSpace U] [QuasiSeparatedSpace U]
    [CompactSpace X] [QuasiSeparatedSpace X] (f : U ⟶ X) [AlgebraicGeometry.Etale f] :
    ∃ 𝒰 : AlgebraicGeometry.Scheme.OpenCover.{u} U, Finite 𝒰.I₀ ∧
      (∀ i, AlgebraicGeometry.IsAffine (𝒰.X i)) ∧
      ∃ P : Set (Set X), IsTopologicalPartition P ∧
        (∀ S ∈ P, Topology.IsConstructible S) ∧
        ∀ S ∈ P, ∃ (T : AlgebraicGeometry.Scheme.{u}) (k : T ⟶ X), AlgebraicGeometry.IsImmersion k ∧
          Set.range k.base = S ∧
          ∀ i j, AlgebraicGeometry.IsFinite
            (pullback.fst k ((((𝒰.f i).opensRange ⊓ (𝒰.f j).opensRange).ι) ≫ f)) := by
  classical
  obtain ⟨𝒰, hfinite, haffine, hsep⟩ := exists_finite_openCover_separated_restrictions f
  let κ := 𝒰.I₀ × 𝒰.I₀
  have : Fintype κ := Fintype.ofFinite κ
  let W (a : κ) : U.Opens := (𝒰.f a.1).opensRange ⊓ (𝒰.f a.2).opensRange
  let g (a : κ) : (W a).toScheme ⟶ X := (W a).ι ≫ f
  have hcompactRange (i : 𝒰.I₀) : IsCompact ((𝒰.f i).opensRange : Set U) := by
    have : AlgebraicGeometry.IsAffine (𝒰.X i) := haffine i
    have : CompactSpace (𝒰.X i) := AlgebraicGeometry.Scheme.compactSpace_of_isAffine _
    simpa only [AlgebraicGeometry.Scheme.Hom.coe_opensRange] using isCompact_range (𝒰.f i).continuous
  have hlocal (a : κ) :
      CompactSpace (W a).toScheme ∧ QuasiSeparatedSpace (W a).toScheme ∧
        AlgebraicGeometry.IsSeparated (g a) ∧ AlgebraicGeometry.Etale (g a) := by
    have : CompactSpace (W a).toScheme := isCompact_iff_compactSpace.mp <|
      QuasiSeparatedSpace.inter_isCompact _ _ (𝒰.f a.1).opensRange.is_open'
        (hcompactRange a.1) (𝒰.f a.2).opensRange.is_open' (hcompactRange a.2)
    have : QuasiSeparatedSpace (W a).toScheme := AlgebraicGeometry.quasiSeparatedSpace_of_quasiSeparated (W a).ι
    have hrange : Set.range ((W a).ι).base ⊆ Set.range (𝒰.f a.1).base := by
      rintro y ⟨w, rfl⟩
      exact AlgebraicGeometry.Scheme.Hom.mem_opensRange.mp w.property.1
    let h : (W a).toScheme ⟶ 𝒰.X a.1 := AlgebraicGeometry.IsOpenImmersion.lift (𝒰.f a.1) (W a).ι hrange
    have hfac : h ≫ 𝒰.f a.1 = (W a).ι := AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ _
    have hg : g a = h ≫ (𝒰.f a.1 ≫ f) := by
      dsimp [g]
      rw [← hfac, Category.assoc]
    have : AlgebraicGeometry.IsSeparated (𝒰.f a.1 ≫ f) := hsep a.1
    have : AlgebraicGeometry.IsSeparated (g a) := by rw [hg]; infer_instance
    have : AlgebraicGeometry.Etale (g a) := by rw [hg]; infer_instance
    exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  have hP (a : κ) : ∃ P : Set (Set X), IsTopologicalPartition P ∧
      (∀ S ∈ P, Topology.IsConstructible S) ∧
      ∀ S ∈ P, ∃ (Y : AlgebraicGeometry.Scheme.{u}) (j : Y ⟶ X), AlgebraicGeometry.IsImmersion j ∧
        Set.range j.base = S ∧ AlgebraicGeometry.IsFinite (pullback.fst j (g a)) ∧
          AlgebraicGeometry.Etale (pullback.fst j (g a)) := by
    obtain ⟨_, _, _, _⟩ := hlocal a
    exact exists_constructible_partition_finite_etale_of_isSeparated (g a)
  choose P hPpart hPcons hPdata using hP
  refine ⟨𝒰, hfinite, haffine, topologicalCommonRefinement P,
    isTopologicalPartition_topologicalCommonRefinement P hPpart, ?_, ?_⟩
  · rintro S ⟨T, hT, rfl, -⟩
    exact Topology.IsConstructible.iInter fun a => hPcons a (T a) (hT a)
  rintro S ⟨T, hT, rfl, -⟩
  choose Y j hjimm hjrange hjfinite using fun a => hPdata a (T a) (hT a)
  obtain ⟨Z, k, hkimm, hkrange, hfactor⟩ :=
    exists_common_intersection_immersion T Y j hjimm hjrange Finset.univ
  refine ⟨Z, k, hkimm, ?_, fun i j' => ?_⟩
  · rw [hkrange]
    ext x
    simp
  let a : κ := (i, j')
  obtain ⟨z, hz⟩ := hfactor a (Finset.mem_univ a)
  have : AlgebraicGeometry.IsFinite (pullback.fst (j a) (g a)) := (hjfinite a).1
  have hfin := isFinite_pullback_comp (g a) (j a) z
  rwa [hz] at hfin

/-- If all pairwise overlaps of a finite open chart cover are finite over the base, then the
whole étale pullback is finite over the base. -/
private theorem isFinite_of_pairwise_finite_chart_intersections
    {U X T : AlgebraicGeometry.Scheme.{u}} (f : U ⟶ X) [AlgebraicGeometry.Etale f] (k : T ⟶ X)
    (𝒰 : U.OpenCover) [Finite 𝒰.I₀]
    (hfinite : ∀ i j, AlgebraicGeometry.IsFinite
      (pullback.fst k (((𝒰.f i).opensRange ⊓ (𝒰.f j).opensRange).ι ≫ f))) :
    AlgebraicGeometry.IsFinite (pullback.fst k f) := by
  classical
  let p := pullback.fst k f
  have : AlgebraicGeometry.IsSeparated p := separated_of_pairwise_finite f k 𝒰 hfinite
  let A : 𝒰.I₀ → U.Opens := fun i => (𝒰.f i).opensRange
  let W : U.OpenCover := U.openCoverOfIsOpenCover A 𝒰.isOpenCover_opensRange
  have hWf (i : 𝒰.I₀) : W.f i = (A i).ι := by
    dsimp [W]
    exact AlgebraicGeometry.Scheme.openCoverOfIsOpenCover_f U A 𝒰.isOpenCover_opensRange i
  let V : (pullback k f).OpenCover := AlgebraicGeometry.Scheme.Pullback.openCoverOfRight W k f
  have : Finite W.I₀ := inferInstanceAs (Finite 𝒰.I₀)
  have hidx : V.I₀ = W.I₀ := AlgebraicGeometry.Scheme.Pullback.openCoverOfRight_I₀ W k f
  have : Finite V.I₀ := Finite.of_equiv W.I₀ (Equiv.cast hidx).symm
  have hchart := isFinite_pullback_opensRange_of_pairwise f k 𝒰 hfinite
  have hVfinite : ∀ i : W.I₀, AlgebraicGeometry.IsFinite (V.f i ≫ p) := by
    intro i
    have hcomp : V.f i ≫ p = pullback.fst k (W.f i ≫ f) := by
      simp only [V, p, AlgebraicGeometry.Scheme.Pullback.openCoverOfRight_f]
      exact (pullback.lift_fst _ _ _).trans (Category.comp_id _)
    rw [hcomp]
    exact hchart i
  have : AlgebraicGeometry.Etale p := inferInstanceAs (AlgebraicGeometry.Etale (pullback.fst k f))
  have : AlgebraicGeometry.LocallyOfFiniteType p := inferInstance
  have : AlgebraicGeometry.LocallyQuasiFinite p := (locallyQuasiFinite_of_etale p).2
  have : AlgebraicGeometry.UniversallyClosed p := universallyClosed_of_finite_openCover p V hVfinite
  have : AlgebraicGeometry.IsProper p := AlgebraicGeometry.IsProper.mk
  exact AlgebraicGeometry.IsFinite.of_isProper_of_locallyQuasiFinite p

/-- Let `f : U ⟶ X` be an étale morphism of quasi-compact and quasi-separated schemes. Then `X`
has a partition into constructible locally closed subschemes over each of which the base change
of `f` is finite étale. -/
@[stacks 03S0]
public theorem exists_constructible_partition_finite_etale
    {U X : AlgebraicGeometry.Scheme.{u}} [CompactSpace U] [QuasiSeparatedSpace U]
    [CompactSpace X] [QuasiSeparatedSpace X] (f : U ⟶ X) [AlgebraicGeometry.Etale f] :
    ∃ P : Set (Set X), IsTopologicalPartition P ∧
      (∀ S ∈ P, Topology.IsConstructible S) ∧
      (∀ S ∈ P, ∃ (Y : AlgebraicGeometry.Scheme.{u}) (i : Y ⟶ X),
        AlgebraicGeometry.IsImmersion i ∧ Set.range i.base = S ∧
          AlgebraicGeometry.IsFinite (pullback.fst i f) ∧ AlgebraicGeometry.Etale (pullback.fst i f)) := by
  obtain ⟨𝒰, _, -, P, hP, hconstructible, hfiniteCharts⟩ := exists_pairwise_finite_partition f
  refine ⟨P, hP, hconstructible, fun S hS => ?_⟩
  obtain ⟨T, k, hkimm, hkrange, hpairwise⟩ := hfiniteCharts S hS
  exact ⟨T, k, hkimm, hkrange,
    isFinite_of_pairwise_finite_chart_intersections f k 𝒰 hpairwise, inferInstance⟩

end AlgebraicGeometry

end
end Stacks
