module

public import StacksFrontier.AlgebraicGeometry.Descent.FamilyEffectivityLargeIndex
public import StacksFrontier.AlgebraicGeometry.Descent.FpqcEffective023T
public import StacksFrontier.AlgebraicGeometry.Descent.PullbackSectionsSheaf.HomPresheaf
public import StacksFrontier.AlgebraicGeometry.ModuleLimits.CanonicalRestriction
public import StacksFrontier.AlgebraicGeometry.PicardScheme.PicardSequenceSplitExact
public import StacksFrontier.AlgebraicGeometry.Quot.PolarizedLimitDescentHom
public import StacksFrontier.AlgebraicGeometry.Quot.PolarizedStackUnconditional
public import StacksFrontier.AlgebraicGeometry.Stacks.RepresentableDiagonal
public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.FibreProducts
public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.SieveToFamily

/-!
# The isomorphism presheaves of `𝒫olarized` are fppf sheaves

Let `x` and `y` be two polarized families over an object `U` of the big fppf site of a terminal
base scheme, read as objects of the fibre of the stack `𝒫olarized` of Stacks 0D1M over `U`. The
presheaf `Isom(x, y)` of Stacks 02ZB, transported to the big fppf site of `U` along the iterated
slice equivalence, is a sheaf for the fppf topology. This is the sheaf property that the proof of
Stacks 0D42 needs before it can glue local representations of `Isom(x, y)` by Stacks 01JJ.

## Main definitions

* `AlgebraicGeometry.polarizedIsomPresheaf`: the presheaf `Isom(x, y)` on the big fppf site of
  `U`.
* `AlgebraicGeometry.polarizedRestriction`, `AlgebraicGeometry.polarizedRestrictionMap` and
  `AlgebraicGeometry.polarizedMorPresheaf`: the chosen pullbacks of a polarized family to the
  objects of the big fppf site of `U`, their restriction maps, and the presheaf `Mor(x, y)` on
  that site.
* `AlgebraicGeometry.polarizedIsomPresheafObjEquiv`: a section of `Isom(x, y)` over `V` is a
  morphism of the fibre over `V` between the chosen pullbacks of `x` and `y`, and
  `AlgebraicGeometry.polarizedFiberHomEquiv`: such a morphism is a morphism of polarized families
  whose base map is the identity of `V`, read through the identifications of the two bases
  with `V`.
* `AlgebraicGeometry.PolarizedFamily.lineBundleComparison`: the morphism of pulled-back
  polarizations that a morphism of polarized families must restrict to on a member of a
  covering family.

## Main results

* `AlgebraicGeometry.isSheaf_polarizedIsomPresheaf`: **`Isom(x, y)` is an fppf sheaf.**
* `AlgebraicGeometry.isSheafFor_polarizedMorPresheaf`: `Mor(x, y)` satisfies the sheaf condition
  for every family of the big fppf site of `U` whose underlying morphisms of schemes form an fppf
  covering.
* `AlgebraicGeometry.polarizedIsomPresheaf_map_eq_iff`: the restriction maps of `Isom(x, y)` in
  terms of the restriction maps of the chosen pullbacks.
* `AlgebraicGeometry.BigFppfOver.isSheaf_of_isSheafFor_isCovering`: a presheaf on the big fppf
  site of a scheme is a sheaf as soon as it satisfies the sheaf condition for the chosen covering
  families.
* `AlgebraicGeometry.PolarizedFamily.Hom.ext_of_comp_eq_of_mem_fpqcPrecoverage` and
  `AlgebraicGeometry.PolarizedFamily.Hom.exists_comp_eq_of_mem_fpqcPrecoverage`: morphisms of
  polarized families are determined by, and glue from, their composites with a family of
  morphisms whose maps of total spaces form an fpqc covering.

## Implementation notes

The fibre of `𝒫olarized` over `V` is a groupoid, so `Isom(x, y)` is the presheaf `Mor(x, y)`
(`AlgebraicGeometry.Stack.isomPresheafIsoMorPresheaf`), and the work is the sheaf condition for
`Mor(x, y)` along a chosen fppf covering family `{Vᵢ ⟶ V}`. Write `x_V` and `x_{Vᵢ}` for the chosen
pullbacks. Because the squares of total spaces of `x_{Vᵢ} ⟶ x_V` are cartesian, the maps of total
spaces `X_{Vᵢ} ⟶ X_V` form an fppf, hence fpqc, covering of the scheme `X_V`; the total spaces
themselves need not lie in the site.

* *Total maps.* A compatible family of sections `mᵢ : x_{Vᵢ} ⟶ y_{Vᵢ}` gives maps
  `X_{Vᵢ} ⟶ Y_{Vᵢ} ⟶ Y_V`, which glue to `M : X_V ⟶ Y_V` because fpqc coverings of schemes are
  effective epimorphic (Mathlib's subcanonicity of the fpqc topology). The compatibility needed
  there concerns an arbitrary scheme `Z` mapping to two members; it is reduced to the
  compatibility of the family over the fibre product `Vᵢ ×_V Vⱼ`, which lies in the site, by
  lifting `Z` to the total space of the chosen pullback over that fibre product
  (`AlgebraicGeometry.exists_lift_polarizedRestriction`).
* *Cartesian square.* A morphism of the fibre has identity base map, so its square is cartesian
  exactly when its map of total spaces is an isomorphism. The inverses `mᵢ⁻¹` form a compatible
  family of `Mor(y, x)`, whose glued map is inverse to `M`.
* *Polarizations.* The comparisons of polarizations glue by fpqc descent of morphisms of
  quasi-coherent modules (`Stacks.Picard.exists_map_eq_of_pullHom_eq` with
  `Stacks.Picard.bijective_toDescentData_map_of_fpqc`), stated through
  `Stacks.AlgebraicGeometry.ModuleLimits.canStep`, whose composition law and whose compatibility
  with composition of polarized families (`PolarizedFamily.canStep_lineBundleComparison`) reduce
  the compatibility on `Z` to the one over the fibre product again; the inverses glue too, so the
  glued comparison is an isomorphism.

The structure functor `(polarizedStackUnconditional B hS hT).val.p` is only definitionally equal
to `AlgebraicGeometry.polarizedSliceProjection` after unfolding the semireducible
`InducedBicategory`, which makes the former unusable for rewriting; all lemmas are therefore
stated for `polarizedSliceProjection`, and the two instances of `Functor.IsFibered` declared here
(`AlgebraicGeometry.isFibered_polarizedSliceProjection` and
`AlgebraicGeometry.instIsFiberedPolarizedStackUnconditional`) make both spellings fibred.
Without the second one the presheaf `Isom(x, y)` of `polarizedStackUnconditional` cannot even be
formed.

## References

* [Stacks Project, Tag 0D42](https://stacks.math.columbia.edu/tag/0D42)
* [Stacks Project, Tag 02ZB](https://stacks.math.columbia.edu/tag/02ZB)
* [Stacks Project, Tag 023Q](https://stacks.math.columbia.edu/tag/023Q)
* [Stacks Project, Tag 023T](https://stacks.math.columbia.edu/tag/023T)
* [Stacks Project, Tag 0D1M](https://stacks.math.columbia.edu/tag/0D1M)
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite
open Stacks.AlgebraicGeometry.ModuleLimits (canHom canIso canStep canHom_comp canHom_comp_assoc
  canIso_hom canStep_canStep eq_canStep_of_canHom_comp)

namespace Stacks.AlgebraicGeometry.ModuleLimits

open _root_.AlgebraicGeometry _root_.Stacks.AlgebraicGeometry

/-- Carrying an isomorphism between pullbacks along a further pullback gives an isomorphism. -/
instance isIso_canStep {Zk Zj Zi : Scheme.{u}} (m : Zk ⟶ Zj) (g : Zj ⟶ Zi) (mg : Zk ⟶ Zi)
    (hmg : m ≫ g = mg) {F G : Zi.Modules}
    (ψ : (Scheme.Modules.pullback g).obj F ⟶ (Scheme.Modules.pullback g).obj G) [IsIso ψ] :
    IsIso (canStep m g mg hmg ψ) := by
  rw [canStep]; infer_instance

/-- Carrying a morphism between pullbacks along a further pullback commutes with inversion. -/
theorem canStep_inv {Zk Zj Zi : Scheme.{u}} (m : Zk ⟶ Zj) (g : Zj ⟶ Zi) (mg : Zk ⟶ Zi)
    (hmg : m ≫ g = mg) {F G : Zi.Modules}
    (ψ : (Scheme.Modules.pullback g).obj F ⟶ (Scheme.Modules.pullback g).obj G) [IsIso ψ] :
    canStep m g mg hmg (inv ψ) = inv (canStep m g mg hmg ψ) := by
  refine IsIso.eq_inv_of_hom_inv_id ?_
  rw [canStep, canStep]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Functor.map_comp_assoc, IsIso.hom_inv_id, CategoryTheory.Functor.map_id,
    Category.id_comp, Iso.inv_hom_id]

end Stacks.AlgebraicGeometry.ModuleLimits

namespace CategoryTheory

/-- Conjugating the members of a covering presieve by identifications of the sources and of the
target given by equalities of objects keeps it covering. -/
theorem _root_.Stacks.CategoryTheory.Presieve.ofArrows_eqToHom_mem {C : Type*} [Category C] (J : Precoverage C) {X X' : C}
    (hX : X = X') {ι : Type*} {Y Y' : ι → C} (hY : ∀ i, Y' i = Y i) {f : ∀ i, Y i ⟶ X}
    (h : Presieve.ofArrows Y f ∈ J X) :
    Presieve.ofArrows Y' (fun i => eqToHom (hY i) ≫ f i ≫ eqToHom hX) ∈ J X' := by
  subst hX
  obtain rfl : Y' = Y := funext hY
  simpa using h

/-- Conjugating the four sides of a pullback square by identifications of its vertices given by
equalities of objects keeps it a pullback square. -/
theorem _root_.Stacks.CategoryTheory.IsPullback.eqToHom_conj {C : Type*} [Category C] {P X Y Z P' X' Y' Z' : C}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst snd f g)
    (eP : P' = P) (eX : X = X') (eY : Y = Y') (eZ : Z = Z') :
    IsPullback (eqToHom eP ≫ fst ≫ eqToHom eX) (eqToHom eP ≫ snd ≫ eqToHom eY)
      (eqToHom eX.symm ≫ f ≫ eqToHom eZ) (eqToHom eY.symm ≫ g ≫ eqToHom eZ) := by
  subst eP eX eY eZ
  simpa using h

/-- A composite of a morphism with identifications given by equalities of objects equals the
same morphism conjugated by any other such identifications with the same endpoints. -/
theorem _root_.Stacks.CategoryTheory.eqToHom_comp_comp_eqToHom_eq {C : Type*} [Category C] {P X Q Y Px Py : C}
    (a₁ : P = X) (g : X ⟶ Y) (a₂ : Y = Px) (a₃ : Px = Py) (b₁ : P = X) (b₂ : X = Q)
    (c₁ : Q = X) (c₂ : Y = Py) :
    (eqToHom a₁ ≫ g ≫ eqToHom a₂) ≫ eqToHom a₃ =
      (eqToHom b₁ ≫ 𝟙 X ≫ eqToHom b₂) ≫ (eqToHom c₁ ≫ g ≫ eqToHom c₂) := by
  subst a₁ a₂ a₃ b₂
  simp

end CategoryTheory

namespace AlgebraicGeometry

/-! ### The sheaf condition on the big fppf site of a scheme -/

section SiteReduction

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The sieve generated by a chosen covering family of the big fppf site of `S` is a covering
sieve. -/
theorem _root_.Stacks.AlgebraicGeometry.BigFppfOver.sieve₀_mem_topology_of_isCovering {X : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
    {E : PreZeroHypercover.{u + 1} X} (hE : Stacks.AlgebraicGeometry.BigFppfOver.IsCovering B S hS ⟨X, E⟩) :
    E.sieve₀ ∈ Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS X := by
  rw [GrothendieckTopology.mem_over_iff, PreZeroHypercover.sieve₀, Sieve.overEquiv_ofArrows]
  exact Precoverage.generate_mem_toGrothendieck
    ⟨E.map (Stacks.AlgebraicGeometry.BigFppfOver.forget B S hS), rfl, hE⟩

/-- **A presheaf on the big fppf site of `S` is a sheaf as soon as it satisfies the sheaf
condition for the chosen covering families.** Every covering sieve contains a chosen covering
family, and so does the pullback of that family's sieve along any morphism into its target; the
sheaf condition for the sieve then follows from the one for the family by
`CategoryTheory.Presieve.isSheafFor_of_factorsThru`. -/
theorem _root_.Stacks.AlgebraicGeometry.BigFppfOver.isSheaf_of_isSheafFor_isCovering {P : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type*}
    (h : ∀ (X : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (E : PreZeroHypercover.{u + 1} X),
      Stacks.AlgebraicGeometry.BigFppfOver.IsCovering B S hS ⟨X, E⟩ → Presieve.IsSheafFor P E.presieve₀) :
    Presheaf.IsSheaf (Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS) P := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro X R hR
  obtain ⟨E, hE, hle⟩ := Stacks.AlgebraicGeometry.BigFppfOver.exists_isCovering_sieve₀_le B S hS hR
  refine Presieve.isSheafFor_of_factorsThru P (S := E.presieve₀) ?_ (h X E hE) ?_
  · intro Z g hg
    exact ⟨Z, 𝟙 Z, g, hle _ (Sieve.le_generate E.presieve₀ Z g hg), Category.id_comp g⟩
  · intro Y f _
    have hpb : E.sieve₀.pullback f ∈ Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS Y :=
      (Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS).pullback_stable f
        (Stacks.AlgebraicGeometry.BigFppfOver.sieve₀_mem_topology_of_isCovering B S hS hE)
    obtain ⟨E', hE', hle'⟩ := Stacks.AlgebraicGeometry.BigFppfOver.exists_isCovering_sieve₀_le B S hS hpb
    refine ⟨E'.presieve₀, (h Y E' hE').isSeparatedFor, ?_⟩
    intro Z g hg
    exact hle' _ (Sieve.le_generate E'.presieve₀ Z g hg)

end SiteReduction

/-! ### Gluing along fpqc coverings of schemes -/

section SchemeGluing

/-- **Morphisms of schemes glue along an fpqc covering** (Stacks 023Q): a family of morphisms
out of the members of an fpqc covering family which agree on every scheme mapping compatibly to
two members is the family of restrictions of a unique morphism out of the target. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.existsUnique_comp_eq_of_mem_fpqcPrecoverage {ι : Type*} {X Y : Scheme.{u}}
    {Xi : ι → Scheme.{u}} (c : ∀ i, Xi i ⟶ X)
    (hc : Presieve.ofArrows Xi c ∈ Scheme.fpqcPrecoverage.{u} X) (φ : ∀ i, Xi i ⟶ Y)
    (hφ : ∀ i j (Z : Scheme.{u}) (gi : Z ⟶ Xi i) (gj : Z ⟶ Xi j),
      gi ≫ c i = gj ≫ c j → gi ≫ φ i = gj ≫ φ j) :
    ∃! M : X ⟶ Y, ∀ i, c i ≫ M = φ i := by
  have hsheaf : Presieve.IsSheaf Scheme.fpqcTopology (yoneda.obj Y) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  have h := hsheaf.isSheafFor _ (Precoverage.generate_mem_toGrothendieck hc)
  rw [Presieve.isSheafFor_arrows_iff] at h
  exact h φ hφ

/-- The pullback map on morphisms of the pullback pseudofunctor of sheaves of modules is
`Stacks.AlgebraicGeometry.ModuleLimits.canStep`. -/
theorem _root_.Stacks.AlgebraicGeometry.modulePullbackPseudofunctor_pullHom_eq_canStep {X Y Z : Scheme.{u}} (f : X ⟶ Y)
    (g : Y ⟶ Z) (h : X ⟶ Z) (w : f ≫ g = h) (M N : Z.Modules)
    (φ : (Scheme.Modules.pullback g).obj M ⟶ (Scheme.Modules.pullback g).obj N) :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom
        (F := Stacks.AlgebraicGeometry.modulePullbackPseudofunctor) φ f h h w w = canStep f g h w φ := by
  rw [Stacks.AlgebraicGeometry.modulePullbackPseudofunctor_pullHom]
  rfl

/-- **Morphisms of quasi-coherent modules glue along an fpqc covering** (Stacks 023T): a family
of morphisms between the pullbacks of two quasi-coherent modules to the members of an fpqc
covering family, whose further pullbacks agree on every scheme mapping compatibly to two
members, is the family of pullbacks of one morphism. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Modules.exists_map_eq_of_canStep_eq {ι : Type*} {X : Scheme.{u}}
    {Xi : ι → Scheme.{u}} (c : ∀ i, Xi i ⟶ X)
    (hc : Presieve.ofArrows Xi c ∈ Scheme.fpqcPrecoverage.{u} X) {A A' : X.Modules}
    (hA : A.IsQuasicoherent) (hA' : A'.IsQuasicoherent)
    (ψ : ∀ i, (Scheme.Modules.pullback (c i)).obj A ⟶ (Scheme.Modules.pullback (c i)).obj A')
    (h : ∀ ⦃Z : Scheme.{u}⦄ (k : Z ⟶ X) ⦃i j : ι⦄ (gi : Z ⟶ Xi i) (gj : Z ⟶ Xi j)
      (hi : gi ≫ c i = k) (hj : gj ≫ c j = k),
      canStep gi (c i) k hi (ψ i) = canStep gj (c j) k hj (ψ j)) :
    ∃ φ : A ⟶ A', ∀ i, (Scheme.Modules.pullback (c i)).map φ = ψ i := by
  exact Stacks.Picard.exists_map_eq_of_pullHom_eq c
    (Stacks.Picard.bijective_toDescentData_map_of_fpqc c hc A A' hA hA') ψ
    (fun Z k i j gi gj hi hj => by
      rw [Stacks.AlgebraicGeometry.modulePullbackPseudofunctor_pullHom_eq_canStep,
        Stacks.AlgebraicGeometry.modulePullbackPseudofunctor_pullHom_eq_canStep]
      exact h k gi gj hi hj)

end SchemeGluing

/-! ### Morphisms of polarized families along a covering of total spaces -/

namespace PolarizedFamily

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}}

/-- The polarization of a polarized family is quasi-coherent, being invertible. -/
theorem _root_.Stacks.AlgebraicGeometry.PolarizedFamily.isQuasicoherent_lineBundle (x : Stacks.AlgebraicGeometry.PolarizedFamily B) : x.lineBundle.IsQuasicoherent :=
  Stacks.Picard.isQuasicoherent_of_isInvertible x.lineBundle
    ((Stacks.InvertiblePullback.stacksIsInvertible_iff_algebraicGeometryIsInvertible _ _ _).mpr
      x.invertible)

/-- If the base maps of a family of morphisms into a polarized family form an fppf covering, so
do their maps of total spaces: the squares are cartesian, and flatness, local finite
presentation and surjectivity are stable under base change. -/
theorem _root_.Stacks.AlgebraicGeometry.PolarizedFamily.ofArrows_totalMap_mem_fppfPrecoverage {ι : Type*} {a : Stacks.AlgebraicGeometry.PolarizedFamily B}
    {a' : ι → Stacks.AlgebraicGeometry.PolarizedFamily B} (c : ∀ i, a' i ⟶ a)
    (hc : Presieve.ofArrows (fun i => B.inclusion.obj (a' i).base)
      (fun i => B.inclusion.map (c i).baseMap) ∈
        Scheme.fppfPrecoverage.{u} (B.inclusion.obj a.base)) :
    Presieve.ofArrows (fun i => (a' i).total) (fun i => (c i).totalMap) ∈
      Scheme.fppfPrecoverage.{u} a.total := by
  rw [Scheme.fppfPrecoverage, Scheme.ofArrows_mem_precoverage_iff] at hc ⊢
  obtain ⟨hsurj, hprop⟩ := hc
  refine ⟨fun z => ?_, fun i => ⟨MorphismProperty.of_isPullback (c i).cartesian.flip (hprop i).1,
    MorphismProperty.of_isPullback (c i).cartesian.flip (hprop i).2⟩⟩
  obtain ⟨i, s, hs⟩ := hsurj (a.toBase z)
  obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := a.toBase) (g := B.inclusion.map (c i).baseMap) z s hs.symm
  refine ⟨i, (c i).cartesian.isoPullback.inv w, ?_⟩
  rwa [← Scheme.Hom.comp_apply, (c i).cartesian.isoPullback_inv_fst]

/-- **Morphisms of polarized families are determined by their composites with a covering.** Two
morphisms with the same base map agree as soon as their composites with a family of morphisms
whose maps of total spaces form an fpqc covering agree: the maps of total spaces agree because
fpqc coverings are epimorphic, and the comparisons of polarizations by fpqc descent of morphisms
of quasi-coherent modules. -/
theorem _root_.Stacks.AlgebraicGeometry.PolarizedFamily.Hom.ext_of_comp_eq_of_mem_fpqcPrecoverage {ι : Type*} {a b : Stacks.AlgebraicGeometry.PolarizedFamily B}
    {a' : ι → Stacks.AlgebraicGeometry.PolarizedFamily B} (c : ∀ i, a' i ⟶ a)
    (hc : Presieve.ofArrows (fun i => (a' i).total) (fun i => (c i).totalMap) ∈
      Scheme.fpqcPrecoverage.{u} a.total)
    {φ ψ : a ⟶ b} (hbase : φ.baseMap = ψ.baseMap) (h : ∀ i, c i ≫ φ = c i ≫ ψ) : φ = ψ := by
  have htot : φ.totalMap = ψ.totalMap :=
    Stacks.AlgebraicGeometry.hom_ext_of_mem_fpqcPrecoverage _ hc fun i => by
      simpa only [Stacks.AlgebraicGeometry.PolarizedFamily.comp_totalMap] using congrArg Stacks.AlgebraicGeometry.PolarizedFamily.Hom.totalMap (h i)
  obtain ⟨φb, φt, φc, φl⟩ := φ
  obtain ⟨ψb, ψt, ψc, ψl⟩ := ψ
  change φb = ψb at hbase
  change φt = ψt at htot
  subst hbase htot
  have hqc1 := Stacks.Modules.isQuasicoherent_pullback φt b.lineBundle
    b.isQuasicoherent_lineBundle
  have hqc2 := a.isQuasicoherent_lineBundle
  have key : φl.hom = ψl.hom :=
    Stacks.Descent.hom_ext_of_pullback_map_eq_fpqc (fun i => (c i).totalMap) hc fun i => by
      have e1 := Stacks.AlgebraicGeometry.PolarizedFamily.Hom.lineBundleIso_hom_comp_of_comp_eq (c i) ⟨φb, φt, φc, φl⟩
        (c i ≫ ⟨φb, φt, φc, φl⟩) (Stacks.AlgebraicGeometry.PolarizedFamily.comp_totalMap _ _).symm rfl
      have e2 := Stacks.AlgebraicGeometry.PolarizedFamily.Hom.lineBundleIso_hom_comp_of_comp_eq (c i) ⟨φb, φt, ψc, ψl⟩
        (c i ≫ ⟨φb, φt, φc, φl⟩) (Stacks.AlgebraicGeometry.PolarizedFamily.comp_totalMap _ _).symm (h i).symm
      exact (cancel_mono (c i).lineBundleIso.hom).1 (e1.trans e2.symm)
  exact Stacks.AlgebraicGeometry.PolarizedFamily.Hom.ext rfl rfl (heq_of_eq (Iso.ext key))

/-- The comparison of polarizations which a morphism `a ⟶ b` with map of total spaces `M` must
restrict to along `c : a' ⟶ a` for its composite with `c` to be `φ : a' ⟶ b`: the canonical
identification of `c^* M^* L_b` with `φ^* L_b`, followed by the comparison of `φ` and by the
inverse of the comparison of `c`. -/
def _root_.Stacks.AlgebraicGeometry.PolarizedFamily.lineBundleComparison {a a' b : Stacks.AlgebraicGeometry.PolarizedFamily B} (c : a' ⟶ a) (φ : a' ⟶ b)
    (M : a.total ⟶ b.total) (h : c.totalMap ≫ M = φ.totalMap) :
    (Scheme.Modules.pullback c.totalMap).obj ((Scheme.Modules.pullback M).obj b.lineBundle) ⟶
      (Scheme.Modules.pullback c.totalMap).obj a.lineBundle :=
  canHom c.totalMap M φ.totalMap h b.lineBundle ≫ φ.lineBundleIso.hom ≫ c.lineBundleIso.inv

/-- The comparison `AlgebraicGeometry.PolarizedFamily.lineBundleComparison` is an
isomorphism. -/
instance _root_.Stacks.AlgebraicGeometry.PolarizedFamily.isIso_lineBundleComparison {a a' b : Stacks.AlgebraicGeometry.PolarizedFamily B} (c : a' ⟶ a) (φ : a' ⟶ b)
    (M : a.total ⟶ b.total) (h : c.totalMap ≫ M = φ.totalMap) :
    IsIso (Stacks.AlgebraicGeometry.PolarizedFamily.lineBundleComparison c φ M h) := by
  rw [Stacks.AlgebraicGeometry.PolarizedFamily.lineBundleComparison]; infer_instance

/-- **The comparison of polarizations is compatible with composition**: carrying the comparison
along `c` further along `d` gives the comparison along `d ≫ c` for the composite `d ≫ φ`. This is
the cocycle of the canonical identifications of iterated pullbacks. -/
theorem _root_.Stacks.AlgebraicGeometry.PolarizedFamily.canStep_lineBundleComparison {a'' a' a b : Stacks.AlgebraicGeometry.PolarizedFamily B} (d : a'' ⟶ a')
    (c : a' ⟶ a) (φ : a' ⟶ b) (M : a.total ⟶ b.total) (h : c.totalMap ≫ M = φ.totalMap) :
    canStep d.totalMap c.totalMap (d ≫ c).totalMap (Stacks.AlgebraicGeometry.PolarizedFamily.comp_totalMap d c).symm
        (Stacks.AlgebraicGeometry.PolarizedFamily.lineBundleComparison c φ M h) =
      Stacks.AlgebraicGeometry.PolarizedFamily.lineBundleComparison (d ≫ c) (d ≫ φ) M
        (by rw [Stacks.AlgebraicGeometry.PolarizedFamily.comp_totalMap, Stacks.AlgebraicGeometry.PolarizedFamily.comp_totalMap, Category.assoc, h]) := by
  symm
  refine eq_canStep_of_canHom_comp _ _ _ _ _ _ ?_
  have hφ : canHom d.totalMap φ.totalMap (d ≫ φ).totalMap (Stacks.AlgebraicGeometry.PolarizedFamily.comp_totalMap d φ).symm b.lineBundle ≫
      (d ≫ φ).lineBundleIso.hom =
        (Scheme.Modules.pullback d.totalMap).map φ.lineBundleIso.hom ≫ d.lineBundleIso.hom :=
    (Stacks.AlgebraicGeometry.PolarizedFamily.Hom.lineBundleIso_hom_comp_of_comp_eq d φ (d ≫ φ) (Stacks.AlgebraicGeometry.PolarizedFamily.comp_totalMap d φ).symm rfl).symm
  have hc : (d ≫ c).lineBundleIso.inv = d.lineBundleIso.inv ≫
      (Scheme.Modules.pullback d.totalMap).map c.lineBundleIso.inv ≫
        canHom d.totalMap c.totalMap (d ≫ c).totalMap (Stacks.AlgebraicGeometry.PolarizedFamily.comp_totalMap d c).symm a.lineBundle := by
    refine Iso.inv_ext ?_
    have e := Stacks.AlgebraicGeometry.PolarizedFamily.Hom.lineBundleIso_hom_comp_of_comp_eq d c (d ≫ c) (Stacks.AlgebraicGeometry.PolarizedFamily.comp_totalMap d c).symm rfl
    rw [← Iso.cancel_iso_hom_left (canIso d.totalMap c.totalMap (d ≫ c).totalMap
      (Stacks.AlgebraicGeometry.PolarizedFamily.comp_totalMap d c).symm a.lineBundle), canIso_hom, ← Category.assoc, ← e,
      Category.comp_id]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
  rw [Stacks.AlgebraicGeometry.PolarizedFamily.lineBundleComparison, Stacks.AlgebraicGeometry.PolarizedFamily.lineBundleComparison, hc,
    ← canHom_comp_assoc d.totalMap c.totalMap M (d ≫ c).totalMap φ.totalMap (d ≫ φ).totalMap
      (Stacks.AlgebraicGeometry.PolarizedFamily.comp_totalMap d c).symm h _ (Stacks.AlgebraicGeometry.PolarizedFamily.comp_totalMap d φ).symm, reassoc_of% hφ]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]

/-- **Morphisms of polarized families glue along a covering of total spaces.** Let `cᵢ : aᵢ ⟶ a`
be morphisms whose maps of total spaces form an fpqc covering and let `φᵢ : aᵢ ⟶ b`. Given a base
map `β₀` and a map of total spaces `M` forming a cartesian square, through which the base maps and
total maps of the `φᵢ` factor, and given that the comparisons of polarizations
`AlgebraicGeometry.PolarizedFamily.lineBundleComparison` agree on every scheme mapping
compatibly to two members, there is a morphism `a ⟶ b` with base map `β₀` and map of total spaces
`M` whose composites with the `cᵢ` are the `φᵢ`. -/
theorem _root_.Stacks.AlgebraicGeometry.PolarizedFamily.Hom.exists_comp_eq_of_mem_fpqcPrecoverage {ι : Type*} {a b : Stacks.AlgebraicGeometry.PolarizedFamily B}
    {a' : ι → Stacks.AlgebraicGeometry.PolarizedFamily B} (c : ∀ i, a' i ⟶ a)
    (hc : Presieve.ofArrows (fun i => (a' i).total) (fun i => (c i).totalMap) ∈
      Scheme.fpqcPrecoverage.{u} a.total)
    (φ : ∀ i, a' i ⟶ b) (β₀ : a.base ⟶ b.base)
    (hbase : ∀ i, (c i).baseMap ≫ β₀ = (φ i).baseMap) (M : a.total ⟶ b.total)
    (hM : ∀ i, (c i).totalMap ≫ M = (φ i).totalMap)
    (hcart : IsPullback M a.toBase b.toBase (B.inclusion.map β₀))
    (hmod : ∀ ⦃Z : Scheme.{u}⦄ (k : Z ⟶ a.total) ⦃i j : ι⦄ (gi : Z ⟶ (a' i).total)
      (gj : Z ⟶ (a' j).total) (hi : gi ≫ (c i).totalMap = k) (hj : gj ≫ (c j).totalMap = k),
      canStep gi (c i).totalMap k hi (Stacks.AlgebraicGeometry.PolarizedFamily.lineBundleComparison (c i) (φ i) M (hM i)) =
        canStep gj (c j).totalMap k hj (Stacks.AlgebraicGeometry.PolarizedFamily.lineBundleComparison (c j) (φ j) M (hM j))) :
    ∃ χ : a ⟶ b, χ.baseMap = β₀ ∧ χ.totalMap = M ∧ ∀ i, c i ≫ χ = φ i := by
  have hqc1 := Stacks.Modules.isQuasicoherent_pullback M b.lineBundle
    b.isQuasicoherent_lineBundle
  have hqc2 := a.isQuasicoherent_lineBundle
  obtain ⟨α, hα⟩ := Stacks.AlgebraicGeometry.Scheme.Modules.exists_map_eq_of_canStep_eq (fun i => (c i).totalMap) hc
    hqc1 hqc2 (fun i => Stacks.AlgebraicGeometry.PolarizedFamily.lineBundleComparison (c i) (φ i) M (hM i)) hmod
  obtain ⟨α', hα'⟩ := Stacks.AlgebraicGeometry.Scheme.Modules.exists_map_eq_of_canStep_eq (fun i => (c i).totalMap) hc
    hqc2 hqc1 (fun i => inv (Stacks.AlgebraicGeometry.PolarizedFamily.lineBundleComparison (c i) (φ i) M (hM i)))
    (fun Z k i j gi gj hi hj => by
      rw [Stacks.AlgebraicGeometry.ModuleLimits.canStep_inv,
        Stacks.AlgebraicGeometry.ModuleLimits.canStep_inv]
      exact IsIso.inv_eq_inv.mpr (hmod k gi gj hi hj))
  let e : (Scheme.Modules.pullback M).obj b.lineBundle ≅ a.lineBundle :=
    { hom := α
      inv := α'
      hom_inv_id := Stacks.Descent.hom_ext_of_pullback_map_eq_fpqc
        (fun i => (c i).totalMap) hc fun i => by
          rw [CategoryTheory.Functor.map_comp, hα i, hα' i, IsIso.hom_inv_id,
            CategoryTheory.Functor.map_id]
      inv_hom_id := Stacks.Descent.hom_ext_of_pullback_map_eq_fpqc
        (fun i => (c i).totalMap) hc fun i => by
          rw [CategoryTheory.Functor.map_comp, hα i, hα' i, IsIso.inv_hom_id,
            CategoryTheory.Functor.map_id] }
  refine ⟨⟨β₀, M, hcart, e⟩, rfl, rfl, fun i => ?_⟩
  refine Stacks.AlgebraicGeometry.PolarizedFamily.Hom.comp_eq_of_lineBundleIso_hom (c i) _ (φ i) (hbase i) (hM i) ?_
  change (Scheme.Modules.pullback (c i).totalMap).map α ≫ (c i).lineBundleIso.hom = _
  rw [hα i, Stacks.AlgebraicGeometry.PolarizedFamily.lineBundleComparison]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end PolarizedFamily

/-! ### `𝒫olarized` over the big fppf site of `U` -/

section Polarized

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {S : Scheme.{u}} (hS : B.Contains S)
  (hT : IsTerminal (B.obj hS))

/-- `𝒫olarized`, read over the big fppf site of a terminal base scheme, is a fibred category. -/
instance _root_.Stacks.AlgebraicGeometry.isFibered_polarizedSliceProjection : (Stacks.AlgebraicGeometry.polarizedSliceProjection B hS hT).IsFibered :=
  (Stacks.AlgebraicGeometry.polarizedProjection_isFiberedInGroupoids_unconditional.sliceAtTerminal hT).isFibered

/-- The structure functor of `AlgebraicGeometry.polarizedStackUnconditional` is a fibred
category. It is `AlgebraicGeometry.polarizedSliceProjection`, but only after unfolding the
semireducible `InducedBicategory`, so instance search needs this instance to see it. -/
instance _root_.Stacks.AlgebraicGeometry.instIsFiberedPolarizedStackUnconditional :
    (Stacks.AlgebraicGeometry.polarizedStackUnconditional B hS hT).val.p.IsFibered :=
  Stacks.AlgebraicGeometry.isFibered_polarizedSliceProjection B hS hT

/-- The base of an object of the fibre of `𝒫olarized` over `W` is the underlying scheme of
`W`. -/
theorem _root_.Stacks.AlgebraicGeometry.polarizedSliceProjection_fiber_base {W : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
    (a : (Stacks.AlgebraicGeometry.polarizedSliceProjection B hS hT).Fiber W) : a.val.base = W.left :=
  congrArg Comma.left a.property

/-- The base of the source of a morphism of polarized families lying over `h : W ⟶ W'` is the
underlying scheme of `W`. -/
theorem _root_.Stacks.AlgebraicGeometry.polarizedSliceProjection_base_eq_of_isHomLift_domain {W W' : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
    (h : W ⟶ W') {a b : Stacks.AlgebraicGeometry.PolarizedFamily B} (φ : a ⟶ b)
    [(Stacks.AlgebraicGeometry.polarizedSliceProjection B hS hT).IsHomLift h φ] : a.base = W.left :=
  congrArg Comma.left (IsHomLift.domain_eq (Stacks.AlgebraicGeometry.polarizedSliceProjection B hS hT) h φ)

/-- The base of the target of a morphism of polarized families lying over `h : W ⟶ W'` is the
underlying scheme of `W'`. -/
theorem _root_.Stacks.AlgebraicGeometry.polarizedSliceProjection_base_eq_of_isHomLift_codomain {W W' : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
    (h : W ⟶ W') {a b : Stacks.AlgebraicGeometry.PolarizedFamily B} (φ : a ⟶ b)
    [(Stacks.AlgebraicGeometry.polarizedSliceProjection B hS hT).IsHomLift h φ] : b.base = W'.left :=
  congrArg Comma.left (IsHomLift.codomain_eq (Stacks.AlgebraicGeometry.polarizedSliceProjection B hS hT) h φ)

/-- The base map of a morphism of polarized families lying over `h` is the underlying morphism of
`h`, read through the identifications of the bases with the underlying schemes. -/
theorem _root_.Stacks.AlgebraicGeometry.polarizedSliceProjection_baseMap_eq {W W' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (h : W ⟶ W')
    {a b : Stacks.AlgebraicGeometry.PolarizedFamily B} (φ : a ⟶ b) [(Stacks.AlgebraicGeometry.polarizedSliceProjection B hS hT).IsHomLift h φ] :
    φ.baseMap = eqToHom (Stacks.AlgebraicGeometry.polarizedSliceProjection_base_eq_of_isHomLift_domain B hS hT h φ) ≫
      h.left ≫
        eqToHom (Stacks.AlgebraicGeometry.polarizedSliceProjection_base_eq_of_isHomLift_codomain B hS hT h φ).symm := by
  have e := congrArg CommaMorphism.left
    (IsHomLift.fac' (Stacks.AlgebraicGeometry.polarizedSliceProjection B hS hT) h φ)
  change φ.baseMap = _ at e
  simp only [Over.comp_left, Over.eqToHom_left] at e
  exact e

/-- `AlgebraicGeometry.polarizedSliceProjection_baseMap_eq`, read in the category of all
schemes. -/
theorem _root_.Stacks.AlgebraicGeometry.polarizedSliceProjection_inclusion_map_baseMap_eq {W W' : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
    (h : W ⟶ W') {a b : Stacks.AlgebraicGeometry.PolarizedFamily B} (φ : a ⟶ b)
    [(Stacks.AlgebraicGeometry.polarizedSliceProjection B hS hT).IsHomLift h φ] :
    B.inclusion.map φ.baseMap =
      eqToHom (congrArg B.inclusion.obj
        (Stacks.AlgebraicGeometry.polarizedSliceProjection_base_eq_of_isHomLift_domain B hS hT h φ)) ≫
        B.inclusion.map h.left ≫ eqToHom (congrArg B.inclusion.obj
          (Stacks.AlgebraicGeometry.polarizedSliceProjection_base_eq_of_isHomLift_codomain B hS hT h φ)).symm := by
  rw [Stacks.AlgebraicGeometry.polarizedSliceProjection_baseMap_eq B hS hT h φ, Functor.map_comp, Functor.map_comp,
    eqToHom_map, eqToHom_map]

variable (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS)

/-- The chosen pullback of an object `x` of the fibre of `𝒫olarized` over `U` to an object `V` of
the big fppf site of `U`. -/
abbrev _root_.Stacks.AlgebraicGeometry.polarizedRestriction (x : (Stacks.AlgebraicGeometry.polarizedSliceProjection B hS hT).Fiber U)
    (V : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property) :
    (Stacks.AlgebraicGeometry.polarizedSliceProjection B hS hT).Fiber ((Over.iteratedSliceBackward U).obj V).left :=
  Stacks.CategoryTheory.Functor.pullbackFiber (Stacks.AlgebraicGeometry.polarizedSliceProjection B hS hT) x
    ((Over.iteratedSliceBackward U).obj V).hom

/-- The restriction map between chosen pullbacks of `x` along a morphism `f : V' ⟶ V` of the big
fppf site of `U`. -/
abbrev _root_.Stacks.AlgebraicGeometry.polarizedRestrictionMap (x : (Stacks.AlgebraicGeometry.polarizedSliceProjection B hS hT).Fiber U)
    {V V' : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property} (f : V' ⟶ V) :
    (Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U x V').val ⟶ (Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U x V).val :=
  Stacks.CategoryTheory.Functor.pullbackFiberMap (Stacks.AlgebraicGeometry.polarizedSliceProjection B hS hT) x
    ((Over.iteratedSliceBackward U).map f)

/-- The presheaf `Mor(x, y)` of Stacks 02ZB of two objects of the fibre of `𝒫olarized` over
`U`, read on the big fppf site of `U`. -/
abbrev _root_.Stacks.AlgebraicGeometry.polarizedMorPresheaf (x y : (Stacks.AlgebraicGeometry.polarizedSliceProjection B hS hT).Fiber U) :
    (Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)ᵒᵖ ⥤ Type u :=
  (Over.iteratedSliceBackward U).op ⋙ (Stacks.CategoryTheory.Functor.morPresheaf (Stacks.AlgebraicGeometry.polarizedSliceProjection B hS hT) x y)

variable {B hS hT U}

/-- **The restriction maps of `Mor(x, y)`.** The restriction of a section `m` along `f` is the
unique morphism `n` of the fibre for which restricting `x` and then applying `m` agrees with
applying `n` and then restricting `y`. -/
theorem _root_.Stacks.AlgebraicGeometry.polarizedMorPresheaf_map_eq_iff {x y : (Stacks.AlgebraicGeometry.polarizedSliceProjection B hS hT).Fiber U}
    {V V' : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property} (f : V' ⟶ V)
    (m : Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U x V ⟶ Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U y V)
    (n : Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U x V' ⟶ Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U y V') :
    (Stacks.AlgebraicGeometry.polarizedMorPresheaf B hS hT U x y).map f.op m = n ↔
      n.val ≫ Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U y f =
        Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U x f ≫ m.val := by
  constructor
  · rintro rfl
    exact Stacks.CategoryTheory.Functor.fiberInclusion_map_morRestrict_comp_pullbackFiberMap _ x y
      ((Over.iteratedSliceBackward U).map f) m
  · intro hn
    symm
    refine Stacks.CategoryTheory.Functor.morRestrict_uniq _ x y ((Over.iteratedSliceBackward U).map f) m n ?_
    change n.val ≫ _ = _ ≫ m.val ≫ _
    rw [← Stacks.CategoryTheory.Functor.pullbackFiberMap_fac _ y ((Over.iteratedSliceBackward U).map f),
      ← Category.assoc, hn, Category.assoc]

/-- The restriction maps of the chosen pullbacks of `x` along the two sides of a commutative
square of the big fppf site of `U` agree. -/
theorem _root_.Stacks.AlgebraicGeometry.polarizedRestrictionMap_comp_eq (x : (Stacks.AlgebraicGeometry.polarizedSliceProjection B hS hT).Fiber U)
    {W V₁ V₂ V : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property} {a : W ⟶ V₁} {b : W ⟶ V₂}
    {f₁ : V₁ ⟶ V} {f₂ : V₂ ⟶ V} (h : a ≫ f₁ = b ≫ f₂) :
    Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U x a ≫ Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U x f₁ =
      Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U x b ≫ Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U x f₂ := by
  rw [Stacks.CategoryTheory.Functor.pullbackFiberMap_comp, Stacks.CategoryTheory.Functor.pullbackFiberMap_comp, ← Functor.map_comp,
    ← Functor.map_comp, h]

/-- Two sections of `Mor(x, y)` with the same restriction to `W` become equal morphisms of
polarized families once restricted to `W` and pushed to a common target `V`. -/
theorem _root_.Stacks.AlgebraicGeometry.polarizedRestrictionMap_comp_of_compatible
    {x y : (Stacks.AlgebraicGeometry.polarizedSliceProjection B hS hT).Fiber U}
    {W V₁ V₂ V : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property} {a : W ⟶ V₁} {b : W ⟶ V₂}
    {f₁ : V₁ ⟶ V} {f₂ : V₂ ⟶ V} (h : a ≫ f₁ = b ≫ f₂)
    (m₁ : Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U x V₁ ⟶ Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U y V₁)
    (m₂ : Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U x V₂ ⟶ Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U y V₂)
    (hm : (Stacks.AlgebraicGeometry.polarizedMorPresheaf B hS hT U x y).map a.op m₁ =
      (Stacks.AlgebraicGeometry.polarizedMorPresheaf B hS hT U x y).map b.op m₂) :
    Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U x a ≫ m₁.val ≫ Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U y f₁ =
      Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U x b ≫ m₂.val ≫ Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U y f₂ := by
  have h₁ := (Stacks.AlgebraicGeometry.polarizedMorPresheaf_map_eq_iff a m₁ _).1 rfl
  have h₂ := (Stacks.AlgebraicGeometry.polarizedMorPresheaf_map_eq_iff b m₂ _).1 hm.symm
  rw [← Category.assoc, ← h₁, Category.assoc, Stacks.AlgebraicGeometry.polarizedRestrictionMap_comp_eq y h,
    ← Category.assoc, h₂, Category.assoc]

/-- `AlgebraicGeometry.polarizedSliceProjection_inclusion_map_baseMap_eq` for a restriction map of
the chosen pullbacks of `x`. -/
private theorem _root_.Stacks.AlgebraicGeometry.polarizedRestrictionMap_inclusion_map_baseMap_eq
    (x : (Stacks.AlgebraicGeometry.polarizedSliceProjection B hS hT).Fiber U)
    {V V' : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property} (f : V' ⟶ V) :
    B.inclusion.map (Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U x f).baseMap =
      eqToHom (congrArg B.inclusion.obj
        (Stacks.AlgebraicGeometry.polarizedSliceProjection_base_eq_of_isHomLift_domain B hS hT
          ((Over.iteratedSliceBackward U).map f).left (Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U x f))) ≫
        B.inclusion.map ((Over.iteratedSliceBackward U).map f).left.left ≫
        eqToHom (congrArg B.inclusion.obj
          (Stacks.AlgebraicGeometry.polarizedSliceProjection_base_eq_of_isHomLift_codomain B hS hT
            ((Over.iteratedSliceBackward U).map f).left
            (Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U x f))).symm :=
  Stacks.AlgebraicGeometry.polarizedSliceProjection_inclusion_map_baseMap_eq B hS hT _ _

/-- The base maps of the restriction maps of `x` along an fppf covering family of the big fppf
site of `U` form an fppf covering family of schemes. -/
theorem _root_.Stacks.AlgebraicGeometry.ofArrows_polarizedRestrictionMap_baseMap_mem_fppfPrecoverage
    (x : (Stacks.AlgebraicGeometry.polarizedSliceProjection B hS hT).Fiber U)
    {ι : Type*} {V₀ : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property}
    {V : ι → Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property} (f : ∀ i, V i ⟶ V₀)
    (hf : Presieve.ofArrows (fun i => B.inclusion.obj (V i).left)
      (fun i => B.inclusion.map (f i).left) ∈
        Scheme.fppfPrecoverage.{u} (B.inclusion.obj V₀.left)) :
    Presieve.ofArrows (fun i => B.inclusion.obj (Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U x (V i)).val.base)
      (fun i => B.inclusion.map (Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U x (f i)).baseMap) ∈
        Scheme.fppfPrecoverage.{u}
          (B.inclusion.obj (Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U x V₀).val.base) := by
  rw [funext fun i => Stacks.AlgebraicGeometry.polarizedRestrictionMap_inclusion_map_baseMap_eq x (f i)]
  exact Stacks.CategoryTheory.Presieve.ofArrows_eqToHom_mem _
    (congrArg B.inclusion.obj (Stacks.AlgebraicGeometry.polarizedSliceProjection_fiber_base B hS hT
      (Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U x V₀))).symm
    (fun i => congrArg B.inclusion.obj
      (Stacks.AlgebraicGeometry.polarizedSliceProjection_fiber_base B hS hT (Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U x (V i)))) hf

/-- **The total spaces of the restrictions of `x` along an fppf covering family of the big fppf
site of `U` form an fpqc covering of the total space of the restriction to the target.** -/
theorem _root_.Stacks.AlgebraicGeometry.ofArrows_polarizedRestrictionMap_totalMap_mem_fpqcPrecoverage
    (x : (Stacks.AlgebraicGeometry.polarizedSliceProjection B hS hT).Fiber U)
    {ι : Type*} {V₀ : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property}
    {V : ι → Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property} (f : ∀ i, V i ⟶ V₀)
    (hf : Presieve.ofArrows (fun i => B.inclusion.obj (V i).left)
      (fun i => B.inclusion.map (f i).left) ∈
        Scheme.fppfPrecoverage.{u} (B.inclusion.obj V₀.left)) :
    Presieve.ofArrows (fun i => (Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U x (V i)).val.total)
      (fun i => (Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U x (f i)).totalMap) ∈
        Scheme.fpqcPrecoverage.{u} (Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U x V₀).val.total :=
  Scheme.fppfPrecoverage_le_fpqcPrecoverage _
    (Stacks.AlgebraicGeometry.PolarizedFamily.ofArrows_totalMap_mem_fppfPrecoverage _
      (Stacks.AlgebraicGeometry.ofArrows_polarizedRestrictionMap_baseMap_mem_fppfPrecoverage x f hf))

/-- **A scheme mapping compatibly to the total spaces of two restrictions of `x` lifts to the
total space of the restriction to the fibre product.** This is what reduces compatibility of
maps out of total spaces on arbitrary schemes to compatibility over objects of the site: the
square of bases of the restrictions is a pullback because the fibre product of the site is one
of schemes, and the squares of total spaces over it are cartesian. -/
theorem _root_.Stacks.AlgebraicGeometry.exists_lift_polarizedRestriction (x : (Stacks.AlgebraicGeometry.polarizedSliceProjection B hS hT).Fiber U)
    {V₁ V₂ V : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property} (f₁ : V₁ ⟶ V) (f₂ : V₂ ⟶ V)
    [HasPullback f₁ f₂] {Z : Scheme.{u}}
    (g₁ : Z ⟶ (Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U x V₁).val.total)
    (g₂ : Z ⟶ (Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U x V₂).val.total)
    (h : g₁ ≫ (Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U x f₁).totalMap =
      g₂ ≫ (Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U x f₂).totalMap) :
    ∃ z : Z ⟶ (Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U x (pullback f₁ f₂)).val.total,
      z ≫ (Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U x (pullback.fst f₁ f₂)).totalMap = g₁ ∧
        z ≫ (Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U x (pullback.snd f₁ f₂)).totalMap = g₂ := by
  have := Stacks.AlgebraicGeometry.preservesPullbacks_bigFppfOverToScheme B U.left.obj U.left.property
  have hpbS := (IsPullback.of_hasPullback f₁ f₂).map
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property)
  have hbase : IsPullback
      (B.inclusion.map (Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U x (pullback.fst f₁ f₂)).baseMap)
      (B.inclusion.map (Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U x (pullback.snd f₁ f₂)).baseMap)
      (B.inclusion.map (Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U x f₁).baseMap)
      (B.inclusion.map (Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U x f₂).baseMap) := by
    rw [Stacks.AlgebraicGeometry.polarizedRestrictionMap_inclusion_map_baseMap_eq x (pullback.fst f₁ f₂),
      Stacks.AlgebraicGeometry.polarizedRestrictionMap_inclusion_map_baseMap_eq x (pullback.snd f₁ f₂),
      Stacks.AlgebraicGeometry.polarizedRestrictionMap_inclusion_map_baseMap_eq x f₁,
      Stacks.AlgebraicGeometry.polarizedRestrictionMap_inclusion_map_baseMap_eq x f₂]
    exact (Stacks.CategoryTheory.IsPullback.eqToHom_conj hpbS _ _ _ _)
  set c₁ := Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U x f₁
  set c₂ := Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U x f₂
  set ca := Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U x (pullback.fst f₁ f₂)
  set cb := Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U x (pullback.snd f₁ f₂)
  have hw : (g₁ ≫ (Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U x V₁).val.toBase) ≫
      B.inclusion.map c₁.baseMap =
      (g₂ ≫ (Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U x V₂).val.toBase) ≫ B.inclusion.map c₂.baseMap := by
    rw [Category.assoc, Category.assoc, ← c₁.cartesian.w, ← c₂.cartesian.w,
      ← Category.assoc, h, Category.assoc]
  let ζ := hbase.lift _ _ hw
  let z := ca.cartesian.lift g₁ ζ (hbase.lift_fst _ _ hw).symm
  have hz₁ : z ≫ ca.totalMap = g₁ := ca.cartesian.lift_fst _ _ _
  have hz₀ : z ≫ (Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U x (pullback f₁ f₂)).val.toBase = ζ :=
    ca.cartesian.lift_snd _ _ _
  have hcomm : ca ≫ c₁ = cb ≫ c₂ := Stacks.AlgebraicGeometry.polarizedRestrictionMap_comp_eq x pullback.condition
  refine ⟨z, hz₁, c₂.cartesian.hom_ext ?_ ?_⟩
  · rw [Category.assoc, ← Stacks.AlgebraicGeometry.PolarizedFamily.comp_totalMap, ← hcomm,
      Stacks.AlgebraicGeometry.PolarizedFamily.comp_totalMap, ← Category.assoc, hz₁, h]
  · rw [Category.assoc, cb.cartesian.w, ← Category.assoc, hz₀, hbase.lift_snd]

/-- **The maps of total spaces of a compatible family of `Mor(x, y)` are compatible on every
scheme.** Composed with the restriction maps of `y`, they agree on every scheme mapping
compatibly to two members of the covering. -/
theorem _root_.Stacks.AlgebraicGeometry.polarizedRestriction_totalMap_comp_eq_of_compatible
    {x y : (Stacks.AlgebraicGeometry.polarizedSliceProjection B hS hT).Fiber U}
    {ι : Type*} {V₀ : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property}
    {V : ι → Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property} (f : ∀ i, V i ⟶ V₀)
    (m : ∀ i, Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U x (V i) ⟶ Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U y (V i))
    (hm : Presieve.Arrows.Compatible (Stacks.AlgebraicGeometry.polarizedMorPresheaf B hS hT U x y) f m) (i j : ι)
    {Z : Scheme.{u}} (g₁ : Z ⟶ (Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U x (V i)).val.total)
    (g₂ : Z ⟶ (Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U x (V j)).val.total)
    (h : g₁ ≫ (Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U x (f i)).totalMap =
      g₂ ≫ (Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U x (f j)).totalMap) :
    g₁ ≫ ((m i).val ≫ Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U y (f i)).totalMap =
      g₂ ≫ ((m j).val ≫ Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U y (f j)).totalMap := by
  have := Stacks.AlgebraicGeometry.hasPullbacks_bigFppfOver B U.left.obj U.left.property
  obtain ⟨z, rfl, rfl⟩ := Stacks.AlgebraicGeometry.exists_lift_polarizedRestriction x (f i) (f j) g₁ g₂ h
  have hc := Stacks.AlgebraicGeometry.polarizedRestrictionMap_comp_of_compatible pullback.condition (m i) (m j)
    (hm i j _ (pullback.fst (f i) (f j)) (pullback.snd (f i) (f j)) pullback.condition)
  rw [Category.assoc, Category.assoc, ← Stacks.AlgebraicGeometry.PolarizedFamily.comp_totalMap,
    ← Stacks.AlgebraicGeometry.PolarizedFamily.comp_totalMap, hc]

/-- **The comparisons of polarizations of a compatible family of `Mor(x, y)` are compatible on
every scheme**, in the form
`AlgebraicGeometry.PolarizedFamily.Hom.exists_comp_eq_of_mem_fpqcPrecoverage` consumes. -/
theorem _root_.Stacks.AlgebraicGeometry.polarizedRestriction_canStep_lineBundleComparison_eq_of_compatible
    {x y : (Stacks.AlgebraicGeometry.polarizedSliceProjection B hS hT).Fiber U}
    {ι : Type*} {V₀ : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property}
    {V : ι → Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property} (f : ∀ i, V i ⟶ V₀)
    (m : ∀ i, Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U x (V i) ⟶ Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U y (V i))
    (hm : Presieve.Arrows.Compatible (Stacks.AlgebraicGeometry.polarizedMorPresheaf B hS hT U x y) f m)
    (M : (Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U x V₀).val.total ⟶
      (Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U y V₀).val.total)
    (hM : ∀ i, (Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U x (f i)).totalMap ≫ M =
      ((m i).val ≫ Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U y (f i)).totalMap)
    {Z : Scheme.{u}} (k : Z ⟶ (Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U x V₀).val.total) (i j : ι)
    (g₁ : Z ⟶ (Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U x (V i)).val.total)
    (g₂ : Z ⟶ (Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U x (V j)).val.total)
    (h₁ : g₁ ≫ (Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U x (f i)).totalMap = k)
    (h₂ : g₂ ≫ (Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U x (f j)).totalMap = k) :
    canStep g₁ (Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U x (f i)).totalMap k h₁
        (Stacks.AlgebraicGeometry.PolarizedFamily.lineBundleComparison (Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U x (f i))
          ((m i).val ≫ Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U y (f i)) M (hM i)) =
      canStep g₂ (Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U x (f j)).totalMap k h₂
        (Stacks.AlgebraicGeometry.PolarizedFamily.lineBundleComparison (Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U x (f j))
          ((m j).val ≫ Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U y (f j)) M (hM j)) := by
  have := Stacks.AlgebraicGeometry.hasPullbacks_bigFppfOver B U.left.obj U.left.property
  obtain ⟨z, rfl, rfl⟩ :=
    Stacks.AlgebraicGeometry.exists_lift_polarizedRestriction x (f i) (f j) g₁ g₂ (h₁.trans h₂.symm)
  have hc := Stacks.AlgebraicGeometry.polarizedRestrictionMap_comp_of_compatible pullback.condition (m i) (m j)
    (hm i j _ (pullback.fst (f i) (f j)) (pullback.snd (f i) (f j)) pullback.condition)
  have hcx := Stacks.AlgebraicGeometry.polarizedRestrictionMap_comp_eq x (pullback.condition (f := f i) (g := f j))
  rw [← canStep_canStep z
      (Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U x (pullback.fst (f i) (f j))).totalMap
      (Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U x (f i)).totalMap _
      (Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U x (pullback.fst (f i) (f j)) ≫
        Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U x (f i)).totalMap k rfl
      (Stacks.AlgebraicGeometry.PolarizedFamily.comp_totalMap _ _).symm
      (by rw [Stacks.AlgebraicGeometry.PolarizedFamily.comp_totalMap, ← Category.assoc]; exact h₁) h₁,
    ← canStep_canStep z
      (Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U x (pullback.snd (f i) (f j))).totalMap
      (Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U x (f j)).totalMap _
      (Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U x (pullback.snd (f i) (f j)) ≫
        Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U x (f j)).totalMap k rfl
      (Stacks.AlgebraicGeometry.PolarizedFamily.comp_totalMap _ _).symm
      (by rw [Stacks.AlgebraicGeometry.PolarizedFamily.comp_totalMap, ← Category.assoc]; exact h₂) h₂,
    Stacks.AlgebraicGeometry.PolarizedFamily.canStep_lineBundleComparison, Stacks.AlgebraicGeometry.PolarizedFamily.canStep_lineBundleComparison]
  have key : ∀ (c c' : (Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U x (pullback (f i) (f j))).val ⟶
      (Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U x V₀).val)
      (ψ ψ' : (Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U x (pullback (f i) (f j))).val ⟶
        (Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U y V₀).val), c = c' → ψ = ψ' →
      ∀ h₁ h₂ h₃ h₄, canStep z c.totalMap k h₁ (Stacks.AlgebraicGeometry.PolarizedFamily.lineBundleComparison c ψ M h₂) =
        canStep z c'.totalMap k h₃ (Stacks.AlgebraicGeometry.PolarizedFamily.lineBundleComparison c' ψ' M h₄) := by
    rintro c _ ψ _ rfl rfl _ _ _ _
    rfl
  exact key _ _ _ _ hcx hc _ _ _ _

/-- The base maps of a section of `Mor(x, y)` composed with a restriction map of `y` factor
through the identification of the bases of the restrictions of `x` and `y` to the target. -/
theorem _root_.Stacks.AlgebraicGeometry.polarizedRestrictionMap_baseMap_comp_eqToHom
    {x y : (Stacks.AlgebraicGeometry.polarizedSliceProjection B hS hT).Fiber U}
    {V V₀ : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property} (f : V ⟶ V₀)
    (m : Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U x V ⟶ Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U y V) :
    (Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U x f).baseMap ≫
        eqToHom ((Stacks.AlgebraicGeometry.polarizedSliceProjection_fiber_base B hS hT
          (Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U x V₀)).trans
          (Stacks.AlgebraicGeometry.polarizedSliceProjection_fiber_base B hS hT
            (Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U y V₀)).symm) =
      (m.val ≫ Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U y f).baseMap := by
  have := m.property
  rw [Stacks.AlgebraicGeometry.PolarizedFamily.comp_baseMap,
    Stacks.AlgebraicGeometry.polarizedSliceProjection_baseMap_eq B hS hT ((Over.iteratedSliceBackward U).map f).left
      (Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U x f),
    Stacks.AlgebraicGeometry.polarizedSliceProjection_baseMap_eq B hS hT ((Over.iteratedSliceBackward U).map f).left
      (Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U y f),
    Stacks.AlgebraicGeometry.polarizedSliceProjection_baseMap_eq B hS hT
      (𝟙 ((Over.iteratedSliceBackward U).obj V).left) m.val]
  exact Stacks.CategoryTheory.eqToHom_comp_comp_eqToHom_eq _ _ _ _ _ _ _ _

/-- A morphism of polarized families between two objects of the fibre over `W` lies over the
identity of `W` as soon as its base map is the identification of the two bases. -/
theorem _root_.Stacks.AlgebraicGeometry.polarizedSliceProjection_isHomLift_id_of_baseMap_eq {W : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
    (a b : (Stacks.AlgebraicGeometry.polarizedSliceProjection B hS hT).Fiber W) (χ : a.val ⟶ b.val)
    (hχ : χ.baseMap = eqToHom ((Stacks.AlgebraicGeometry.polarizedSliceProjection_fiber_base B hS hT a).trans
      (Stacks.AlgebraicGeometry.polarizedSliceProjection_fiber_base B hS hT b).symm)) :
    (Stacks.AlgebraicGeometry.polarizedSliceProjection B hS hT).IsHomLift (𝟙 W) χ := by
  refine IsHomLift.of_fac' _ _ _ a.property b.property ?_
  apply Over.OverMorphism.ext
  change χ.baseMap = _
  rw [hχ]
  simp only [Over.eqToHom_left, Category.id_comp, eqToHom_trans]
  rfl

/-- **The sheaf condition for `Mor(x, y)` along an fppf covering family.** For a family of the
big fppf site of `U` whose underlying morphisms of schemes form an fppf covering, `Mor(x, y)`
satisfies the sheaf condition. -/
theorem _root_.Stacks.AlgebraicGeometry.isSheafFor_polarizedMorPresheaf (x y : (Stacks.AlgebraicGeometry.polarizedSliceProjection B hS hT).Fiber U)
    {ι : Type*} {V₀ : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property}
    {V : ι → Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property} (f : ∀ i, V i ⟶ V₀)
    (hf : Presieve.ofArrows (fun i => B.inclusion.obj (V i).left)
      (fun i => B.inclusion.map (f i).left) ∈
        Scheme.fppfPrecoverage.{u} (B.inclusion.obj V₀.left)) :
    Presieve.IsSheafFor (Stacks.AlgebraicGeometry.polarizedMorPresheaf B hS hT U x y) (Presieve.ofArrows V f) := by
  have hp : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids (Stacks.AlgebraicGeometry.polarizedSliceProjection B hS hT)) :=
    Stacks.AlgebraicGeometry.polarizedProjection_isFiberedInGroupoids_unconditional.sliceAtTerminal hT
  have hgrp := fun W => hp.fiber_isGroupoid W
  rw [Presieve.isSheafFor_arrows_iff]
  intro m₀ hm
  let m : ∀ i, Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U x (V i) ⟶ Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U y (V i) :=
    m₀
  have hcx := Stacks.AlgebraicGeometry.ofArrows_polarizedRestrictionMap_totalMap_mem_fpqcPrecoverage x f hf
  have hcy := Stacks.AlgebraicGeometry.ofArrows_polarizedRestrictionMap_totalMap_mem_fpqcPrecoverage y f hf
  obtain ⟨M, hM, -⟩ := Stacks.AlgebraicGeometry.Scheme.existsUnique_comp_eq_of_mem_fpqcPrecoverage _ hcx
    (fun i => ((m i).val ≫ Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U y (f i)).totalMap)
    (fun i j Z g₁ g₂ h => Stacks.AlgebraicGeometry.polarizedRestriction_totalMap_comp_eq_of_compatible f m hm i j g₁ g₂ h)
  let m' : ∀ i, Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U y (V i) ⟶ Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U x (V i) :=
    fun i => inv (m i)
  have hinv : ∀ {W V' : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property} (g : W ⟶ V')
      (n : Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U x V' ⟶ Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U y V'),
      (Stacks.AlgebraicGeometry.polarizedMorPresheaf B hS hT U y x).map g.op (inv n) =
        inv ((Stacks.AlgebraicGeometry.polarizedMorPresheaf B hS hT U x y).map g.op n) := by
    intro W V' g n
    refine IsIso.eq_inv_of_inv_hom_id ?_
    change Stacks.CategoryTheory.Functor.morRestrict _ y x _ (inv n) ≫ Stacks.CategoryTheory.Functor.morRestrict _ x y _ n = 𝟙 _
    rw [← Stacks.CategoryTheory.Functor.morRestrict_comp_hom, IsIso.inv_hom_id, Stacks.CategoryTheory.Functor.morRestrict_id_hom]
  have hm' : Presieve.Arrows.Compatible (Stacks.AlgebraicGeometry.polarizedMorPresheaf B hS hT U y x) f m' := by
    intro i j Z g₁ g₂ h
    change (Stacks.AlgebraicGeometry.polarizedMorPresheaf B hS hT U y x).map g₁.op (inv (m i)) =
      (Stacks.AlgebraicGeometry.polarizedMorPresheaf B hS hT U y x).map g₂.op (inv (m j))
    rw [hinv, hinv]
    exact IsIso.inv_eq_inv.mpr (hm i j Z g₁ g₂ h)
  obtain ⟨N, hN, -⟩ := Stacks.AlgebraicGeometry.Scheme.existsUnique_comp_eq_of_mem_fpqcPrecoverage _ hcy
    (fun i => ((m' i).val ≫ Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U x (f i)).totalMap)
    (fun i j Z g₁ g₂ h =>
      Stacks.AlgebraicGeometry.polarizedRestriction_totalMap_comp_eq_of_compatible f m' hm' i j g₁ g₂ h)
  have hmi : ∀ i, (m i).val ≫ (m' i).val = 𝟙 _ := fun i =>
    congrArg Subtype.val (IsIso.hom_inv_id (m i))
  have hmi' : ∀ i, (m' i).val ≫ (m i).val = 𝟙 _ := fun i =>
    congrArg Subtype.val (IsIso.inv_hom_id (m i))
  have hMN : M ≫ N = 𝟙 _ := Stacks.AlgebraicGeometry.hom_ext_of_mem_fpqcPrecoverage _ hcx fun i => by
    rw [← Category.assoc, hM i, Stacks.AlgebraicGeometry.PolarizedFamily.comp_totalMap, Category.assoc, hN i,
      Stacks.AlgebraicGeometry.PolarizedFamily.comp_totalMap, ← Category.assoc, ← Stacks.AlgebraicGeometry.PolarizedFamily.comp_totalMap, hmi i,
      Stacks.AlgebraicGeometry.PolarizedFamily.id_totalMap, Category.id_comp, Category.comp_id]
  have hNM : N ≫ M = 𝟙 _ := Stacks.AlgebraicGeometry.hom_ext_of_mem_fpqcPrecoverage _ hcy fun i => by
    rw [← Category.assoc, hN i, Stacks.AlgebraicGeometry.PolarizedFamily.comp_totalMap, Category.assoc, hM i,
      Stacks.AlgebraicGeometry.PolarizedFamily.comp_totalMap, ← Category.assoc, ← Stacks.AlgebraicGeometry.PolarizedFamily.comp_totalMap, hmi' i,
      Stacks.AlgebraicGeometry.PolarizedFamily.id_totalMap, Category.id_comp, Category.comp_id]
  have : IsIso M := ⟨⟨N, hMN, hNM⟩⟩
  let β₀ : (Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U x V₀).val.base ⟶
      (Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U y V₀).val.base :=
    eqToHom ((Stacks.AlgebraicGeometry.polarizedSliceProjection_fiber_base B hS hT
      (Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U x V₀)).trans
      (Stacks.AlgebraicGeometry.polarizedSliceProjection_fiber_base B hS hT (Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U y V₀)).symm)
  have hbase : ∀ i, (Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U x (f i)).baseMap ≫ β₀ =
      ((m i).val ≫ Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U y (f i)).baseMap := fun i =>
    Stacks.AlgebraicGeometry.polarizedRestrictionMap_baseMap_comp_eqToHom (f i) (m i)
  have hcomm : M ≫ (Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U y V₀).val.toBase =
      (Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U x V₀).val.toBase ≫ B.inclusion.map β₀ :=
    Stacks.AlgebraicGeometry.hom_ext_of_mem_fpqcPrecoverage _ hcx fun i => by
      rw [← Category.assoc, hM i,
        ((m i).val ≫ Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U y (f i)).cartesian.w, ← hbase i,
        Functor.map_comp, ← Category.assoc,
        ← (Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U x (f i)).cartesian.w, Category.assoc]
  have hcart : IsPullback M (Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U x V₀).val.toBase
      (Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U y V₀).val.toBase (B.inclusion.map β₀) :=
    IsPullback.of_horiz_isIso ⟨hcomm⟩
  obtain ⟨χ, hχb, -, hχ⟩ := Stacks.AlgebraicGeometry.PolarizedFamily.Hom.exists_comp_eq_of_mem_fpqcPrecoverage
    (fun i => Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U x (f i)) hcx
    (fun i => (m i).val ≫ Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U y (f i)) β₀ hbase M hM hcart
    (fun Z k i j g₁ g₂ h₁ h₂ =>
      Stacks.AlgebraicGeometry.polarizedRestriction_canStep_lineBundleComparison_eq_of_compatible f m hm M hM k i j
        g₁ g₂ h₁ h₂)
  let t : Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U x V₀ ⟶ Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U y V₀ :=
    ⟨χ, Stacks.AlgebraicGeometry.polarizedSliceProjection_isHomLift_id_of_baseMap_eq _ _ χ hχb⟩
  refine ⟨t, fun i => (Stacks.AlgebraicGeometry.polarizedMorPresheaf_map_eq_iff (f i) t (m i)).2 (hχ i).symm,
    fun t' ht' => ?_⟩
  apply Functor.Fiber.hom_ext
  refine Stacks.AlgebraicGeometry.PolarizedFamily.Hom.ext_of_comp_eq_of_mem_fpqcPrecoverage _ hcx ?_ fun i => ?_
  · have : (Stacks.AlgebraicGeometry.polarizedSliceProjection B hS hT).IsHomLift
        (𝟙 ((Over.iteratedSliceBackward U).obj V₀).left) t'.val := t'.property
    change t'.val.baseMap = χ.baseMap
    rw [Stacks.AlgebraicGeometry.polarizedSliceProjection_baseMap_eq B hS hT
      (𝟙 ((Over.iteratedSliceBackward U).obj V₀).left) t'.val, hχb]
    simp only [Over.id_left, Category.id_comp, eqToHom_trans]
    rfl
  · change _ ≫ t'.val = _ ≫ χ
    rw [← (Stacks.AlgebraicGeometry.polarizedMorPresheaf_map_eq_iff (f i) t' (m i)).1 (ht' i), hχ i]

/-- **`Mor(x, y)` is an fppf sheaf on the big fppf site of `U`.** -/
theorem _root_.Stacks.AlgebraicGeometry.isSheaf_polarizedMorPresheaf (x y : (Stacks.AlgebraicGeometry.polarizedSliceProjection B hS hT).Fiber U) :
    Presheaf.IsSheaf (Stacks.AlgebraicGeometry.BigFppfOver.topology B U.left.obj U.left.property)
      (Stacks.AlgebraicGeometry.polarizedMorPresheaf B hS hT U x y) := by
  refine Stacks.AlgebraicGeometry.BigFppfOver.isSheaf_of_isSheafFor_isCovering B _ _ fun V₀ E hE => ?_
  have h : (E.map (Stacks.AlgebraicGeometry.BigFppfOver.forget B U.left.obj U.left.property)).presieve₀ ∈
      Scheme.fppfPrecoverage.comap B.inclusion V₀.left := B.isFppfCovering_of_isCovering hE
  rw [Precoverage.mem_comap_iff, ← PreZeroHypercover.presieve₀_map] at h
  exact Stacks.AlgebraicGeometry.isSheafFor_polarizedMorPresheaf x y E.f h

end Polarized

/-! ### The isomorphism presheaf -/

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {S : Scheme.{u}} (hS : B.Contains S)
  (hT : Limits.IsTerminal (B.obj hS))

/-- The isomorphism presheaf of two objects of the fibre of `𝒫olarized` over `U`, read on the
big fppf site of `U` (the presheaf of condition (2) of Stacks 045G). -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.polarizedIsomPresheaf (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (x y : (Stacks.AlgebraicGeometry.polarizedStackUnconditional B hS hT).val.p.Fiber U) :
    (Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)ᵒᵖ ⥤ Type u :=
  (Over.iteratedSliceBackward U).op ⋙ (Stacks.CategoryTheory.Functor.isomPresheaf (Stacks.AlgebraicGeometry.polarizedStackUnconditional B hS hT).val.p x y)

/-- **The isomorphism presheaf `Isom(x, y)` of two polarized families over `U` is an fppf
sheaf.** The fibres of `𝒫olarized` are groupoids, so `Isom(x, y)` is `Mor(x, y)`, which is a
sheaf by `AlgebraicGeometry.isSheaf_polarizedMorPresheaf`. -/
theorem _root_.Stacks.AlgebraicGeometry.isSheaf_polarizedIsomPresheaf (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (x y : (Stacks.AlgebraicGeometry.polarizedStackUnconditional B hS hT).val.p.Fiber U) :
    Presheaf.IsSheaf (Stacks.AlgebraicGeometry.BigFppfOver.topology B U.left.obj U.left.property)
      (Stacks.AlgebraicGeometry.polarizedIsomPresheaf B hS hT U x y) :=
  (Presheaf.isSheaf_of_iso_iff (Functor.isoWhiskerLeft (Over.iteratedSliceBackward U).op
    (Stacks.AlgebraicGeometry.Stack.isomPresheafIsoMorPresheaf (Stacks.AlgebraicGeometry.polarizedSliceProjection B hS hT)
      (Stacks.AlgebraicGeometry.polarizedProjection_isFiberedInGroupoids_unconditional.sliceAtTerminal hT) x y))).2
    (Stacks.AlgebraicGeometry.isSheaf_polarizedMorPresheaf x y)

/-- **The sections of `Isom(x, y)` over `V`** are the morphisms of the fibre of `𝒫olarized` over
`V` between the chosen pullbacks `AlgebraicGeometry.polarizedRestriction` of `x` and `y`; every
such morphism is invertible, the fibre being a groupoid. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.polarizedIsomPresheafObjEquiv (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (x y : (Stacks.AlgebraicGeometry.polarizedStackUnconditional B hS hT).val.p.Fiber U)
    (V : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property) :
    (Stacks.AlgebraicGeometry.polarizedIsomPresheaf B hS hT U x y).obj (op V) ≃
      (Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U x V ⟶ Stacks.AlgebraicGeometry.polarizedRestriction B hS hT U y V) :=
  ((Stacks.AlgebraicGeometry.Stack.isomPresheafIsoMorPresheaf (Stacks.AlgebraicGeometry.polarizedSliceProjection B hS hT)
    (Stacks.AlgebraicGeometry.polarizedProjection_isFiberedInGroupoids_unconditional.sliceAtTerminal hT) x y).app
      (op ((Over.iteratedSliceBackward U).obj V))).toEquiv

/-- `AlgebraicGeometry.polarizedIsomPresheafObjEquiv` forgets that a section is an
isomorphism. -/
theorem _root_.Stacks.AlgebraicGeometry.polarizedIsomPresheafObjEquiv_apply (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (x y : (Stacks.AlgebraicGeometry.polarizedStackUnconditional B hS hT).val.p.Fiber U)
    (V : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)
    (s : (Stacks.AlgebraicGeometry.polarizedIsomPresheaf B hS hT U x y).obj (op V)) :
    Stacks.AlgebraicGeometry.polarizedIsomPresheafObjEquiv B hS hT U x y V s = s.val :=
  rfl

/-- `AlgebraicGeometry.polarizedIsomPresheafObjEquiv` carries the restriction maps of `Isom(x, y)`
to those of `Mor(x, y)`. -/
theorem _root_.Stacks.AlgebraicGeometry.polarizedIsomPresheafObjEquiv_map (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (x y : (Stacks.AlgebraicGeometry.polarizedStackUnconditional B hS hT).val.p.Fiber U)
    {V V' : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property} (f : V' ⟶ V)
    (s : (Stacks.AlgebraicGeometry.polarizedIsomPresheaf B hS hT U x y).obj (op V)) :
    Stacks.AlgebraicGeometry.polarizedIsomPresheafObjEquiv B hS hT U x y V'
        ((Stacks.AlgebraicGeometry.polarizedIsomPresheaf B hS hT U x y).map f.op s) =
      (Stacks.AlgebraicGeometry.polarizedMorPresheaf B hS hT U x y).map f.op
        (Stacks.AlgebraicGeometry.polarizedIsomPresheafObjEquiv B hS hT U x y V s) :=
  rfl

/-- **The restriction maps of `Isom(x, y)`.** The restriction along `f : V' ⟶ V` of a section `s`
is the section `s'` for which restricting `x` along `f` and then applying `s` agrees with
applying `s'` and then restricting `y` along `f`, as morphisms of polarized families. -/
theorem _root_.Stacks.AlgebraicGeometry.polarizedIsomPresheaf_map_eq_iff (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (x y : (Stacks.AlgebraicGeometry.polarizedStackUnconditional B hS hT).val.p.Fiber U)
    {V V' : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property} (f : V' ⟶ V)
    (s : (Stacks.AlgebraicGeometry.polarizedIsomPresheaf B hS hT U x y).obj (op V))
    (s' : (Stacks.AlgebraicGeometry.polarizedIsomPresheaf B hS hT U x y).obj (op V')) :
    (Stacks.AlgebraicGeometry.polarizedIsomPresheaf B hS hT U x y).map f.op s = s' ↔
      (Stacks.AlgebraicGeometry.polarizedIsomPresheafObjEquiv B hS hT U x y V' s').val ≫
          Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U y f =
        Stacks.AlgebraicGeometry.polarizedRestrictionMap B hS hT U x f ≫
          (Stacks.AlgebraicGeometry.polarizedIsomPresheafObjEquiv B hS hT U x y V s).val := by
  rw [← (Stacks.AlgebraicGeometry.polarizedIsomPresheafObjEquiv B hS hT U x y V').injective.eq_iff,
    Stacks.AlgebraicGeometry.polarizedIsomPresheafObjEquiv_map]
  exact Stacks.AlgebraicGeometry.polarizedMorPresheaf_map_eq_iff f _ _

/-- **A morphism of the fibre of `𝒫olarized` over `W`** between `a` and `b` is a morphism of
polarized families `a ⟶ b` whose base map is the identification of the two bases with the
underlying scheme of `W`: a cartesian square over the identity together with a comparison of
polarizations. -/
def _root_.Stacks.AlgebraicGeometry.polarizedFiberHomEquiv {W : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
    (a b : (Stacks.AlgebraicGeometry.polarizedSliceProjection B hS hT).Fiber W) :
    (a ⟶ b) ≃ {χ : a.val ⟶ b.val // χ.baseMap =
      eqToHom ((Stacks.AlgebraicGeometry.polarizedSliceProjection_fiber_base B hS hT a).trans
        (Stacks.AlgebraicGeometry.polarizedSliceProjection_fiber_base B hS hT b).symm)} where
  toFun χ := ⟨χ.val, by
    have : (Stacks.AlgebraicGeometry.polarizedSliceProjection B hS hT).IsHomLift (𝟙 W) χ.val := χ.property
    rw [Stacks.AlgebraicGeometry.polarizedSliceProjection_baseMap_eq B hS hT (𝟙 W) χ.val]
    simp only [Over.id_left, Category.id_comp, eqToHom_trans]⟩
  invFun χ := ⟨χ.val, Stacks.AlgebraicGeometry.polarizedSliceProjection_isHomLift_id_of_baseMap_eq a b χ.val χ.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

end AlgebraicGeometry

end
