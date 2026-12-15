module

public import StacksFrontier.AlgebraicGeometry.FormalSpace.QuasiCompactQuasiSeparatedPresentation
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.ThickeningPushoutLegFiniteOrder
public import StacksFrontier.AlgebraicGeometry.Quot.ComplexesStackPushout
public import StacksFrontier.AlgebraicGeometry.Spaces.AffineHomTfae
public import StacksFrontier.AlgebraicGeometry.Spaces.Pushouts.ThickeningAffineSpacesGluing
public import StacksFrontier.AlgebraicGeometry.Spaces.Pushouts.ThickeningAffineUnconditional
public import StacksFrontier.AlgebraicGeometry.Spaces.SchemePointsAffineHom
public import StacksFrontier.Deformation.Artin.RimSchlessinger.ComparisonCocone

/-!
# `Complexes_{X/B}` at a pushout along a thickening: essential surjectivity (Stacks 0DLK)

This file is the second half of the proof of Stacks 0DLK, essential surjectivity of
`Complexes_{X/B, Y'} ⟶ Complexes_{X/B, Y} ×_{Complexes_{X/B, Z}} Complexes_{X/B, Z'}` for a
pushout `Y' = Y ⨿_Z Z'` along a finite order thickening `Z ⟶ Z'` and an affine `Z ⟶ Y`.

The three results the source's proof cites for this half and which the library does not yet
have, Stacks 07W3, 0DL7 and 0DL4 (not yet proved here), are explicit
hypotheses `h07W3`, `h0DL7`, `h0DL4`, each stated at the content of its tag at the instance the
proof uses; everything else is proved. Together with the full faithfulness half of
`StacksFrontier/AlgebraicGeometry/Quot/ComplexesStackPushout.lean` (from Stacks 0DLG, pending) this
gives Stacks 0DLK and the hypothesis `h0DLK` of
`AlgebraicGeometry.Space.ComplexesSituation.isAlgebraicStack_of_artinCriterion`. Nothing here
is registered.

## Main results

* `AlgebraicGeometry.Space.ComplexesSituation.essSurj_complexesFiberSquareComparison`: the
  essential surjectivity half of Stacks 0DLK, from Stacks 07W3, 0DL7 and 0DL4.
* `AlgebraicGeometry.Space.ComplexesSituation.isEquivalence_complexesFiberSquareComparison`:
  Stacks 0DLK, from Stacks 0DLG, 07W3, 0DL7 and 0DL4.
* `AlgebraicGeometry.Space.ComplexesSituation.satisfiesRSStar_complexesFunctor` and
  `AlgebraicGeometry.Space.ComplexesSituation.satisfiesRS_complexesFunctor`: conditions (RS*)
  and (RS) for `Complexes_{X/B}`, from the same four.
* `AlgebraicGeometry.Space.exists_lift_of_isFieldObject`: a field-valued point lifts through a
  finite order thickening of test schemes.
* `Stacks.Thickenings.ker_le_ker_of_isFiniteOrderThickening`: a morphism from a reduced scheme
  factors through every finite order thickening of its target.
* `CategoryTheory.PullbackData.heq_fibreComp_triangle`: the composites of a gluing along two
  equal factorizations agree.

## References

* [Stacks Project, Tag 0DLK](https://stacks.math.columbia.edu/tag/0DLK)
-/

attribute [local instance 10000] Stacks.AlgebraicGeometry.Space.modules_abelian

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

universe u

namespace CategoryTheory.PullbackData

universe v₁ u₁ v₂ u₂

variable {A : Type u₁} [Category.{v₁} A] {Dat : A → Type u₂} [∀ a, Category.{v₂} (Dat a)]

/-- **The comparison of two glued composites.** Let `P` be a pullback datum, `l ≫ n` and
`k ≫ m` two equal composites, `N` an object over their common target, and `cQ : n^*N ⟶ M`,
`cP : m^*N ⟶ K`, `a : l^*M ⟶ U`, `bb : k^*K ⟶ U` morphisms, `bb` invertible. If `cQ` and `cP`
are compatible with `a ≫ inv bb` through the comparison `l^*n^*N ≅ k^*m^*N`, then the two
composites `(l ≫ n)^*N ⟶ U` and `(k ≫ m)^*N ⟶ U` agree, up to the identification of their
sources. These are the composites of a category of pairs (test object, module) whose morphisms
carry a comparison of the pulled back module, as in Stacks 0DLE: this is what makes a gluing
compatible with the two restrictions. -/
theorem _root_.Stacks.CategoryTheory.PullbackData.heq_fibreComp_triangle (P : Stacks.CategoryTheory.PullbackData A Dat) {p q p' q' : A} {l : p ⟶ q}
    {n : q ⟶ q'} {k : p ⟶ p'} {m : p' ⟶ q'} {g₁ g₂ : p ⟶ q'} (h₁ : l ≫ n = g₁)
    (h₂ : k ≫ m = g₂) (hg : g₁ = g₂) (hw : l ≫ n = k ≫ m) {N : Dat q'} {M : Dat q}
    {K : Dat p'} {U : Dat p} (a : (P.pull l).obj M ⟶ U) (bb : (P.pull k).obj K ⟶ U) [hbb : IsIso bb]
    (cQ : (P.pull n).obj N ⟶ M) (cP : (P.pull m).obj N ⟶ K)
    (hcompat : (P.pull l).map cQ ≫ a ≫ inv bb =
      (P.compIso l n).inv.app N ≫ eqToHom (congrArg (fun g => (P.pull g).obj N) hw) ≫
        (P.compIso k m).hom.app N ≫ (P.pull k).map cP) :
    HEq (Stacks.CategoryTheory.Functor.fibreComp (P.triangle h₁) a cQ) (Stacks.CategoryTheory.Functor.fibreComp (P.triangle h₂) bb cP) := by
  subst hg h₁
  have h2 := hcompat =≫ bb
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id] at h2
  refine heq_of_eq ?_
  rw [Stacks.CategoryTheory.Functor.fibreComp, Stacks.CategoryTheory.Functor.fibreComp, Stacks.CategoryTheory.PullbackData.triangle_rfl, h2, Stacks.CategoryTheory.PullbackData.triangle_eq]
  simp

end CategoryTheory.PullbackData

namespace Stacks.Thickenings

/-- **A morphism from a reduced scheme factors through a finite order thickening.** If
`b : X ⟶ X'` is a finite order thickening and `K` is reduced, the kernel of `b` is contained in
the kernel of every `y : K ⟶ X'`: a section of the kernel of `b` over an affine open is
nilpotent, hence dies in the reduced ring of sections of `K`. So `y` lifts through `b`
(`AlgebraicGeometry.IsClosedImmersion.lift`). -/
theorem ker_le_ker_of_isFiniteOrderThickening {K X X' : Scheme.{u}} [AlgebraicGeometry.IsReduced K]
    {b : X ⟶ X'} (hb : IsFiniteOrderThickening b) (y : K ⟶ X') : b.ker ≤ y.ker := by
  obtain ⟨-, n, hn⟩ := hb
  refine Scheme.IdealSheafData.le_ofIdeals_iff.2 fun U x hx => ?_
  have hpow : x ^ (n + 1) = 0 := by
    have hmem : x ^ (n + 1) ∈ (b.ker ^ (n + 1)).ideal U := by
      rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply]
      exact Ideal.pow_mem_pow hx _
    rw [hn] at hmem
    simpa using hmem
  have hnil : IsNilpotent ((y.app U).hom x) := ⟨n + 1, by rw [← map_pow, hpow, map_zero]⟩
  exact hnil.eq_zero

end Stacks.Thickenings

namespace AlgebraicGeometry.Space

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Pullbacks of presheaves on the big fppf site over `S` (instance search times out without
this shortcut). -/
local instance (priority := high) _root_.Stacks.AlgebraicGeometry.Space.hasPullback_presheaf_ComplexesStackPushoutGluing
    {X Y Z : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

/-- The inclusion of algebraic spaces into presheaves preserves fibre products. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.preservesPullback_ι_algebraicSpaces {Y Z T : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}
    (f : Y ⟶ T) (g : Z ⟶ T) :
    PreservesLimit (cospan f g) (ObjectProperty.ι (Stacks.AlgebraicGeometry.IsAlgebraicSpace B S hS)) :=
  preservesLimit_of_preserves_limit_cone
    (Stacks.AlgebraicGeometry.AlgebraicSpaces.isPullback_fiberProduct B S hS f g).isLimit
    ((isLimitMapConePullbackConeEquiv _
      (Stacks.AlgebraicGeometry.AlgebraicSpaces.isPullback_fiberProduct B S hS f g).w).symm
        (IsPullback.of_hasPullback f.hom g.hom).isLimit)

/-- A cartesian square of algebraic spaces is a cartesian square of presheaves. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isPullback_hom_of_isPullback_spaces {P Q R T : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} {k : P ⟶ Q}
    {l : P ⟶ R} {m : Q ⟶ T} {n : R ⟶ T} (sq : IsPullback k l m n) :
    IsPullback k.hom l.hom m.hom n.hom :=
  have := Stacks.AlgebraicGeometry.Space.preservesPullback_ι_algebraicSpaces m n
  sq.map (ObjectProperty.ι _)

/-- **A field-valued point lifts through a finite order thickening.** Let `ξ : T ⟶ T'` be a
morphism of test schemes over an algebraic space `Y₀` whose underlying morphism of schemes is a
finite order thickening, and let `T₀` be a test scheme whose underlying scheme is the spectrum of
a field. Then every `y : T₀ ⟶ T'` factors as `y' ≫ ξ`.

The spectrum of a field is reduced, so the kernel of `ξ` is contained in that of `y`
(`Stacks.Thickenings.ker_le_ker_of_isFiniteOrderThickening`), and `y` lifts through the closed
immersion `ξ`; the lift is a morphism over `S` and over `Y₀` because `ξ` is. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.exists_lift_of_isFieldObject {Y₀ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}
    {T₀ T T' : CostructuredArrow (Stacks.AlgebraicGeometry.schemeSpaceFunctor B S hS) Y₀} (ξ : T ⟶ T')
    (hξ : Stacks.Thickenings.IsFiniteOrderThickening
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map ξ.left))
    (hT₀ : Stacks.AlgebraicGeometry.Stack.IsFieldObject B S hS T₀.left) (y : T₀ ⟶ T') :
    ∃ y' : T₀ ⟶ T, y' ≫ ξ = y := by
  obtain ⟨k, hk, ⟨e⟩⟩ := hT₀
  let : Field k := hk
  have : IsReduced ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₀.left) :=
    isReduced_of_isOpenImmersion e.hom
  have := hξ.1
  let v := IsClosedImmersion.lift ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map ξ.left)
    ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map y.left)
    (Stacks.Thickenings.ker_le_ker_of_isFiniteOrderThickening hξ _)
  have hv : v ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map ξ.left =
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map y.left := IsClosedImmersion.lift_fac _ _ _
  have hvS : v ≫ B.inclusion.map T.left.hom = B.inclusion.map T₀.left.hom := by
    have hξS := congrArg B.inclusion.map (Over.w ξ.left)
    have hyS := congrArg B.inclusion.map (Over.w y.left)
    rw [Functor.map_comp] at hξS hyS
    rw [← hξS, ← Category.assoc]
    exact (congrArg (· ≫ B.inclusion.map T'.left.hom) hv).trans hyS
  let yl : T₀.left ⟶ T.left := Stacks.AlgebraicGeometry.BigFppfOver.homOfCompEq B S hS v hvS
  have hyl : yl ≫ ξ.left = y.left :=
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map_injective (by
      rw [Functor.map_comp, Stacks.AlgebraicGeometry.BigFppfOver.toScheme_map_homOfCompEq, hv])
  refine ⟨CostructuredArrow.homMk yl ?_, ?_⟩
  · rw [← CostructuredArrow.w ξ, ← Category.assoc, ← Functor.map_comp, hyl,
      CostructuredArrow.w y]
  · exact CostructuredArrow.hom_ext _ _ (by simpa using hyl)

end AlgebraicGeometry.Space

namespace AlgebraicGeometry.Space.ComplexesSituation

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

attribute [local instance] Stacks.AlgebraicGeometry.Space.ComplexesSituation.complexesCategory Stacks.AlgebraicGeometry.Space.instModulesHasDerivedCategory

/-- **Two composites of `Complexes_{X/B}` agree when the second factors glue.** Let
`α : u ⟶ x`, `β : u ⟶ y`, `ξ : x ⟶ z` and `η : y ⟶ z` be morphisms of `Complexes_{X/B}` whose
base maps form a commutative square. If the comparisons of complexes of `ξ` and `η` are
compatible with the isomorphism `L(X_α)^*E_x ≅ L(X_β)^*E_y` they induce through the comparison
`L(X_α)^*L(X_ξ)^* ≅ L(X_β)^*L(X_η)^*` of the commutative square of base changes, then
`α ≫ ξ = β ≫ η`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.ComplexesSituation.complexesHom_comp_eq_comp_of_compat {D : Stacks.AlgebraicGeometry.Space.ComplexesSituation B S hS}
    {u x y z : Stacks.AlgebraicGeometry.Space.ComplexesObject D} (α : Stacks.AlgebraicGeometry.Space.ComplexesHom u x) (β : Stacks.AlgebraicGeometry.Space.ComplexesHom u y)
    (ξ : Stacks.AlgebraicGeometry.Space.ComplexesHom x z) (η : Stacks.AlgebraicGeometry.Space.ComplexesHom y z) (hbase : α.base ≫ ξ.base = β.base ≫ η.base)
    (hw : D.relativeMap α.base ≫ D.relativeMap ξ.base =
      D.relativeMap β.base ≫ D.relativeMap η.base)
    (hcompat : ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData B S hS).pull (D.relativeMap α.base)).map
        ξ.fibre ≫ α.fibre ≫ CategoryTheory.inv β.fibre (I := β.isIso_fibre) =
      ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData B S hS).compIso (D.relativeMap α.base)
          (D.relativeMap ξ.base)).inv.app z.E ≫
        eqToHom (congrArg (fun g => ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData B S hS).pull g).obj z.E)
          hw) ≫
        ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData B S hS).compIso (D.relativeMap β.base)
          (D.relativeMap η.base)).hom.app z.E ≫
        ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData B S hS).pull (D.relativeMap β.base)).map η.fibre) :
    α.comp ξ = β.comp η := by
  have key := Stacks.CategoryTheory.PullbackData.heq_fibreComp_triangle (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData B S hS)
    (Stacks.AlgebraicGeometry.Space.baseChangeMap_comp D.f α.base ξ.base).symm (Stacks.AlgebraicGeometry.Space.baseChangeMap_comp D.f β.base η.base).symm
    (congrArg D.relativeMap hbase) hw α.fibre β.fibre (hbb := β.isIso_fibre) ξ.fibre η.fibre
    hcompat
  exact Stacks.AlgebraicGeometry.Space.complexesHom_eq_of_heq hbase key

/-- **Stacks 0DLK, the essential surjectivity half.** In Situation 0DLE, let `i ≫ a = f ≫ b` be
a commutative square of the site whose image in schemes is a pushout `Y' = Y ⨿_Z Z'` along the
finite order thickening `i : Z ⟶ Z'` and the affine morphism `f : Z ⟶ Y`. Then the functor
`Complexes_{X/B, Y'} ⟶ Complexes_{X/B, Y} ×_{Complexes_{X/B, Z}} Complexes_{X/B, Z'}` is
essentially surjective, granted the three results the source's proof cites and which are not yet
in the library, each stated at exactly the instance the proof uses:

* `h07W3`: **Stacks 07W3** (not yet proved here), the counit clause: for a
  pushout `Y'` along a thickening and an affine morphism, which is also the pushout in algebraic
  spaces by Stacks 07SY, and an algebraic space `W` flat over `Y'`, the base change square
  `W_Z ⟶ W_{Z'}`, `W_Z ⟶ W_Y`, `W_{Z'} ⟶ W`, `W_Y ⟶ W` is a pushout of algebraic spaces. It is
  stated for test schemes `Z, Z', Y, Y'`, which is the case the proof applies it to;
* `h0DL7`: **Stacks 0DL7** (not yet proved here), for a pushout of algebraic spaces along a
  thickening `k` and an affine morphism `l`: a triple `(M, K', α)` of pseudo-coherent objects
  and an isomorphism `α : Ll^*M ≅ Lk^*K'` is the restriction of an object `N` of the pushout,
  through isomorphisms `Ln^*N ≅ M` and `Lm^*N ≅ K'` compatible with `α`;
* `h0DL4`: **Stacks 0DL4** (not yet proved here), for the cartesian square of base changes
  `X_T ⟶ X_{T'}` over a finite order thickening `T ⟶ T'` of test schemes, the projection
  `X_{T'} ⟶ T'` being flat and of finite presentation: an object of `D(𝒪_{X_{T'}})` whose
  derived restriction to `X_T` is `T`-perfect is `T'`-perfect. The derived restriction is taken
  up to isomorphism, `T`-perfectness being invariant under isomorphism (Stacks 0DKR).

The proof is the source's. The morphisms `Y ⟶ B` and `Z' ⟶ B` glue to `Y' ⟶ B` because `Y'` is
the pushout in algebraic spaces (Stacks 07SY,
`AlgebraicGeometry.Space.isPushout_algebraicSpaces_of_isThickening_of_isAffineHom'`). The base
changes form a pushout `X_{Y'} = X_Y ⨿_{X_Z} X_{Z'}` (`h07W3`) along the thickening
`X_Z ⟶ X_{Z'}` (`AlgebraicGeometry.Space.isThickeningHom_of_isPullback`, a base change of
the thickening `Z ⟶ Z'`) and the affine morphism
`X_Z ⟶ X_Y` (Stacks 03WI), and `h0DL7` glues the two complexes, which are pseudo-coherent, to an
object of `D(𝒪_{X_{Y'}})`. It is `Y'`-perfect by `h0DL4`, `Y ⟶ Y'` being a finite order
thickening (`Stacks.Pushout.isFiniteOrderThickening_of_isPushout`); and its negative fibre
self-extensions vanish because condition (2) of Stacks 0DLD is a condition on points and every
field-valued point of `Y'` lifts to `Y`
(`AlgebraicGeometry.Space.exists_lift_of_isFieldObject`). Essential surjectivity of the
comparison is read off from these cocones by
`Deformation.Artin.essSurj_fiberSquareComparison_of_nonempty_cocone`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.ComplexesSituation.essSurj_complexesFiberSquareComparison (D : Stacks.AlgebraicGeometry.Space.ComplexesSituation B S hS)
    (hfib : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids (Stacks.AlgebraicGeometry.Space.ComplexesSituation.complexesFunctor D)))
    (h07W3 : ∀ {Z Z' Y Y' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (i : Z ⟶ Z') (f : Z ⟶ Y) (a : Z' ⟶ Y')
      (b : Y ⟶ Y'),
      Stacks.Thickenings.IsThickening ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map i) →
      _root_.AlgebraicGeometry.IsAffineHom ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map f) →
      IsPushout ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map i) ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map f)
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map a) ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map b) →
      ∀ {W WY WZ' WZ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (π : W ⟶ Stacks.AlgebraicGeometry.schemeSpace Y')
        (πY : WY ⟶ Stacks.AlgebraicGeometry.schemeSpace Y) (πZ' : WZ' ⟶ Stacks.AlgebraicGeometry.schemeSpace Z') (πZ : WZ ⟶ Stacks.AlgebraicGeometry.schemeSpace Z)
        (n : WY ⟶ W) (m : WZ' ⟶ W) (l : WZ ⟶ WY) (k : WZ ⟶ WZ'),
        Stacks.AlgebraicGeometry.Space.IsFlat B S hS π.hom →
        IsPullback n πY π (Stacks.AlgebraicGeometry.schemeSpaceMap b) → IsPullback m πZ' π (Stacks.AlgebraicGeometry.schemeSpaceMap a) →
        IsPullback l πZ πY (Stacks.AlgebraicGeometry.schemeSpaceMap f) → k ≫ πZ' = πZ ≫ Stacks.AlgebraicGeometry.schemeSpaceMap i →
        l ≫ n = k ≫ m → IsPushout k l m n)
    (h0DL7 : ∀ {P P' Q Q' : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (k : P ⟶ P') (l : P ⟶ Q) (m : P' ⟶ Q')
      (n : Q ⟶ Q') (hsq : IsPushout k l m n),
      Stacks.AlgebraicGeometry.Space.IsThickeningHom B S hS k → Stacks.AlgebraicGeometry.Space.IsAffineHom B S hS l.hom →
      ∀ (M : Stacks.AlgebraicGeometry.Space.derivedModules B S hS Q) (K' : Stacks.AlgebraicGeometry.Space.derivedModules B S hS P'),
        Stacks.AlgebraicGeometry.Space.IsPseudoCoherentObject M → Stacks.AlgebraicGeometry.Space.IsPseudoCoherentObject K' →
        ∀ α : ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData B S hS).pull l).obj M ≅
            ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData B S hS).pull k).obj K',
          ∃ (N : Stacks.AlgebraicGeometry.Space.derivedModules B S hS Q')
            (eQ : ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData B S hS).pull n).obj N ≅ M)
            (eP' : ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData B S hS).pull m).obj N ≅ K'),
            ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData B S hS).pull l).map eQ.hom ≫ α.hom =
              ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData B S hS).compIso l n).inv.app N ≫
                eqToHom (congrArg
                  (fun g => ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData B S hS).pull g).obj N)
                  hsq.w.symm) ≫
                ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData B S hS).compIso k m).hom.app N ≫
                ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData B S hS).pull k).map eP'.hom)
    (h0DL4 : ∀ {T T' : Stacks.AlgebraicGeometry.Space.SchemesOver D.Y} (h : T ⟶ T'),
      Stacks.Thickenings.IsFiniteOrderThickening ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h.left) →
      ∀ (E' : Stacks.AlgebraicGeometry.Space.derivedModules B S hS (D.space T')) (E : Stacks.AlgebraicGeometry.Space.derivedModules B S hS (D.space T)),
        (((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData B S hS).pull (D.relativeMap h)).obj E' ≅ E) →
        D.IsRelativelyPerfect T E → D.IsRelativelyPerfect T' E')
    {Z Z' Y Y' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (i : Z ⟶ Z') (f : Z ⟶ Y) (a : Z' ⟶ Y') (b : Y ⟶ Y')
    (w : i ≫ a = f ≫ b)
    (hi : Stacks.Thickenings.IsFiniteOrderThickening ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map i))
    [hf : _root_.AlgebraicGeometry.IsAffineHom ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map f)]
    (hpush : IsPushout ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map i)
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map f)
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map a)
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map b)) :
    letI : (Stacks.AlgebraicGeometry.Space.ComplexesSituation.complexesFunctor D).IsFibered := hfib.isFibered
    (Stacks.Deformation.Artin.fiberSquareComparison (Stacks.AlgebraicGeometry.Space.ComplexesSituation.complexesFunctor D)
      (Stacks.CategoryTheory.Functor.chosenPullbacks (Stacks.AlgebraicGeometry.Space.ComplexesSituation.complexesFunctor D)) f i b a w.symm).EssSurj := by
  let : (Stacks.AlgebraicGeometry.Space.ComplexesSituation.complexesFunctor D).IsFibered := hfib.isFibered
  refine Stacks.Deformation.Artin.essSurj_fiberSquareComparison_of_nonempty_cocone hfib _ f i b a
    w.symm ?_
  rintro ⟨u, x, y, α, β, hα, hβ⟩
  obtain rfl : u.T.left = Z := IsHomLift.domain_eq (Stacks.AlgebraicGeometry.Space.ComplexesSituation.complexesFunctor D) f α
  obtain rfl : x.T.left = Y := IsHomLift.codomain_eq (Stacks.AlgebraicGeometry.Space.ComplexesSituation.complexesFunctor D) f α
  obtain rfl : y.T.left = Z' := IsHomLift.codomain_eq (Stacks.AlgebraicGeometry.Space.ComplexesSituation.complexesFunctor D) i β
  have hα' : (Stacks.AlgebraicGeometry.Space.ComplexesSituation.complexesFunctor D).IsHomLift (R := (Stacks.AlgebraicGeometry.Space.ComplexesSituation.complexesFunctor D).obj u)
      (S := (Stacks.AlgebraicGeometry.Space.ComplexesSituation.complexesFunctor D).obj x) f α := hα
  have hβ' : (Stacks.AlgebraicGeometry.Space.ComplexesSituation.complexesFunctor D).IsHomLift (R := (Stacks.AlgebraicGeometry.Space.ComplexesSituation.complexesFunctor D).obj u)
      (S := (Stacks.AlgebraicGeometry.Space.ComplexesSituation.complexesFunctor D).obj y) i β := hβ
  obtain rfl : f = α.base.left := IsHomLift.eq_of_isHomLift (p := Stacks.AlgebraicGeometry.Space.ComplexesSituation.complexesFunctor D) f α
  obtain rfl : i = β.base.left := IsHomLift.eq_of_isHomLift (p := Stacks.AlgebraicGeometry.Space.ComplexesSituation.complexesFunctor D) i β
  -- the base map `Y' ⟶ B`, by Stacks 07SY
  have hpushSp := Stacks.AlgebraicGeometry.Space.isPushout_algebraicSpaces_of_isThickening_of_isAffineHom' B S hS
    β.base.left α.base.left a b hi.isThickening hpush
  let g' : Stacks.AlgebraicGeometry.schemeSpace Y' ⟶ D.Y := hpushSp.desc y.T.hom x.T.hom
    ((CostructuredArrow.w β.base).trans (CostructuredArrow.w α.base).symm)
  let T' : Stacks.AlgebraicGeometry.Space.SchemesOver D.Y := CostructuredArrow.mk (Y := Y') (S := Stacks.AlgebraicGeometry.schemeSpaceFunctor B S hS) g'
  let ξb : x.T ⟶ T' := CostructuredArrow.homMk b (hpushSp.inr_desc _ _ _)
  let ηb : y.T ⟶ T' := CostructuredArrow.homMk a (hpushSp.inl_desc _ _ _)
  have hcommT : α.base ≫ ξb = β.base ≫ ηb := CostructuredArrow.hom_ext _ _ w.symm
  -- the pushout of base changes, by Stacks 07W3
  have hwSp : D.relativeMap α.base ≫ D.relativeMap ξb =
      D.relativeMap β.base ≫ D.relativeMap ηb := by
    rw [← Stacks.AlgebraicGeometry.Space.baseChangeMap_comp, ← Stacks.AlgebraicGeometry.Space.baseChangeMap_comp, hcommT]
  have hsq : IsPushout (D.relativeMap β.base) (D.relativeMap α.base) (D.relativeMap ηb)
      (D.relativeMap ξb) :=
    h07W3 β.base.left α.base.left a b hi.isThickening hf hpush (D.projection T')
      (D.projection x.T) (D.projection y.T) (D.projection u.T) (D.relativeMap ξb)
      (D.relativeMap ηb) (D.relativeMap α.base) (D.relativeMap β.base)
      (D.projection_isFlat T') (Stacks.AlgebraicGeometry.Space.isPullback_baseChangeMap D.f ξb)
      (Stacks.AlgebraicGeometry.Space.isPullback_baseChangeMap D.f ηb) (Stacks.AlgebraicGeometry.Space.isPullback_baseChangeMap D.f α.base)
      (Stacks.AlgebraicGeometry.Space.baseChangeMap_comp_inclusion D.f β.base) hwSp
  have hkth : Stacks.AlgebraicGeometry.Space.IsThickeningHom B S hS (D.relativeMap β.base) :=
    Stacks.AlgebraicGeometry.Space.isThickeningHom_of_isPullback B S hS (Stacks.AlgebraicGeometry.Space.isPullback_baseChangeMap D.f β.base).flip
      (Stacks.AlgebraicGeometry.FormalSpace.isThickeningHom_yonedaSpace_map B S hS β.base.left hi.isThickening)
  have hlaff : Stacks.AlgebraicGeometry.Space.IsAffineHom B S hS (D.relativeMap α.base).hom :=
    Stacks.AlgebraicGeometry.Space.IsAffineHom.of_isPullback (Stacks.AlgebraicGeometry.Space.isPullback_hom_of_isPullback_spaces
      (Stacks.AlgebraicGeometry.Space.isPullback_baseChangeMap D.f α.base)).flip
      (Stacks.AlgebraicGeometry.Space.isAffineHom_of_presheaf ((Stacks.AlgebraicGeometry.BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS
        @_root_.AlgebraicGeometry.IsAffineHom α.base.left).2 hf))
  -- the glued complex, by Stacks 0DL7
  obtain ⟨N, eQ, eP', hcompat⟩ := h0DL7 _ _ _ _ hsq hkth hlaff x.E y.E
    x.relativelyPerfect.1 y.relativelyPerfect.1 (asIso α.fibre ≪≫ (asIso β.fibre).symm)
  have hbfin : Stacks.Thickenings.IsFiniteOrderThickening ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map b) :=
    Stacks.Pushout.isFiniteOrderThickening_of_isPushout hi hpush
  -- `Y'`-perfectness, by Stacks 0DL4
  have hperf : D.IsRelativelyPerfect T' N := h0DL4 ξb hbfin N x.E eQ x.relativelyPerfect
  -- condition (2) of Stacks 0DLD, a condition on points
  have hext : D.HasNoNegativeFibreExt T' N := by
    intro T₀ hT₀ yy j hj
    obtain ⟨y', hy'⟩ := Stacks.AlgebraicGeometry.Space.exists_lift_of_isFieldObject ξb hbfin hT₀ yy
    let e : ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData B S hS).pull (D.relativeMap yy)).obj N ≅
        ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData B S hS).pull (D.relativeMap y')).obj x.E :=
      (D.relativeMapComparison hy'.symm).app N ≪≫ (D.compComparison y' ξb).app N ≪≫
        ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData B S hS).pull (D.relativeMap y')).mapIso eQ
    have := x.noNegativeFibreExt T₀ hT₀ y' j hj
    exact (e.homCongr ((shiftFunctor _ j).mapIso e)).subsingleton
  let z : Stacks.AlgebraicGeometry.Space.ComplexesObject D := ⟨T', N, hperf, hext⟩
  let ξ : x ⟶ z := (⟨ξb, eQ.hom, inferInstance⟩ : Stacks.AlgebraicGeometry.Space.ComplexesHom x z)
  let η : y ⟶ z := (⟨ηb, eP'.hom, inferInstance⟩ : Stacks.AlgebraicGeometry.Space.ComplexesHom y z)
  refine ⟨⟨z, ξ, η, ?_, ?_, ?_⟩⟩
  · exact (inferInstance : (Stacks.AlgebraicGeometry.Space.ComplexesSituation.complexesFunctor D).IsHomLift ((Stacks.AlgebraicGeometry.Space.ComplexesSituation.complexesFunctor D).map ξ) ξ)
  · exact (inferInstance : (Stacks.AlgebraicGeometry.Space.ComplexesSituation.complexesFunctor D).IsHomLift ((Stacks.AlgebraicGeometry.Space.ComplexesSituation.complexesFunctor D).map η) η)
  · exact Stacks.AlgebraicGeometry.Space.ComplexesSituation.complexesHom_comp_eq_comp_of_compat α β ξ η hcommT hwSp hcompat

/-- **Stacks 0DLK, from the results it uses.** In Situation 0DLE, let `i ≫ a = f ≫ b` be a
commutative square of the site whose image in schemes is a pushout `Y' = Y ⨿_Z Z'` along the
finite order thickening `i : Z ⟶ Z'` and the affine morphism `f : Z ⟶ Y`. Then the functor on
fibre categories
`Complexes_{X/B, Y'} ⟶ Complexes_{X/B, Y} ×_{Complexes_{X/B, Z}} Complexes_{X/B, Z'}` is an
equivalence, granted Stacks 0DLG (`h0DLG`, not yet proved here), which gives full
faithfulness, and Stacks 07W3, 0DL7 and 0DL4 (`h07W3`, `h0DL7`, `h0DL4`, not yet proved here), which
give essential surjectivity
(`AlgebraicGeometry.Space.ComplexesSituation.essSurj_complexesFiberSquareComparison`). -/
theorem _root_.Stacks.AlgebraicGeometry.Space.ComplexesSituation.isEquivalence_complexesFiberSquareComparison (D : Stacks.AlgebraicGeometry.Space.ComplexesSituation B S hS)
    (hfib : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids (Stacks.AlgebraicGeometry.Space.ComplexesSituation.complexesFunctor D)))
    (h0DLG : Stacks.AlgebraicGeometry.Stack.HasRepresentableDiagonal B S hS
      (Stacks.CategoryTheory.CatFiberedInGroupoids.mk (Stacks.AlgebraicGeometry.Space.ComplexesSituation.complexesBasedCategory D) hfib))
    (h07W3 : ∀ {Z Z' Y Y' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (i : Z ⟶ Z') (f : Z ⟶ Y) (a : Z' ⟶ Y')
      (b : Y ⟶ Y'),
      Stacks.Thickenings.IsThickening ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map i) →
      _root_.AlgebraicGeometry.IsAffineHom ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map f) →
      IsPushout ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map i) ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map f)
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map a) ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map b) →
      ∀ {W WY WZ' WZ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (π : W ⟶ Stacks.AlgebraicGeometry.schemeSpace Y')
        (πY : WY ⟶ Stacks.AlgebraicGeometry.schemeSpace Y) (πZ' : WZ' ⟶ Stacks.AlgebraicGeometry.schemeSpace Z') (πZ : WZ ⟶ Stacks.AlgebraicGeometry.schemeSpace Z)
        (n : WY ⟶ W) (m : WZ' ⟶ W) (l : WZ ⟶ WY) (k : WZ ⟶ WZ'),
        Stacks.AlgebraicGeometry.Space.IsFlat B S hS π.hom →
        IsPullback n πY π (Stacks.AlgebraicGeometry.schemeSpaceMap b) → IsPullback m πZ' π (Stacks.AlgebraicGeometry.schemeSpaceMap a) →
        IsPullback l πZ πY (Stacks.AlgebraicGeometry.schemeSpaceMap f) → k ≫ πZ' = πZ ≫ Stacks.AlgebraicGeometry.schemeSpaceMap i →
        l ≫ n = k ≫ m → IsPushout k l m n)
    (h0DL7 : ∀ {P P' Q Q' : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (k : P ⟶ P') (l : P ⟶ Q) (m : P' ⟶ Q')
      (n : Q ⟶ Q') (hsq : IsPushout k l m n),
      Stacks.AlgebraicGeometry.Space.IsThickeningHom B S hS k → Stacks.AlgebraicGeometry.Space.IsAffineHom B S hS l.hom →
      ∀ (M : Stacks.AlgebraicGeometry.Space.derivedModules B S hS Q) (K' : Stacks.AlgebraicGeometry.Space.derivedModules B S hS P'),
        Stacks.AlgebraicGeometry.Space.IsPseudoCoherentObject M → Stacks.AlgebraicGeometry.Space.IsPseudoCoherentObject K' →
        ∀ α : ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData B S hS).pull l).obj M ≅
            ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData B S hS).pull k).obj K',
          ∃ (N : Stacks.AlgebraicGeometry.Space.derivedModules B S hS Q')
            (eQ : ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData B S hS).pull n).obj N ≅ M)
            (eP' : ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData B S hS).pull m).obj N ≅ K'),
            ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData B S hS).pull l).map eQ.hom ≫ α.hom =
              ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData B S hS).compIso l n).inv.app N ≫
                eqToHom (congrArg
                  (fun g => ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData B S hS).pull g).obj N)
                  hsq.w.symm) ≫
                ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData B S hS).compIso k m).hom.app N ≫
                ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData B S hS).pull k).map eP'.hom)
    (h0DL4 : ∀ {T T' : Stacks.AlgebraicGeometry.Space.SchemesOver D.Y} (h : T ⟶ T'),
      Stacks.Thickenings.IsFiniteOrderThickening ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h.left) →
      ∀ (E' : Stacks.AlgebraicGeometry.Space.derivedModules B S hS (D.space T')) (E : Stacks.AlgebraicGeometry.Space.derivedModules B S hS (D.space T)),
        (((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData B S hS).pull (D.relativeMap h)).obj E' ≅ E) →
        D.IsRelativelyPerfect T E → D.IsRelativelyPerfect T' E')
    {Z Z' Y Y' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (i : Z ⟶ Z') (f : Z ⟶ Y) (a : Z' ⟶ Y') (b : Y ⟶ Y')
    (w : i ≫ a = f ≫ b)
    (hi : Stacks.Thickenings.IsFiniteOrderThickening ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map i))
    [_root_.AlgebraicGeometry.IsAffineHom ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map f)]
    (hpush : IsPushout ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map i)
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map f)
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map a)
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map b)) :
    letI : (Stacks.AlgebraicGeometry.Space.ComplexesSituation.complexesFunctor D).IsFibered := hfib.isFibered
    (Stacks.Deformation.Artin.fiberSquareComparison (Stacks.AlgebraicGeometry.Space.ComplexesSituation.complexesFunctor D)
      (Stacks.CategoryTheory.Functor.chosenPullbacks (Stacks.AlgebraicGeometry.Space.ComplexesSituation.complexesFunctor D)) f i b a w.symm).IsEquivalence :=
  Stacks.AlgebraicGeometry.Space.ComplexesSituation.isEquivalence_complexesFiberSquareComparison_of_essSurj D hfib h0DLG i f a b w hi hpush
    (Stacks.AlgebraicGeometry.Space.ComplexesSituation.essSurj_complexesFiberSquareComparison D hfib h07W3 h0DL7 h0DL4 i f a b w hi hpush)

/-- **Condition (RS*) for `Complexes_{X/B}`, from the results Stacks 0DLK uses.** In Situation
0DLE, granted Stacks 0DLG, 07W3, 0DL7 and 0DL4 (each pending, see
`AlgebraicGeometry.Space.ComplexesSituation.isEquivalence_complexesFiberSquareComparison`), the
category `Complexes_{X/B}` satisfies condition (RS*) of Stacks 07Y8. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.ComplexesSituation.satisfiesRSStar_complexesFunctor (D : Stacks.AlgebraicGeometry.Space.ComplexesSituation B S hS)
    (hfib : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids (Stacks.AlgebraicGeometry.Space.ComplexesSituation.complexesFunctor D)))
    (h0DLG : Stacks.AlgebraicGeometry.Stack.HasRepresentableDiagonal B S hS
      (Stacks.CategoryTheory.CatFiberedInGroupoids.mk (Stacks.AlgebraicGeometry.Space.ComplexesSituation.complexesBasedCategory D) hfib))
    (h07W3 : ∀ {Z Z' Y Y' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (i : Z ⟶ Z') (f : Z ⟶ Y) (a : Z' ⟶ Y')
      (b : Y ⟶ Y'),
      Stacks.Thickenings.IsThickening ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map i) →
      _root_.AlgebraicGeometry.IsAffineHom ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map f) →
      IsPushout ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map i) ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map f)
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map a) ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map b) →
      ∀ {W WY WZ' WZ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (π : W ⟶ Stacks.AlgebraicGeometry.schemeSpace Y')
        (πY : WY ⟶ Stacks.AlgebraicGeometry.schemeSpace Y) (πZ' : WZ' ⟶ Stacks.AlgebraicGeometry.schemeSpace Z') (πZ : WZ ⟶ Stacks.AlgebraicGeometry.schemeSpace Z)
        (n : WY ⟶ W) (m : WZ' ⟶ W) (l : WZ ⟶ WY) (k : WZ ⟶ WZ'),
        Stacks.AlgebraicGeometry.Space.IsFlat B S hS π.hom →
        IsPullback n πY π (Stacks.AlgebraicGeometry.schemeSpaceMap b) → IsPullback m πZ' π (Stacks.AlgebraicGeometry.schemeSpaceMap a) →
        IsPullback l πZ πY (Stacks.AlgebraicGeometry.schemeSpaceMap f) → k ≫ πZ' = πZ ≫ Stacks.AlgebraicGeometry.schemeSpaceMap i →
        l ≫ n = k ≫ m → IsPushout k l m n)
    (h0DL7 : ∀ {P P' Q Q' : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (k : P ⟶ P') (l : P ⟶ Q) (m : P' ⟶ Q')
      (n : Q ⟶ Q') (hsq : IsPushout k l m n),
      Stacks.AlgebraicGeometry.Space.IsThickeningHom B S hS k → Stacks.AlgebraicGeometry.Space.IsAffineHom B S hS l.hom →
      ∀ (M : Stacks.AlgebraicGeometry.Space.derivedModules B S hS Q) (K' : Stacks.AlgebraicGeometry.Space.derivedModules B S hS P'),
        Stacks.AlgebraicGeometry.Space.IsPseudoCoherentObject M → Stacks.AlgebraicGeometry.Space.IsPseudoCoherentObject K' →
        ∀ α : ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData B S hS).pull l).obj M ≅
            ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData B S hS).pull k).obj K',
          ∃ (N : Stacks.AlgebraicGeometry.Space.derivedModules B S hS Q')
            (eQ : ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData B S hS).pull n).obj N ≅ M)
            (eP' : ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData B S hS).pull m).obj N ≅ K'),
            ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData B S hS).pull l).map eQ.hom ≫ α.hom =
              ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData B S hS).compIso l n).inv.app N ≫
                eqToHom (congrArg
                  (fun g => ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData B S hS).pull g).obj N)
                  hsq.w.symm) ≫
                ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData B S hS).compIso k m).hom.app N ≫
                ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData B S hS).pull k).map eP'.hom)
    (h0DL4 : ∀ {T T' : Stacks.AlgebraicGeometry.Space.SchemesOver D.Y} (h : T ⟶ T'),
      Stacks.Thickenings.IsFiniteOrderThickening ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h.left) →
      ∀ (E' : Stacks.AlgebraicGeometry.Space.derivedModules B S hS (D.space T')) (E : Stacks.AlgebraicGeometry.Space.derivedModules B S hS (D.space T)),
        (((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData B S hS).pull (D.relativeMap h)).obj E' ≅ E) →
        D.IsRelativelyPerfect T E → D.IsRelativelyPerfect T' E') :
    Stacks.Deformation.Artin.SatisfiesRSStar B S hS (Stacks.AlgebraicGeometry.Space.ComplexesSituation.complexesFunctor D) hfib :=
  Stacks.AlgebraicGeometry.Space.ComplexesSituation.satisfiesRSStar_complexesFunctor_of_essSurj D hfib h0DLG fun i f a b w hi hf hpush =>
    have := hf
    Stacks.AlgebraicGeometry.Space.ComplexesSituation.essSurj_complexesFiberSquareComparison D hfib h07W3 h0DL7 h0DL4 i f a b w hi hpush

/-- **Condition (RS) for `Complexes_{X/B}`, from the results Stacks 0DLK uses**: the hypothesis
`h0DLK` of `AlgebraicGeometry.Space.ComplexesSituation.isAlgebraicStack_of_artinCriterion`, in
exactly that shape, granted Stacks 0DLG, 07W3, 0DL7 and 0DL4 (each pending, see
`AlgebraicGeometry.Space.ComplexesSituation.isEquivalence_complexesFiberSquareComparison`). It is
condition (RS*)
(`AlgebraicGeometry.Space.ComplexesSituation.satisfiesRSStar_complexesFunctor`) followed by
Stacks 0CXN, observation (4) (`Deformation.Artin.satisfiesRS_of_satisfiesRSStar`). -/
theorem _root_.Stacks.AlgebraicGeometry.Space.ComplexesSituation.satisfiesRS_complexesFunctor (D : Stacks.AlgebraicGeometry.Space.ComplexesSituation B S hS)
    (hfib : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids (Stacks.AlgebraicGeometry.Space.ComplexesSituation.complexesFunctor D)))
    (h0DLG : Stacks.AlgebraicGeometry.Stack.HasRepresentableDiagonal B S hS
      (Stacks.CategoryTheory.CatFiberedInGroupoids.mk (Stacks.AlgebraicGeometry.Space.ComplexesSituation.complexesBasedCategory D) hfib))
    (h07W3 : ∀ {Z Z' Y Y' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (i : Z ⟶ Z') (f : Z ⟶ Y) (a : Z' ⟶ Y')
      (b : Y ⟶ Y'),
      Stacks.Thickenings.IsThickening ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map i) →
      _root_.AlgebraicGeometry.IsAffineHom ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map f) →
      IsPushout ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map i) ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map f)
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map a) ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map b) →
      ∀ {W WY WZ' WZ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (π : W ⟶ Stacks.AlgebraicGeometry.schemeSpace Y')
        (πY : WY ⟶ Stacks.AlgebraicGeometry.schemeSpace Y) (πZ' : WZ' ⟶ Stacks.AlgebraicGeometry.schemeSpace Z') (πZ : WZ ⟶ Stacks.AlgebraicGeometry.schemeSpace Z)
        (n : WY ⟶ W) (m : WZ' ⟶ W) (l : WZ ⟶ WY) (k : WZ ⟶ WZ'),
        Stacks.AlgebraicGeometry.Space.IsFlat B S hS π.hom →
        IsPullback n πY π (Stacks.AlgebraicGeometry.schemeSpaceMap b) → IsPullback m πZ' π (Stacks.AlgebraicGeometry.schemeSpaceMap a) →
        IsPullback l πZ πY (Stacks.AlgebraicGeometry.schemeSpaceMap f) → k ≫ πZ' = πZ ≫ Stacks.AlgebraicGeometry.schemeSpaceMap i →
        l ≫ n = k ≫ m → IsPushout k l m n)
    (h0DL7 : ∀ {P P' Q Q' : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (k : P ⟶ P') (l : P ⟶ Q) (m : P' ⟶ Q')
      (n : Q ⟶ Q') (hsq : IsPushout k l m n),
      Stacks.AlgebraicGeometry.Space.IsThickeningHom B S hS k → Stacks.AlgebraicGeometry.Space.IsAffineHom B S hS l.hom →
      ∀ (M : Stacks.AlgebraicGeometry.Space.derivedModules B S hS Q) (K' : Stacks.AlgebraicGeometry.Space.derivedModules B S hS P'),
        Stacks.AlgebraicGeometry.Space.IsPseudoCoherentObject M → Stacks.AlgebraicGeometry.Space.IsPseudoCoherentObject K' →
        ∀ α : ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData B S hS).pull l).obj M ≅
            ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData B S hS).pull k).obj K',
          ∃ (N : Stacks.AlgebraicGeometry.Space.derivedModules B S hS Q')
            (eQ : ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData B S hS).pull n).obj N ≅ M)
            (eP' : ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData B S hS).pull m).obj N ≅ K'),
            ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData B S hS).pull l).map eQ.hom ≫ α.hom =
              ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData B S hS).compIso l n).inv.app N ≫
                eqToHom (congrArg
                  (fun g => ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData B S hS).pull g).obj N)
                  hsq.w.symm) ≫
                ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData B S hS).compIso k m).hom.app N ≫
                ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData B S hS).pull k).map eP'.hom)
    (h0DL4 : ∀ {T T' : Stacks.AlgebraicGeometry.Space.SchemesOver D.Y} (h : T ⟶ T'),
      Stacks.Thickenings.IsFiniteOrderThickening ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h.left) →
      ∀ (E' : Stacks.AlgebraicGeometry.Space.derivedModules B S hS (D.space T')) (E : Stacks.AlgebraicGeometry.Space.derivedModules B S hS (D.space T)),
        (((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackData B S hS).pull (D.relativeMap h)).obj E' ≅ E) →
        D.IsRelativelyPerfect T E → D.IsRelativelyPerfect T' E') :
    Stacks.Deformation.Artin.SatisfiesRS B S hS (Stacks.AlgebraicGeometry.Space.ComplexesSituation.complexesFunctor D) hfib :=
  Stacks.Deformation.Artin.satisfiesRS_of_satisfiesRSStar B S hS (Stacks.AlgebraicGeometry.Space.ComplexesSituation.complexesFunctor D) hfib
    (Stacks.AlgebraicGeometry.Space.ComplexesSituation.satisfiesRSStar_complexesFunctor D hfib h0DLG h07W3 h0DL7 h0DL4)

end AlgebraicGeometry.Space.ComplexesSituation

end
