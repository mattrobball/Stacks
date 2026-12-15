module

public import StacksCore.Tactic.StacksAttribute
public import StacksFrontier.AlgebraicGeometry.Spaces.Thickenings.LiftDifferenceSection

/-!
# The two comorphisms agree on the functions read from the base, in inverse-image form

Let `Z ⊂ X` be a thickening of algebraic spaces over a scheme `S`, let `W₀ ⊆ W` be a closed
subspace of a second algebraic space, let `p : W ⟶ T` be a morphism to an **arbitrary** third
space and let `c, c' : X ⟶ W` be two morphisms with `c ≫ p = c' ≫ p` — when `T = X` and `p` is
a projection, two sections of `p` — whose restrictions to the thickening are one and the same
morphism `e₀ ≫ j`.

`StacksFrontier/AlgebraicGeometry/Spaces/Thickenings/LiftDifferenceSection.lean` proves that their
comorphisms read through the thickening agree after the **direct-image** form
`p^♯ : 𝒪_X ⟶ p_*𝒪_W` of the comorphism of `p`.  This file reads that agreement in the two
**inverse-image** forms the descent of
`StacksFrontier/AlgebraicGeometry/Spaces/LiftDifferenceDescent.lean` consumes:

* after `p^♯ : p^{-1}𝒪_X ⟶ 𝒪_W`, on the small étale site of `W`;
* after `j^{-1}(p^♯)`, on the small étale site of `W₀`, for the two transported comorphisms of
  `StacksFrontier/AlgebraicGeometry/Spaces/Thickenings/LiftDifferenceRestrictedTarget.lean`.

Both readings are the same statement transposed along a ring-level adjunction `f^{-1} ⊣ f_*`,
which is a bijection; no full faithfulness and no comparison of iterated inverse images is used.
The second reading is what says that the descended difference of the two comorphisms kills the
functions read from the base, which is what makes it a derivation *over the base* and hence a
map out of the relative differentials.

## Main results

* `Stacks.Sheaves.ToposPushforward.comp_eq_of_ringUnit_comp_map_eq`: two morphisms out of an
  inverse image of a sheaf of rings agree as soon as their direct images agree after the unit.
* `AlgebraicGeometry.Space.structureSharp_comp_map_structureSharpThroughThickeningAt'` and
  `AlgebraicGeometry.Space.structureSharp_comp_map_structureSharpThroughThickeningAt_eq'`: the
  two direct-image statements of
  `StacksFrontier/AlgebraicGeometry/Spaces/Thickenings/LiftDifferenceSection.lean` **at an
  arbitrary target `T` for `p`**, which that file states only for `T = X`.
* `structureSharpRingInverseImage_comp_structureSharpThroughThickeningAt_eq'`:
  **the two comorphisms agree after `p^♯ : p^{-1}𝒪_T ⟶ 𝒪_W`.**
* `inverseImage_structureSharpRingInverseImage_comp_restrictedSharpThroughThickening_eq'`:
  **the two transported comorphisms agree after `j^{-1}(p^♯)`.**
* `AlgebraicGeometry.Space.structureSharpRingInverseImage_comp_structureSharpThroughThickeningAt_eq`
  and
  `inverseImage_structureSharpRingInverseImage_comp_restrictedSharpThroughThickening_eq`:
  those two statements at `T = X`, where the target of `p` is the source of `c` and `c'`.

## Implementation notes

`LiftDifferenceSection.lean` states its two direct-image lemmas in the configuration of a
groupoid, where the target of `p` is the source `X` of `c` and `c'`.  Descending the difference
of two lifts of a morphism *over a base* needs them where the target is a third space, so the
primed variants above restate them there.  Nothing in either proof depends on the
identification: both rest on `AlgebraicGeometry.Space.structureSharpThroughThickening_comp`,
which `LiftDifferenceSection.lean` already proves for `f : X ⟶ W` and `g : W ⟶ V` with `V`
arbitrary.  When that file's `Section` namespace is itself generalized the primed names should
be removed in favour of the plain ones.

The two inverse-image statements are carried twice for the same reason, and the unprimed pair is
the one to keep byte-identical: it is the pair this file has always exported at `T = X`, and the
primed pair generalizes it.  Consumers that descend a lift over a base want the primed names;
the unprimed ones remain for the groupoid configuration.

## References

* [Stacks Project, Tag 0618](https://stacks.math.columbia.edu/tag/0618)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 0CKE](https://stacks.math.columbia.edu/tag/0CKE)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open Stacks.Sheaves.ToposPullback Stacks.Sheaves.ToposPushforward

namespace Stacks.Sheaves.ToposPushforward

universe ww vv uu vv' uu'

/-- **Two morphisms out of an inverse image of a sheaf of rings agree as soon as their direct
images agree after the unit of `f^{-1} ⊣ f_*`.**  The transpose along the ring-level adjunction
of a morphism out of `f^{-1}O` is the unit followed by the direct image, and transposition is a
bijection. -/
theorem comp_eq_of_ringUnit_comp_map_eq {Cc : Type uu} [Category.{vv} Cc]
    {Dd : Type uu'} [Category.{vv'} Dd]
    {Jc : GrothendieckTopology Cc} {Kc : GrothendieckTopology Dd}
    [Jc.HasSheafCompose (CategoryTheory.forget RingCat.{ww})]
    [Kc.HasSheafCompose (CategoryTheory.forget RingCat.{ww})]
    (f : MorphismOfTopoi (Sheaf Jc (Type ww)) (Sheaf Kc (Type ww)))
    (O : Sheaf Kc RingCat.{ww}) {T : Sheaf Jc RingCat.{ww}}
    {φ₁ φ₂ : inverseImageRingSheaf f O ⟶ T}
    (h : ringUnit f O ≫ (pushforwardRingFunctor f).map φ₁ =
      ringUnit f O ≫ (pushforwardRingFunctor f).map φ₂) :
    φ₁ = φ₂ :=
  ((ringImageAdjunction f).homEquiv O T).injective
    ((ringImageAdjunction_homEquiv_apply f O T φ₁).trans
      (h.trans (ringImageAdjunction_homEquiv_apply f O T φ₂).symm))

end Stacks.Sheaves.ToposPushforward

namespace AlgebraicGeometry.Space

universe u

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X W : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (Z : Stacks.AlgebraicGeometry.Space.ClosedSubspaces B S hS X.obj)

-- The target of `p` in the primed, generalized statements of this file.  It is declared on its
-- own line so that the section's own variable block stays exactly as the unprimed statements --
-- the ones the base carries -- were written against.
variable {T : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}

/-- Two members of a family of morphisms at equal indices agree after transport.  The same
helper is `private` in
`StacksFrontier/AlgebraicGeometry/Spaces/Thickenings/LiftDifferenceSection.lean`, hence
inaccessible here. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.family_congr_target {Cc : Type*} [Category Cc] {io : Type*} {A : Cc}
    (R : io → Cc) (F : ∀ k, A ⟶ R k) {k k' : io} (e : k = k') {D : Cc} (q : R k = D)
    (q' : R k' = D) : F k ≫ eqToHom q = F k' ≫ eqToHom q' := by
  cases e; rfl

/-- **The comorphism of `c : X ⟶ W`, read through the thickening and then along a morphism
`p : W ⟶ T` to an arbitrary target, is the comorphism of the composite `c ≫ p`.**

This is `AlgebraicGeometry.Space.structureSharp_comp_map_structureSharpThroughThickeningAt` with
the target of `p` freed from the source `X` of `c`: there the target of `p` is forced to be `X`,
which is the configuration of a groupoid, while the descent of a lift over a base needs a third
space.  The proof is word for word the same one, because the functoriality
`AlgebraicGeometry.Space.structureSharpThroughThickening_comp` it rests on is already stated at
an arbitrary target. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.structureSharp_comp_map_structureSharpThroughThickeningAt' (c : X ⟶ W) (p : W ⟶ T)
    (κ : (⟨Z.val.toFunctor, Z.property.1⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) ⟶ W)
    (h : Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS X Z ≫ c = κ) :
    (Stacks.AlgebraicGeometry.Space.structureSharp B S hS p ≫
        (pushforwardRingFunctor (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU B S hS p)).map
          (Stacks.AlgebraicGeometry.Space.structureSharpThroughThickeningAt B S hS Z c κ h)) ≫
        Stacks.AlgebraicGeometry.Space.pushforwardRingSheafCompHom B S hS κ p
          (Stacks.AlgebraicGeometry.Space.structureRingSheafInverseImage B S hS (Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS X Z)) =
      Stacks.AlgebraicGeometry.Space.structureSharpThroughThickeningAt B S hS Z (c ≫ p) (κ ≫ p)
        ((Category.assoc _ _ _).symm.trans (congrArg (fun m => m ≫ p) h)) := by
  cases h
  have e1 : Stacks.AlgebraicGeometry.Space.structureSharpThroughThickeningAt B S hS Z c
        (Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS X Z ≫ c) rfl =
      Stacks.AlgebraicGeometry.Space.structureSharpThroughThickening B S hS Z c := Category.comp_id _
  have e2 : Stacks.AlgebraicGeometry.Space.structureSharpThroughThickeningAt B S hS Z (c ≫ p)
        ((Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS X Z ≫ c) ≫ p)
        ((Category.assoc _ _ _).symm.trans
          (congrArg (fun m => m ≫ p) (rfl : Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS X Z ≫ c =
            Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS X Z ≫ c))) =
      Stacks.AlgebraicGeometry.Space.structureSharpThroughThickening B S hS Z (c ≫ p) := Category.comp_id _
  rw [e1]
  exact (Category.assoc _ _ _).trans
    ((Stacks.AlgebraicGeometry.Space.structureSharpThroughThickening_comp B S hS Z c p).trans e2.symm)

/-- **Two morphisms agreeing on the thickening and agreeing after a morphism `p : W ⟶ T` to an
arbitrary target have the same comorphism read through the thickening**, after the comorphism of
`p`.

This is `AlgebraicGeometry.Space.structureSharp_comp_map_structureSharpThroughThickeningAt_eq`
with the target of `p` freed from the source `X` of `c` and `c'`.  Both sides, composed with the
invertible comparison of iterated direct images, are the comorphism of `c ≫ p` resp. `c' ≫ p`
read through the thickening, and those two indices are equal by `hcc`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.structureSharp_comp_map_structureSharpThroughThickeningAt_eq' (c c' : X ⟶ W)
    (p : W ⟶ T) (κ : (⟨Z.val.toFunctor, Z.property.1⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) ⟶ W)
    (h : Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS X Z ≫ c = κ)
    (h' : Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS X Z ≫ c' = κ) (hcc : c ≫ p = c' ≫ p) :
    Stacks.AlgebraicGeometry.Space.structureSharp B S hS p ≫
        (pushforwardRingFunctor (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU B S hS p)).map
          (Stacks.AlgebraicGeometry.Space.structureSharpThroughThickeningAt B S hS Z c κ h) =
      Stacks.AlgebraicGeometry.Space.structureSharp B S hS p ≫
        (pushforwardRingFunctor (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU B S hS p)).map
          (Stacks.AlgebraicGeometry.Space.structureSharpThroughThickeningAt B S hS Z c' κ h') := by
  have hK := Stacks.AlgebraicGeometry.Space.pushforwardRingSheafCompHom_comp_inv B S hS κ p
    (Stacks.AlgebraicGeometry.Space.structureRingSheafInverseImage B S hS (Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS X Z))
  have hfam := Stacks.AlgebraicGeometry.Space.family_congr_target
    (fun k : X ⟶ T => pullbackRingSheaf.{u, u, u, u + 1, u, u + 1}
      (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS T.obj)
      (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU B S hS (Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS X Z ≫ k)).pushforward
      (Stacks.AlgebraicGeometry.Space.structureRingSheafInverseImage B S hS (Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS X Z)))
    (fun k => Stacks.AlgebraicGeometry.Space.structureSharpThroughThickening B S hS Z k) hcc
    (congrArg (fun n : (⟨Z.val.toFunctor, Z.property.1⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) ⟶ T =>
      pullbackRingSheaf.{u, u, u, u + 1, u, u + 1} (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS T.obj)
        (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU B S hS n).pushforward
        (Stacks.AlgebraicGeometry.Space.structureRingSheafInverseImage B S hS (Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS X Z)))
      ((Category.assoc _ _ _).symm.trans (congrArg (fun m => m ≫ p) h)))
    (congrArg (fun n : (⟨Z.val.toFunctor, Z.property.1⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) ⟶ T =>
      pullbackRingSheaf.{u, u, u, u + 1, u, u + 1} (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS T.obj)
        (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU B S hS n).pushforward
        (Stacks.AlgebraicGeometry.Space.structureRingSheafInverseImage B S hS (Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS X Z)))
      ((Category.assoc _ _ _).symm.trans (congrArg (fun m => m ≫ p) h')))
  have hstep : (Stacks.AlgebraicGeometry.Space.structureSharp B S hS p ≫
      (pushforwardRingFunctor (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU B S hS p)).map
        (Stacks.AlgebraicGeometry.Space.structureSharpThroughThickeningAt B S hS Z c κ h)) ≫
      Stacks.AlgebraicGeometry.Space.pushforwardRingSheafCompHom B S hS κ p
        (Stacks.AlgebraicGeometry.Space.structureRingSheafInverseImage B S hS (Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS X Z)) =
    (Stacks.AlgebraicGeometry.Space.structureSharp B S hS p ≫
      (pushforwardRingFunctor (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU B S hS p)).map
        (Stacks.AlgebraicGeometry.Space.structureSharpThroughThickeningAt B S hS Z c' κ h')) ≫
      Stacks.AlgebraicGeometry.Space.pushforwardRingSheafCompHom B S hS κ p
        (Stacks.AlgebraicGeometry.Space.structureRingSheafInverseImage B S hS (Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS X Z)) := by
    rw [Stacks.AlgebraicGeometry.Space.structureSharp_comp_map_structureSharpThroughThickeningAt',
      Stacks.AlgebraicGeometry.Space.structureSharp_comp_map_structureSharpThroughThickeningAt']
    exact hfam
  exact Stacks.AlgebraicGeometry.Space.cancel_right_of_comp_id _ _ _ _ hK hstep

/-- **The two comorphisms of two morphisms agreeing on the thickening and over `p` agree after
the inverse-image form `p^♯ : p^{-1}𝒪_T ⟶ 𝒪_W` of the comorphism of `p`.**

`AlgebraicGeometry.Space.structureSharp_comp_map_structureSharpThroughThickeningAt_eq'` is the
same equation after the direct-image form `p^♯ : 𝒪_T ⟶ p_*𝒪_W`, and the two forms are adjunct
by `AlgebraicGeometry.Space.ringUnit_comp_map_structureSharpRingInverseImage`; the transposition
along `p^{-1} ⊣ p_*` is a bijection, so the two readings are equivalent.

The target `T` of `p` is arbitrary — in particular it need not be the source `X` of `c` and
`c'`.  `structureSharpRingInverseImage_comp_structureSharpThroughThickeningAt_eq`
is the same statement at `T = X`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.structureSharpRingInverseImage_comp_structureSharpThroughThickeningAt_eq'
    (c c' : X ⟶ W) (p : W ⟶ T)
    (κ : (⟨Z.val.toFunctor, Z.property.1⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) ⟶ W)
    (h : Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS X Z ≫ c = κ)
    (h' : Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS X Z ≫ c' = κ) (hcc : c ≫ p = c' ≫ p) :
    Stacks.AlgebraicGeometry.Space.structureSharpRingInverseImage B S hS p ≫
        Stacks.AlgebraicGeometry.Space.structureSharpThroughThickeningAt B S hS Z c κ h =
      Stacks.AlgebraicGeometry.Space.structureSharpRingInverseImage B S hS p ≫
        Stacks.AlgebraicGeometry.Space.structureSharpThroughThickeningAt B S hS Z c' κ h' := by
  have key : ∀ (d : X ⟶ W) (hd : Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS X Z ≫ d = κ),
      ringUnit (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU B S hS p) (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS T) ≫
          (pushforwardRingFunctor (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU B S hS p)).map
            (Stacks.AlgebraicGeometry.Space.structureSharpRingInverseImage B S hS p ≫
              Stacks.AlgebraicGeometry.Space.structureSharpThroughThickeningAt B S hS Z d κ hd) =
        Stacks.AlgebraicGeometry.Space.structureSharp B S hS p ≫
          (pushforwardRingFunctor (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU B S hS p)).map
            (Stacks.AlgebraicGeometry.Space.structureSharpThroughThickeningAt B S hS Z d κ hd) := by
    intro d hd
    rw [(pushforwardRingFunctor (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU B S hS p)).map_comp
      (Stacks.AlgebraicGeometry.Space.structureSharpRingInverseImage B S hS p)
      (Stacks.AlgebraicGeometry.Space.structureSharpThroughThickeningAt B S hS Z d κ hd)]
    exact Eq.trans (Category.assoc _ _ _).symm
      (congrArg (fun m => m ≫ (pushforwardRingFunctor (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU B S hS p)).map
          (Stacks.AlgebraicGeometry.Space.structureSharpThroughThickeningAt B S hS Z d κ hd))
        (Stacks.AlgebraicGeometry.Space.ringUnit_comp_map_structureSharpRingInverseImage B S hS p))
  refine comp_eq_of_ringUnit_comp_map_eq (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU B S hS p)
    (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS T) ?_
  exact (key c h).trans
    ((Stacks.AlgebraicGeometry.Space.structureSharp_comp_map_structureSharpThroughThickeningAt_eq' B S hS Z c c' p κ h h'
      hcc).trans (key c' h').symm)

/-- **The two comorphisms of two morphisms agreeing on the thickening and over `p` agree after
the inverse-image form `p^♯ : p^{-1}𝒪_X ⟶ 𝒪_W` of the comorphism of `p`.**

`AlgebraicGeometry.Space.structureSharp_comp_map_structureSharpThroughThickeningAt_eq` is the
same equation after the direct-image form `p^♯ : 𝒪_X ⟶ p_*𝒪_W`, and the two forms are adjunct
by `AlgebraicGeometry.Space.ringUnit_comp_map_structureSharpRingInverseImage`; the transposition
along `p^{-1} ⊣ p_*` is a bijection, so the two readings are equivalent. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.structureSharpRingInverseImage_comp_structureSharpThroughThickeningAt_eq
    (c c' : X ⟶ W) (p : W ⟶ X)
    (κ : (⟨Z.val.toFunctor, Z.property.1⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) ⟶ W)
    (h : Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS X Z ≫ c = κ)
    (h' : Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS X Z ≫ c' = κ) (hcc : c ≫ p = c' ≫ p) :
    Stacks.AlgebraicGeometry.Space.structureSharpRingInverseImage B S hS p ≫
        Stacks.AlgebraicGeometry.Space.structureSharpThroughThickeningAt B S hS Z c κ h =
      Stacks.AlgebraicGeometry.Space.structureSharpRingInverseImage B S hS p ≫
        Stacks.AlgebraicGeometry.Space.structureSharpThroughThickeningAt B S hS Z c' κ h' := by
  exact Stacks.AlgebraicGeometry.Space.structureSharpRingInverseImage_comp_structureSharpThroughThickeningAt_eq' B S hS Z c c' p
    κ h h' hcc

variable (W₀ : Stacks.AlgebraicGeometry.Space.ClosedSubspaces B S hS W.obj)

/-- **The two transported comorphisms on the small étale site of `W₀` agree after
`j^{-1}(p^♯)`.**  The direct image of either side after the unit of `j^{-1} ⊣ j_*` is, by the
naturality of the unit and the defining adjunction identity
`AlgebraicGeometry.Space.ringUnit_comp_map_restrictedSharpThroughThickening`, the comorphism
read through the thickening precomposed with `p^♯ : p^{-1}𝒪_T ⟶ 𝒪_W`; those agree by
`AlgebraicGeometry.Space.structureSharpRingInverseImage_comp_structureSharpThroughThickeningAt_eq'`,
and transposition is a bijection.

This is what says that the descended difference of the two comorphisms kills the functions read
from the base `T` along `p`; `T` is arbitrary.
`inverseImage_structureSharpRingInverseImage_comp_restrictedSharpThroughThickening_eq`
is the same statement at `T = X`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.inverseImage_structureSharpRingInverseImage_comp_restrictedSharpThroughThickening_eq'
    (c c' : X ⟶ W) (p : W ⟶ T)
    (e₀ : (⟨Z.val.toFunctor, Z.property.1⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) ⟶
      (⟨W₀.val.toFunctor, W₀.property.1⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS))
    (h : Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS X Z ≫ c = e₀ ≫ Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS W W₀)
    (h' : Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS X Z ≫ c' = e₀ ≫ Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS W W₀)
    (hcc : c ≫ p = c' ≫ p) :
    (inverseImageRingFunctor (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU B S hS
          (Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS W W₀))).map
          (Stacks.AlgebraicGeometry.Space.structureSharpRingInverseImage B S hS p) ≫
        Stacks.AlgebraicGeometry.Space.restrictedSharpThroughThickening B S hS Z W₀ c e₀ h =
      (inverseImageRingFunctor (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU B S hS
          (Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS W W₀))).map
          (Stacks.AlgebraicGeometry.Space.structureSharpRingInverseImage B S hS p) ≫
        Stacks.AlgebraicGeometry.Space.restrictedSharpThroughThickening B S hS Z W₀ c' e₀ h' := by
  have hnat : ringUnit (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU B S hS (Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS W W₀))
          (Stacks.AlgebraicGeometry.Space.structureRingSheafInverseImage B S hS p) ≫
        (pushforwardRingFunctor (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU B S hS
          (Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS W W₀))).map
          ((inverseImageRingFunctor (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU B S hS
            (Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS W W₀))).map
            (Stacks.AlgebraicGeometry.Space.structureSharpRingInverseImage B S hS p)) =
      Stacks.AlgebraicGeometry.Space.structureSharpRingInverseImage B S hS p ≫
        ringUnit (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU B S hS (Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS W W₀))
          (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS W) :=
    ((ringUnitNatTrans (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU B S hS
      (Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS W W₀))).naturality
      (Stacks.AlgebraicGeometry.Space.structureSharpRingInverseImage B S hS p)).symm
  have key : ∀ (d : X ⟶ W)
      (hd : Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS X Z ≫ d = e₀ ≫ Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS W W₀),
      ringUnit (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU B S hS (Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS W W₀))
            (Stacks.AlgebraicGeometry.Space.structureRingSheafInverseImage B S hS p) ≫
          (pushforwardRingFunctor (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU B S hS
            (Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS W W₀))).map
            ((inverseImageRingFunctor (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU B S hS
                (Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS W W₀))).map
                (Stacks.AlgebraicGeometry.Space.structureSharpRingInverseImage B S hS p) ≫
              Stacks.AlgebraicGeometry.Space.restrictedSharpThroughThickening B S hS Z W₀ d e₀ hd) =
        (Stacks.AlgebraicGeometry.Space.structureSharpRingInverseImage B S hS p ≫
            Stacks.AlgebraicGeometry.Space.structureSharpThroughThickeningAt B S hS Z d
              (e₀ ≫ Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS W W₀) hd) ≫
          Stacks.AlgebraicGeometry.Space.pushforwardRingSheafCompInv B S hS e₀ (Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS W W₀)
            (Stacks.AlgebraicGeometry.Space.structureRingSheafInverseImage B S hS (Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS X Z)) := by
    intro d hd
    refine Eq.trans (congrArg (fun m => ringUnit (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU B S hS
          (Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS W W₀))
          (Stacks.AlgebraicGeometry.Space.structureRingSheafInverseImage B S hS p) ≫ m)
      ((pushforwardRingFunctor (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU B S hS
        (Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS W W₀))).map_comp _ _)) ?_
    refine Eq.trans (Category.assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (fun m => m ≫
      (pushforwardRingFunctor (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU B S hS
        (Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS W W₀))).map
        (Stacks.AlgebraicGeometry.Space.restrictedSharpThroughThickening B S hS Z W₀ d e₀ hd)) hnat) ?_
    refine Eq.trans (Category.assoc _ _ _) ?_
    refine Eq.trans (congrArg (fun m => Stacks.AlgebraicGeometry.Space.structureSharpRingInverseImage B S hS p ≫ m)
      (Stacks.AlgebraicGeometry.Space.ringUnit_comp_map_restrictedSharpThroughThickening B S hS Z W₀ d e₀ hd)) ?_
    exact (Category.assoc _ _ _).symm
  refine comp_eq_of_ringUnit_comp_map_eq (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU B S hS
    (Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS W W₀)) (Stacks.AlgebraicGeometry.Space.structureRingSheafInverseImage B S hS p) ?_
  refine (key c h).trans (Eq.trans ?_ (key c' h').symm)
  exact congrArg (fun m => m ≫ Stacks.AlgebraicGeometry.Space.pushforwardRingSheafCompInv B S hS e₀
      (Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS W W₀)
      (Stacks.AlgebraicGeometry.Space.structureRingSheafInverseImage B S hS (Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS X Z)))
    (Stacks.AlgebraicGeometry.Space.structureSharpRingInverseImage_comp_structureSharpThroughThickeningAt_eq' B S hS Z c c' p
      (e₀ ≫ Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS W W₀) h h' hcc)

/-- **The two transported comorphisms on the small étale site of `W₀` agree after
`j^{-1}(p^♯)`.**  The direct image of either side after the unit of `j^{-1} ⊣ j_*` is, by the
naturality of the unit and the defining adjunction identity
`AlgebraicGeometry.Space.ringUnit_comp_map_restrictedSharpThroughThickening`, the comorphism
read through the thickening precomposed with `p^♯ : p^{-1}𝒪_X ⟶ 𝒪_W`; those agree by
`AlgebraicGeometry.Space.structureSharpRingInverseImage_comp_structureSharpThroughThickeningAt_eq`,
and transposition is a bijection.

This is what says that the descended difference of the two comorphisms kills the functions read
from `X` along `p`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.inverseImage_structureSharpRingInverseImage_comp_restrictedSharpThroughThickening_eq
    (c c' : X ⟶ W) (p : W ⟶ X)
    (e₀ : (⟨Z.val.toFunctor, Z.property.1⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) ⟶
      (⟨W₀.val.toFunctor, W₀.property.1⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS))
    (h : Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS X Z ≫ c = e₀ ≫ Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS W W₀)
    (h' : Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS X Z ≫ c' = e₀ ≫ Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS W W₀)
    (hcc : c ≫ p = c' ≫ p) :
    (inverseImageRingFunctor (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU B S hS
          (Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS W W₀))).map
          (Stacks.AlgebraicGeometry.Space.structureSharpRingInverseImage B S hS p) ≫
        Stacks.AlgebraicGeometry.Space.restrictedSharpThroughThickening B S hS Z W₀ c e₀ h =
      (inverseImageRingFunctor (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU B S hS
          (Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS W W₀))).map
          (Stacks.AlgebraicGeometry.Space.structureSharpRingInverseImage B S hS p) ≫
        Stacks.AlgebraicGeometry.Space.restrictedSharpThroughThickening B S hS Z W₀ c' e₀ h' := by
  exact Stacks.AlgebraicGeometry.Space.inverseImage_structureSharpRingInverseImage_comp_restrictedSharpThroughThickening_eq'
    B S hS Z W₀ c c' p e₀ h h' hcc

end AlgebraicGeometry.Space

end
