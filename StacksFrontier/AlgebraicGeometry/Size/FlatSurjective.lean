module

public import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.FaithfullyFlatSections
public import StacksFrontier.AlgebraicGeometry.Size.Monomorphism
public import StacksFrontier.AlgebraicGeometry.Size.OpenCover
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Size of the target of a flat surjective morphism of schemes

A flat surjective morphism `f : W ⟶ V` of schemes satisfies
`size V ≤ max (2 ^ #W) (2 ^ size W)`, and hence `size V < κ` whenever `size W < κ` for a strong
prelimit cardinal `κ`.

## Main results

* `AlgebraicGeometry.Flat.injective_stalkMap`: the stalk maps of a flat morphism are injective.
* `AlgebraicGeometry.Scheme.Hom.injective_app_of_flat_of_surjective`: a flat surjective
  morphism is injective on sections over any open of the target.
* `AlgebraicGeometry.Scheme.sections_restrict_injective_of_cover`: restriction of sections to
  the members of an arbitrary open cover is injective.
* `AlgebraicGeometry.Scheme.mk_sections_le_two_pow_size`: `#Γ(X, U) ≤ 2 ^ size X` for an
  arbitrary, not necessarily affine, open `U`.
* `AlgebraicGeometry.Scheme.size_le_of_isOpenImmersion`: `size X ≤ size Y` for an open
  immersion `X ⟶ Y`.
* `AlgebraicGeometry.Scheme.size_le_of_flat_of_surjective`:
  `size V ≤ max (2 ^ #W) (2 ^ size W)`.
* `AlgebraicGeometry.Scheme.size_le_two_pow_two_pow_size_of_flat_of_surjective`: the coarser
  uniform form `size V ≤ 2 ^ 2 ^ size W`.
* `AlgebraicGeometry.Scheme.max_two_pow_mk_two_pow_size_lt_of_isStrongPrelimit` and
  `AlgebraicGeometry.Scheme.size_lt_of_flat_of_surjective_of_isStrongPrelimit`: if
  `size W < κ` for a strong prelimit cardinal `κ`, then this bound, and so `size V`, is below `κ`.
-/

namespace Stacks
@[expose] public section

open _root_.Cardinal CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry
open scoped _root_.AlgebraicGeometry

/-! ### Injectivity on sections -/

/-- The stalk maps `𝒪_{Y, f x} ⟶ 𝒪_{X, x}` of a flat morphism of schemes are injective. -/
theorem Flat.injective_stalkMap {X Y : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ Y) [AlgebraicGeometry.Flat f] (x : X) :
    Function.Injective (f.stalkMap x).hom := by
  algebraize [(f.stalkMap x).hom]
  have : Module.FaithfullyFlat (Y.presheaf.stalk (f.base x)) (X.presheaf.stalk x) :=
    @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
      (AlgebraicGeometry.Flat.stalkMap f x) (f.toLRSHom.prop x)
  exact ‹RingHom.FaithfullyFlat _›.injective

/-- Two sections of `Y` over an open `U` which have the same germ at the image of every point
of `X` are equal, provided `f : X ⟶ Y` is surjective. -/
private theorem eq_of_germ_eq_of_surjective {X Y : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ Y) [AlgebraicGeometry.Surjective f]
    (U : Y.Opens) {s t : Γ(Y, U)}
    (h : ∀ (x : X) (hx : f.base x ∈ U),
      Y.presheaf.germ U (f.base x) hx s = Y.presheaf.germ U (f.base x) hx t) :
    s = t := by
  refine TopCat.Presheaf.section_ext (C := CommRingCat) ⟨Y.presheaf, Y.IsSheaf⟩ U s t
    fun y hy => ?_
  obtain ⟨x, rfl⟩ := f.surjective y
  exact h x hy

/-- For `f : X ⟶ Y` flat and surjective and `U` an open of `Y`, the map
`Γ(Y, U) → Γ(X, f ⁻¹ᵁ U)` is injective. -/
alias Scheme.Hom.injective_app_of_flat_of_surjective :=
  AlgebraicGeometry.Scheme.Hom.app_injective_of_flat_of_surjective

/-! ### Sections over an arbitrary open -/

/-- If a family of opens `U i ≤ V` covers `V`, then the restriction map
`Γ(X, V) → Π i, Γ(X, U i)` is injective. -/
theorem Scheme.sections_restrict_injective_of_cover (X : AlgebraicGeometry.Scheme.{u}) {ι : Type u}
    (U : ι → X.Opens) (V : X.Opens) (hle : ∀ i, U i ≤ V) (hcov : ∀ x ∈ V, ∃ i, x ∈ U i) :
    Function.Injective
      (fun (s : Γ(X, V)) (i : ι) => X.presheaf.map (op (homOfLE (hle i))) s) :=
  fun _ _ h => X.IsSheaf.section_ext fun p hp =>
    (hcov p hp).elim fun i hpi => ⟨U i, hle i, hpi, congrFun h i⟩

/-- The sections of a scheme `X` over an arbitrary, not necessarily affine, open `U` number at
most `2 ^ size X`. -/
theorem Scheme.mk_sections_le_two_pow_size (X : AlgebraicGeometry.Scheme.{u}) (U : X.Opens) :
    #Γ(X, U) ≤ 2 ^ (size X) := by
  have hcov : ∀ x ∈ U, ∃ A : {A : X.affineOpens // A.val ≤ U}, x ∈ (A.val.val : X.Opens) :=
    fun x hx => by
      obtain ⟨A, hA, hxA, hsub⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset (X := X) (x := x) hx
      exact ⟨⟨⟨A, hA⟩, hsub⟩, hxA⟩
  refine (mk_le_of_injective
    ((sections_restrict_injective_of_cover X _ U (fun A => A.property) hcov))).trans ?_
  rw [mk_pi]
  refine (Cardinal.prod_le_prod _ (fun _ => (size X))
    fun A : {A : X.affineOpens // A.val ≤ U} => (mk_sections_le_size X A.val)).trans ?_
  rw [Cardinal.prod_const']
  calc (size X) ^ #{A : X.affineOpens // A.val ≤ U}
      ≤ (size X) ^ (size X) :=
        power_le_power_left (aleph0_pos.trans_le ((aleph0_le_size X))).ne'
          ((mk_subtype_le _).trans ((mk_affineOpens_le_size X)))
    _ ≤ (2 ^ (size X)) ^ (size X) := power_le_power_right (cantor _).le
    _ = 2 ^ ((size X) * (size X)) := (power_mul ..).symm
    _ = 2 ^ (size X) := by rw [mul_eq_self (aleph0_le_size X)]

/-- The size of the source of an open immersion is at most the size of its target. -/
theorem Scheme.size_le_of_isOpenImmersion {X Y : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ Y) [AlgebraicGeometry.IsOpenImmersion f] :
    (size X) ≤ (size Y) :=
  (Scheme.size_congr f.isoOpensRange).trans_le ((size_coe_opens_le Y f.opensRange))

/-! ### The size bound -/

/-- The target of a flat surjective morphism of schemes `f : W ⟶ V` satisfies
`size V ≤ max (2 ^ #W) (2 ^ size W)`. -/
theorem Scheme.size_le_of_flat_of_surjective {W V : AlgebraicGeometry.Scheme.{u}} (f : W ⟶ V) [AlgebraicGeometry.Flat f]
    [AlgebraicGeometry.Surjective f] :
    (size V) ≤ max (2 ^ #(W : Type u)) (2 ^ (size W)) :=
  Scheme.size_le_of_bounds
    (le_max_of_le_right ((aleph0_le_size W).trans (cantor _).le))
    (le_max_of_le_left ((mk_affineOpens_le_two_pow V).trans
      (power_le_power_left two_ne_zero (mk_le_of_surjective f.surjective))))
    fun A => le_max_of_le_right
      ((mk_le_of_injective ((Hom.injective_app_of_flat_of_surjective f A.val))).trans
        ((mk_sections_le_two_pow_size W _)))

/-- The target of a flat surjective morphism of schemes `f : W ⟶ V` satisfies
`size V ≤ 2 ^ 2 ^ size W`. -/
theorem Scheme.size_le_two_pow_two_pow_size_of_flat_of_surjective {W V : AlgebraicGeometry.Scheme.{u}} (f : W ⟶ V)
    [AlgebraicGeometry.Flat f] [AlgebraicGeometry.Surjective f] :
    (size V) ≤ (2 : Cardinal.{u}) ^ (2 : Cardinal.{u}) ^ (size W) :=
  (Scheme.size_le_of_flat_of_surjective f).trans <| max_le
    (power_le_power_left two_ne_zero (mk_le_two_pow_size W))
    (power_le_power_left two_ne_zero (cantor _).le)

/-- If `size W < κ` for a strong prelimit cardinal `κ`, then `max (2 ^ #W) (2 ^ size W) < κ`. -/
theorem Scheme.max_two_pow_mk_two_pow_size_lt_of_isStrongPrelimit {κ : Cardinal.{u}}
    (hsl : Cardinal.IsStrongPrelimit κ) {W : AlgebraicGeometry.Scheme.{u}} (hW : (size W) < κ) :
    max (2 ^ #(W : Type u)) (2 ^ (size W)) < κ :=
  max_lt (hsl ((mk_le_two_pow_size W).trans_lt (hsl hW))) (hsl hW)

/-- If `f : W ⟶ V` is a flat surjective morphism of schemes and `size W < κ` for a strong prelimit
cardinal `κ`, then `size V < κ`. -/
theorem Scheme.size_lt_of_flat_of_surjective_of_isStrongPrelimit {κ : Cardinal.{u}}
    (hsl : Cardinal.IsStrongPrelimit κ) {W V : AlgebraicGeometry.Scheme.{u}} (f : W ⟶ V) [AlgebraicGeometry.Flat f] [AlgebraicGeometry.Surjective f]
    (hW : (size W) < κ) :
    (size V) < κ :=
  (Scheme.size_le_of_flat_of_surjective f).trans_lt
    (Scheme.max_two_pow_mk_two_pow_size_lt_of_isStrongPrelimit hsl hW)

end AlgebraicGeometry

end
end Stacks
