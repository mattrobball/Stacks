module

public import Mathlib.CategoryTheory.Limits.VanKampen
public import StacksFrontier.CategoryTheory.Limits.UniqueLiftingAlongPullback
import StacksCore.Tactic.EgaSgaAttribute

/-!
# Base change of a universal colimit

Let `c` be a cocone over a diagram `G : I ⥤ C` in a category with pullbacks, and let
`g : X ⟶ c.pt` be a morphism into its vertex. Base changing the members of `c` along `g` gives
a diagram `j ↦ G j ×_{c.pt} X` with a cocone of vertex `X`. When `c` is a universal colimit
(`CategoryTheory.Limits.IsUniversalColimit`), that cocone is again a colimit.

Consequently a morphism `α : X ⟶ Y` over `c.pt` is an isomorphism as soon as each of its base
changes along the members of `c` is one: it is then the morphism of colimits induced by a natural
isomorphism of diagrams.

## Main definitions

* `CategoryTheory.Limits.Cocone.pullbackDiagram`: the diagram `j ↦ G j ×_{c.pt} X`.
* `CategoryTheory.Limits.Cocone.pullbackCocone`: its cocone of vertex `X`.

## Main results

* `CategoryTheory.Limits.IsUniversalColimit.nonempty_isColimit_pullbackCocone`: the base change
  of a universal colimit is a colimit.
* `CategoryTheory.Limits.IsUniversalColimit.isIso_of_isIso_pullbackMap`: a morphism over the
  vertex of a universal colimit is an isomorphism when all its base changes along the members
  of the colimit are.
-/

namespace Stacks
@[expose] public section

open _root_.CategoryTheory

namespace CategoryTheory.Limits
open scoped _root_.CategoryTheory.Limits

universe v u w w'

section General

variable {C : Type u} [Category.{v} C] {I : Type w} [Category.{w'} I] [Limits.HasPullbacks C]
  {G : I ⥤ C}

/-- The member at `j` of a cocone, as a morphism into its vertex. -/
abbrev Cocone.leg (c : Limits.Cocone G) (j : I) : G.obj j ⟶ c.pt := c.ι.app j

/-- The diagram of base changes of the members of a cocone `c` along a morphism `g` into its
vertex. -/
@[simps, sga "4 I 2.5"]
noncomputable abbrev Cocone.pullbackDiagram (c : Limits.Cocone G) {X : C} (g : X ⟶ c.pt) : I ⥤ C where
  obj j := Limits.pullback ((leg c j)) g
  map {j k} f := Limits.pullback.map ((leg c j)) g ((leg c k)) g (G.map f) (𝟙 X) (𝟙 c.pt)
    (by simp) (by simp)
  map_id j := by
    apply Limits.pullback.hom_ext <;> simp [Limits.pullback.map]
  map_comp f f' := by
    apply Limits.pullback.hom_ext <;> simp [Limits.pullback.map]

/-- The cocone of vertex `X` over the diagram of base changes of the members of `c` along `g`. -/
@[simps]
noncomputable def Cocone.pullbackCocone (c : Limits.Cocone G) {X : C} (g : X ⟶ c.pt) :
    Limits.Cocone ((pullbackDiagram c g)) where
  pt := X
  ι :=
    { app := fun j ↦ Limits.pullback.snd ((leg c j)) g
      naturality := fun j k f ↦ by
        simp [Limits.pullback.map] }

/-- The first projections of the base changes, a morphism of diagrams to `G`. -/
@[simps]
noncomputable def Cocone.pullbackFst (c : Limits.Cocone G) {X : C} (g : X ⟶ c.pt) :
    (pullbackDiagram c g) ⟶ G where
  app j := Limits.pullback.fst ((leg c j)) g
  naturality j k f := by
    simp [Limits.pullback.map]

/-- The transition squares of the diagram of base changes are cartesian. -/
@[ega "I 3.3.9" "Objectwise transitivity"]
theorem Cocone.isPullback_pullbackDiagram_map (c : Limits.Cocone G) {X : C} (g : X ⟶ c.pt)
    {j k : I} (f : j ⟶ k) :
    IsPullback (((pullbackDiagram c g)).map f) (Limits.pullback.fst ((leg c j)) g)
      (Limits.pullback.fst ((leg c k)) g) (G.map f) := by
  change IsPullback (Limits.pullback.map ((leg c j)) g ((leg c k)) g (G.map f) (𝟙 X) (𝟙 c.pt)
    (by simp) (by simp)) (Limits.pullback.fst ((leg c j)) g) (Limits.pullback.fst ((leg c k)) g) (G.map f)
  have h₁ : Limits.pullback.map ((leg c j)) g ((leg c k)) g (G.map f) (𝟙 X) (𝟙 c.pt)
      (by simp) (by simp) ≫ Limits.pullback.snd ((leg c k)) g = Limits.pullback.snd ((leg c j)) g := by
    simp [Limits.pullback.map]
  have hout : IsPullback (Limits.pullback.map ((leg c j)) g ((leg c k)) g (G.map f) (𝟙 X) (𝟙 c.pt)
      (by simp) (by simp) ≫ Limits.pullback.snd ((leg c k)) g) (Limits.pullback.fst ((leg c j)) g) g
      (G.map f ≫ (leg c k)) := by
    rw [h₁, c.w f]
    exact (IsPullback.of_hasPullback ((leg c j)) g).flip
  exact IsPullback.of_right hout (Limits.pullback.lift_fst _ _ _)
    (IsPullback.of_hasPullback ((leg c k)) g).flip

/-- The transition maps of the diagram of base changes lie over the transition maps of `G`. -/
@[reassoc]
theorem Cocone.pullbackDiagram_map_fst (c : Limits.Cocone G) {X : C} (g : X ⟶ c.pt)
    {j k : I} (f : j ⟶ k) :
    ((pullbackDiagram c g)).map f ≫ Limits.pullback.fst ((leg c k)) g =
      Limits.pullback.fst ((leg c j)) g ≫ G.map f :=
  ((isPullback_pullbackDiagram_map c g f)).w

/-- **The base change of a universal colimit is a colimit.** If `c` is a universal colimit and
`g : X ⟶ c.pt`, then `X` is the colimit of the base changes `G j ×_{c.pt} X`. -/
theorem IsUniversalColimit.nonempty_isColimit_pullbackCocone {c : Limits.Cocone G}
    (hc : IsUniversalColimit c) {X : C} (g : X ⟶ c.pt) :
    Nonempty (Limits.IsColimit ((Limits.Cocone.pullbackCocone c g))) := by
  refine hc ((Limits.Cocone.pullbackCocone c g)) ((Limits.Cocone.pullbackFst c g)) g ?_
    (fun _ _ f ↦ (Limits.Cocone.isPullback_pullbackDiagram_map c g f))
    fun j ↦ (IsPullback.of_hasPullback ((Limits.Cocone.leg c j)) g).flip
  ext j
  simp [Limits.pullback.condition, Cocone.pullbackCocone, Cocone.pullbackFst]

/-- **Isomorphisms are detected after base change to the members of a universal colimit.** Let
`c` be a universal colimit and let `α : X ⟶ Y` be a morphism over `c.pt`. If the morphism
`G j ×_{c.pt} X ⟶ G j ×_{c.pt} Y` induced by `α` is an isomorphism for every `j`, then `α` is an
isomorphism. -/
theorem IsUniversalColimit.isIso_of_isIso_pullbackMap {c : Limits.Cocone G}
    (hc : IsUniversalColimit c) {X Y : C} (x : X ⟶ c.pt) (y : Y ⟶ c.pt) (α : X ⟶ Y)
    (hα : α ≫ y = x)
    (h : ∀ j, IsIso (Limits.pullback.map ((Limits.Cocone.leg c j)) x ((Limits.Cocone.leg c j)) y (𝟙 _) α (𝟙 c.pt) (by simp)
      (by simp [hα]))) :
    IsIso α := by
  obtain ⟨hx⟩ := IsUniversalColimit.nonempty_isColimit_pullbackCocone hc x
  obtain ⟨hy⟩ := IsUniversalColimit.nonempty_isColimit_pullbackCocone hc y
  let θ : (Limits.Cocone.pullbackDiagram c x) ⟶ (Limits.Cocone.pullbackDiagram c y) :=
    { app := fun j ↦ Limits.pullback.map ((Limits.Cocone.leg c j)) x ((Limits.Cocone.leg c j)) y (𝟙 _) α (𝟙 c.pt) (by simp)
        (by simp [hα])
      naturality := fun j k f ↦ by
        apply Limits.pullback.hom_ext <;> simp only [Limits.pullback.map,
          Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_snd, Limits.pullback.lift_fst_assoc,
          Limits.pullback.lift_snd_assoc, Category.comp_id] }
  have : ∀ j, IsIso (θ.app j) := h
  have : IsIso θ := NatIso.isIso_of_isIso_app θ
  have key : (Limits.IsColimit.coconePointsIsoOfNatIso hx hy (asIso θ)).hom = α :=
    hx.hom_ext fun j ↦ (Limits.IsColimit.comp_coconePointsIsoOfNatIso_hom hx hy (asIso θ) j).trans
      (Limits.pullback.lift_snd _ _ _)
  exact key ▸ Iso.isIso_hom _

/-- **Two objects over the vertex of a universal colimit are isomorphic when their base changes
are, compatibly.** If `c` is a universal colimit and the diagrams of base changes of
`x : X ⟶ c.pt` and `y : Y ⟶ c.pt` are isomorphic over `G`, then `X ≅ Y` over `c.pt`. -/
theorem IsUniversalColimit.exists_iso_of_pullbackDiagram_iso {c : Limits.Cocone G}
    (hc : IsUniversalColimit c) {X Y : C} (x : X ⟶ c.pt) (y : Y ⟶ c.pt)
    (Θ : (Limits.Cocone.pullbackDiagram c x) ≅ (Limits.Cocone.pullbackDiagram c y))
    (hΘ : ∀ j, Θ.hom.app j ≫ Limits.pullback.fst ((Limits.Cocone.leg c j)) y = Limits.pullback.fst ((Limits.Cocone.leg c j)) x) :
    ∃ e : X ≅ Y, e.hom ≫ y = x := by
  obtain ⟨hx⟩ := IsUniversalColimit.nonempty_isColimit_pullbackCocone hc x
  obtain ⟨hy⟩ := IsUniversalColimit.nonempty_isColimit_pullbackCocone hc y
  refine ⟨Limits.IsColimit.coconePointsIsoOfNatIso hx hy Θ, hx.hom_ext fun j ↦ ?_⟩
  refine (Limits.IsColimit.comp_coconePointsIsoOfNatIso_hom_assoc hx hy Θ j y).trans ?_
  change Θ.hom.app j ≫ Limits.pullback.snd ((Limits.Cocone.leg c j)) y ≫ y = Limits.pullback.snd ((Limits.Cocone.leg c j)) x ≫ x
  rw [← Limits.pullback.condition, ← Category.assoc, hΘ, Limits.pullback.condition]

end General

section Preorder

variable {C : Type u} [Category.{v} C] {I : Type w} [Preorder I] [Limits.HasPullbacks C]
  {G : I ⥤ C}

/-- **Unique lifting of morphisms of base changes from a stage `j₀`.** For `x : X ⟶ c.pt` and
`y : Y ⟶ c.pt`, every morphism `X_{j₀} ⟶ Y_{j₀}` of base changes over `G j₀` extends uniquely to
a morphism `X_j ⟶ Y_j` over `G j` compatible with the transition maps, for every `j ≥ j₀`. -/
def Cocone.LiftsFrom (c : Limits.Cocone G) (j₀ : I) {X Y : C} (x : X ⟶ c.pt)
    (y : Y ⟶ c.pt) : Prop :=
  ∀ (j : I) (f : j₀ ⟶ j) (φ : Limits.pullback ((leg c j₀)) x ⟶ Limits.pullback ((leg c j₀)) y),
    φ ≫ Limits.pullback.fst ((leg c j₀)) y = Limits.pullback.fst ((leg c j₀)) x →
    ∃! ψ : Limits.pullback ((leg c j)) x ⟶ Limits.pullback ((leg c j)) y,
      ψ ≫ Limits.pullback.fst ((leg c j)) y = Limits.pullback.fst ((leg c j)) x ∧
        ((pullbackDiagram c x)).map f ≫ ψ = φ ≫ ((pullbackDiagram c y)).map f

/-- Unique lifting along the transition maps of `G` out of `j₀` gives `Cocone.LiftsFrom`. -/
theorem Cocone.liftsFrom_of_uniqueLiftingAlong (c : Limits.Cocone G) (j₀ : I) {X Y : C}
    (x : X ⟶ c.pt) (y : Y ⟶ c.pt)
    (h : ∀ (j : I) (f : j₀ ⟶ j),
      UniqueLiftingAlong (G.map f) (Limits.pullback.fst ((leg c j)) x) (Limits.pullback.fst ((leg c j)) y)) :
    (LiftsFrom c j₀ x y) := fun j f φ hφ ↦
  h j f _ _ _ _ ((isPullback_pullbackDiagram_map c x f)) ((isPullback_pullbackDiagram_map c y f))
    φ hφ

/-- An endomorphism of a base change over `G j` compatible with the identity at `j₀` is the
identity. -/
theorem Cocone.LiftsFrom.eq_id {c : Limits.Cocone G} {j₀ : I} {Z : C} {z : Z ⟶ c.pt}
    (hzz : (LiftsFrom c j₀ z z)) {j : I} (f : j₀ ⟶ j)
    {ω : Limits.pullback ((leg c j)) z ⟶ Limits.pullback ((leg c j)) z}
    (hω₁ : ω ≫ Limits.pullback.fst ((leg c j)) z = Limits.pullback.fst ((leg c j)) z)
    (hω₂ : ((pullbackDiagram c z)).map f ≫ ω = ((pullbackDiagram c z)).map f) : ω = 𝟙 _ :=
  (hzz j f (𝟙 _) (Category.id_comp _)).unique ⟨hω₁, by rw [hω₂, Category.id_comp]⟩
    ⟨Category.id_comp _, by simp⟩

/-- If `ψ` and `χ` lift mutually inverse morphisms `θ`, `θ'` at `j₀`, then `ψ ≫ χ` is the
identity. -/
private theorem comp_eq_id_of_liftsFrom {c : Limits.Cocone G} {j₀ j : I} {X Y : C} {x : X ⟶ c.pt}
    {y : Y ⟶ c.pt} (hxx : (Limits.Cocone.LiftsFrom c j₀ x x)) (f : j₀ ⟶ j)
    {θ : Limits.pullback ((Limits.Cocone.leg c j₀)) x ⟶ Limits.pullback ((Limits.Cocone.leg c j₀)) y}
    {θ' : Limits.pullback ((Limits.Cocone.leg c j₀)) y ⟶ Limits.pullback ((Limits.Cocone.leg c j₀)) x} (hθ : θ ≫ θ' = 𝟙 _)
    {ψ : Limits.pullback ((Limits.Cocone.leg c j)) x ⟶ Limits.pullback ((Limits.Cocone.leg c j)) y}
    {χ : Limits.pullback ((Limits.Cocone.leg c j)) y ⟶ Limits.pullback ((Limits.Cocone.leg c j)) x}
    (hψ : ψ ≫ Limits.pullback.fst ((Limits.Cocone.leg c j)) y = Limits.pullback.fst ((Limits.Cocone.leg c j)) x ∧
      ((Limits.Cocone.pullbackDiagram c x)).map f ≫ ψ = θ ≫ ((Limits.Cocone.pullbackDiagram c y)).map f)
    (hχ : χ ≫ Limits.pullback.fst ((Limits.Cocone.leg c j)) x = Limits.pullback.fst ((Limits.Cocone.leg c j)) y ∧
      ((Limits.Cocone.pullbackDiagram c y)).map f ≫ χ = θ' ≫ ((Limits.Cocone.pullbackDiagram c x)).map f) :
    ψ ≫ χ = 𝟙 _ :=
  hxx.eq_id f (by rw [Category.assoc, hχ.1, hψ.1])
    (by rw [← Category.assoc, hψ.2, Category.assoc, hχ.2, ← Category.assoc, hθ, Category.id_comp])

/-- **Gluing an isomorphism of base changes from one stage.** Let `c` be a universal colimit
over a preorder with a least element `j₀`, and let `x : X ⟶ c.pt`, `y : Y ⟶ c.pt` be such that
morphisms of base changes between any two of `x`, `y` lift uniquely from the stage `j₀`. Then an
isomorphism `X_{j₀} ≅ Y_{j₀}` over `G j₀` of the base changes at `j₀` gives an isomorphism
`X ≅ Y` over `c.pt`. -/
theorem IsUniversalColimit.exists_iso_of_liftsFrom {c : Limits.Cocone G}
    (hc : IsUniversalColimit c) (j₀ : I) (h₀ : ∀ j, j₀ ≤ j) {X Y : C} (x : X ⟶ c.pt)
    (y : Y ⟶ c.pt) (hxy : (Limits.Cocone.LiftsFrom c j₀ x y)) (hyx : (Limits.Cocone.LiftsFrom c j₀ y x))
    (hxx : (Limits.Cocone.LiftsFrom c j₀ x x)) (hyy : (Limits.Cocone.LiftsFrom c j₀ y y))
    (θ₀ : Limits.pullback ((Limits.Cocone.leg c j₀)) x ≅ Limits.pullback ((Limits.Cocone.leg c j₀)) y)
    (hθ₀ : θ₀.hom ≫ Limits.pullback.fst ((Limits.Cocone.leg c j₀)) y = Limits.pullback.fst ((Limits.Cocone.leg c j₀)) x) :
    ∃ e : X ≅ Y, e.hom ≫ y = x := by
  let f₀ : ∀ j, j₀ ⟶ j := fun j ↦ homOfLE (h₀ j)
  choose ψ hψ using fun j ↦ (hxy j (f₀ j) θ₀.hom hθ₀).exists
  choose χ hχ using fun j ↦ (hyx j (f₀ j) θ₀.inv (θ₀.inv_comp_eq.2 hθ₀.symm)).exists
  -- the two families are mutually inverse, by uniqueness of the lift of an identity
  have hψχ : ∀ j, ψ j ≫ χ j = 𝟙 _ := fun j ↦
    comp_eq_id_of_liftsFrom hxx (f₀ j) θ₀.hom_inv_id (hψ j) (hχ j)
  have hχψ : ∀ j, χ j ≫ ψ j = 𝟙 _ := fun j ↦
    comp_eq_id_of_liftsFrom hyy (f₀ j) θ₀.inv_hom_id (hχ j) (hψ j)
  -- naturality, by uniqueness of the lift at the source of each transition map
  have hnat : ∀ {j k : I} (f : j ⟶ k),
      ((Limits.Cocone.pullbackDiagram c x)).map f ≫ ψ k = ψ j ≫ ((Limits.Cocone.pullbackDiagram c y)).map f := by
    intro j k f
    have sq := (Limits.Cocone.isPullback_pullbackDiagram_map c y f)
    have hw : (((Limits.Cocone.pullbackDiagram c x)).map f ≫ ψ k) ≫ Limits.pullback.fst ((Limits.Cocone.leg c k)) y =
        Limits.pullback.fst ((Limits.Cocone.leg c j)) x ≫ G.map f := by
      rw [Category.assoc, (hψ k).1, (Limits.Cocone.pullbackDiagram_map_fst c)]
    let ω := sq.lift _ _ hw
    have hω₁ : ω ≫ Limits.pullback.fst ((Limits.Cocone.leg c j)) y = Limits.pullback.fst ((Limits.Cocone.leg c j)) x := sq.lift_snd _ _ hw
    have hω₂ : ω ≫ ((Limits.Cocone.pullbackDiagram c y)).map f = ((Limits.Cocone.pullbackDiagram c x)).map f ≫ ψ k :=
      sq.lift_fst _ _ hw
    have hf₀ : f₀ k = f₀ j ≫ f := Subsingleton.elim _ _
    have hω₃ : ((Limits.Cocone.pullbackDiagram c x)).map (f₀ j) ≫ ω =
        θ₀.hom ≫ ((Limits.Cocone.pullbackDiagram c y)).map (f₀ j) := by
      refine sq.hom_ext ?_ ?_
      · rw [Category.assoc, hω₂, Category.assoc, ← Category.assoc _ _ (ψ k),
          ← Functor.map_comp, ← hf₀, (hψ k).2, hf₀, Functor.map_comp]
      · rw [Category.assoc, hω₁, Category.assoc, (Limits.Cocone.pullbackDiagram_map_fst c),
          (Limits.Cocone.pullbackDiagram_map_fst c), ← Category.assoc, hθ₀]
    have hωψ : ω = ψ j := (hxy j (f₀ j) θ₀.hom hθ₀).unique ⟨hω₁, hω₃⟩ (hψ j)
    rw [← hω₂, hωψ]
  exact IsUniversalColimit.exists_iso_of_pullbackDiagram_iso hc x y
    (NatIso.ofComponents (fun j ↦ ⟨ψ j, χ j, hψχ j, hχψ j⟩) hnat) fun j ↦ (hψ j).1

end Preorder

end CategoryTheory.Limits

end
end Stacks
