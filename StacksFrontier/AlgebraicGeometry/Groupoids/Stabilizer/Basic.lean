module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import StacksFrontier.AlgebraicGeometry.Groupoids.Stabilizer.Compose
public import StacksCore.Tactic.StacksAttribute

/-!
# The stabilizer group scheme of a groupoid scheme

The inverse image of the diagonal under the source-target morphism of a groupoid scheme is a
group scheme over its object scheme.  Its multiplication is induced by composition in the
groupoid.

## Main definitions

* `AlgebraicGeometry.stabilizerOverBase` is the pullback of the source-target morphism along
  the diagonal, viewed over the original base.
* `AlgebraicGeometry.stabilizer` is the same scheme viewed over the object scheme.
* `AlgebraicGeometry.stabilizerGroupStructure` equips the stabilizer with its canonical
  group-scheme structure.
* `AlgebraicGeometry.stabilizerMap` is the canonical morphism between the stabilizers induced
  by a morphism of groupoid schemes.

## Main results

* `AlgebraicGeometry.stabilizer_mul_comp_arrow` identifies multiplication in the stabilizer
  with composition in the groupoid.

## Implementation notes

The fibre product in the displayed square is formed in `Over S`; its second projection makes
it an object of `Over G.objects.left`.  A group scheme over the object scheme is represented by
a `GrpObj` structure on this object.  The multiplication compatibility is stated on generalized
points, where the projection to the arrow scheme turns multiplication into
`Stacks.Groupoids.GroupoidScheme.compose`.

## References

* [Stacks Project, Tag 0235](https://stacks.math.columbia.edu/tag/0235)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CartesianMonoidalCategory MonoidalCategory MonObj
open Stacks.Groupoids

universe u

namespace AlgebraicGeometry

/-- The source-target morphism `(target, source)` of a groupoid scheme. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.sourceTarget {S : Scheme.{u}} (G : GroupoidScheme S) :
    G.arrows ⟶ G.objects ⊗ G.objects :=
  lift G.target G.source

/-- The diagonal of the object scheme, formed in schemes over the base. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.diagonal {S : Scheme.{u}} (G : GroupoidScheme S) :
    G.objects ⟶ G.objects ⊗ G.objects :=
  lift (𝟙 G.objects) (𝟙 G.objects)

/-- The stabilizer scheme over the original base: the pullback of `(target, source)` along the
diagonal. -/
@[sga "3 V 10.2.1" "more general"]
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.stabilizerOverBase {S : Scheme.{u}} (G : GroupoidScheme S) : Over S :=
  pullback (Stacks.AlgebraicGeometry.sourceTarget G) (Stacks.AlgebraicGeometry.diagonal G)

/-- The stabilizer scheme, regarded as a scheme over the object scheme. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.stabilizer {S : Scheme.{u}} (G : GroupoidScheme S) :
    Over G.objects.left :=
  Over.mk (pullback.snd (Stacks.AlgebraicGeometry.sourceTarget G) (Stacks.AlgebraicGeometry.diagonal G)).left

/-- The canonical projection from the stabilizer to the arrow scheme. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.stabilizerArrow {S : Scheme.{u}} (G : GroupoidScheme S) :
    (Stacks.AlgebraicGeometry.stabilizer G).left ⟶ G.arrows.left :=
  (pullback.fst (Stacks.AlgebraicGeometry.sourceTarget G) (Stacks.AlgebraicGeometry.diagonal G)).left

/-- The canonical morphism between the stabilizers induced by a morphism of groupoid schemes:
the map on arrows carries an arrow with equal source and target to one with equal source and
target, so it lifts to the two fibre products defining the stabilizers. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.stabilizerMap {S : Scheme.{u}} {G G' : GroupoidScheme S}
    (F : GroupoidScheme.Hom G' G) : Stacks.AlgebraicGeometry.stabilizerOverBase G' ⟶ Stacks.AlgebraicGeometry.stabilizerOverBase G :=
  pullback.lift
    (pullback.fst (Stacks.AlgebraicGeometry.sourceTarget G') (Stacks.AlgebraicGeometry.diagonal G') ≫ F.mapArrows)
    (pullback.snd (Stacks.AlgebraicGeometry.sourceTarget G') (Stacks.AlgebraicGeometry.diagonal G') ≫ F.mapObjects) (by
      have h := pullback.condition (f := Stacks.AlgebraicGeometry.sourceTarget G') (g := Stacks.AlgebraicGeometry.diagonal G')
      have ht : pullback.fst (Stacks.AlgebraicGeometry.sourceTarget G') (Stacks.AlgebraicGeometry.diagonal G') ≫ G'.target =
          pullback.snd (Stacks.AlgebraicGeometry.sourceTarget G') (Stacks.AlgebraicGeometry.diagonal G') := by
        rw [← Category.comp_id (pullback.snd (Stacks.AlgebraicGeometry.sourceTarget G') (Stacks.AlgebraicGeometry.diagonal G')),
          ← CartesianMonoidalCategory.lift_fst (𝟙 G'.objects) (𝟙 G'.objects),
          ← Category.assoc, ← h]
        simp [Stacks.AlgebraicGeometry.sourceTarget]
      have hs : pullback.fst (Stacks.AlgebraicGeometry.sourceTarget G') (Stacks.AlgebraicGeometry.diagonal G') ≫ G'.source =
          pullback.snd (Stacks.AlgebraicGeometry.sourceTarget G') (Stacks.AlgebraicGeometry.diagonal G') := by
        rw [← Category.comp_id (pullback.snd (Stacks.AlgebraicGeometry.sourceTarget G') (Stacks.AlgebraicGeometry.diagonal G')),
          ← CartesianMonoidalCategory.lift_snd (𝟙 G'.objects) (𝟙 G'.objects),
          ← Category.assoc, ← h]
        simp [Stacks.AlgebraicGeometry.sourceTarget]
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst]
        rw [F.map_target, ← Category.assoc, ht]
        simp [Stacks.AlgebraicGeometry.diagonal]
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd]
        rw [F.map_source, ← Category.assoc, hs]
        simp [Stacks.AlgebraicGeometry.diagonal])

/-- The map of stabilizers followed by the projection to arrows is the map induced from the
arrow component of the groupoid morphism. -/
@[reassoc]
theorem _root_.Stacks.AlgebraicGeometry.stabilizerMap_fst {S : Scheme.{u}} {G G' : GroupoidScheme S}
    (F : GroupoidScheme.Hom G' G) :
    Stacks.AlgebraicGeometry.stabilizerMap F ≫ pullback.fst (Stacks.AlgebraicGeometry.sourceTarget G) (Stacks.AlgebraicGeometry.diagonal G) =
      pullback.fst (Stacks.AlgebraicGeometry.sourceTarget G') (Stacks.AlgebraicGeometry.diagonal G') ≫ F.mapArrows :=
  pullback.lift_fst _ _ _

/-- The map of stabilizers followed by the projection to objects is the map induced from the
object component of the groupoid morphism. -/
@[reassoc]
theorem _root_.Stacks.AlgebraicGeometry.stabilizerMap_snd {S : Scheme.{u}} {G G' : GroupoidScheme S}
    (F : GroupoidScheme.Hom G' G) :
    Stacks.AlgebraicGeometry.stabilizerMap F ≫ pullback.snd (Stacks.AlgebraicGeometry.sourceTarget G) (Stacks.AlgebraicGeometry.diagonal G) =
      pullback.snd (Stacks.AlgebraicGeometry.sourceTarget G') (Stacks.AlgebraicGeometry.diagonal G') ≫ F.mapObjects :=
  pullback.lift_snd _ _ _

/-- On underlying schemes, the map of stabilizers carries the arrow underlying a point of the
stabilizer of `G'` to the image of that arrow under the map on arrow schemes. -/
@[reassoc]
theorem _root_.Stacks.AlgebraicGeometry.stabilizerMap_left_comp_stabilizerArrow {S : Scheme.{u}} {G G' : GroupoidScheme S}
    (F : GroupoidScheme.Hom G' G) :
    (Stacks.AlgebraicGeometry.stabilizerMap F).left ≫ Stacks.AlgebraicGeometry.stabilizerArrow G = Stacks.AlgebraicGeometry.stabilizerArrow G' ≫ F.mapArrows.left := by
  simpa only [Over.comp_left] using congrArg Over.Hom.left (Stacks.AlgebraicGeometry.stabilizerMap_fst F)

/-- On underlying schemes, the map of stabilizers lies over the map on object schemes. -/
@[reassoc]
theorem _root_.Stacks.AlgebraicGeometry.stabilizerMap_left_comp_hom {S : Scheme.{u}} {G G' : GroupoidScheme S}
    (F : GroupoidScheme.Hom G' G) :
    (Stacks.AlgebraicGeometry.stabilizerMap F).left ≫ (Stacks.AlgebraicGeometry.stabilizer G).hom =
      (Stacks.AlgebraicGeometry.stabilizer G').hom ≫ F.mapObjects.left := by
  have h := congrArg Over.Hom.left (Stacks.AlgebraicGeometry.stabilizerMap_snd F)
  simp only [Over.comp_left] at h
  exact h

/-- A generalized point of the stabilizer, regarded as a generalized arrow of the groupoid. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.stabilizerArrowHom {S : Scheme.{u}} (G : GroupoidScheme S)
    {T : Over G.objects.left} (f : T ⟶ Stacks.AlgebraicGeometry.stabilizer G) :
    (Over.map G.objects.hom).obj T ⟶ G.arrows :=
  Over.homMk (f.left ≫ Stacks.AlgebraicGeometry.stabilizerArrow G) (by
    calc
      (f.left ≫ Stacks.AlgebraicGeometry.stabilizerArrow G) ≫ G.arrows.hom =
          f.left ≫ (pullback (Stacks.AlgebraicGeometry.sourceTarget G) (Stacks.AlgebraicGeometry.diagonal G)).hom := by
            rw [Category.assoc]
            exact congrArg (f.left ≫ ·)
              (pullback.fst (Stacks.AlgebraicGeometry.sourceTarget G) (Stacks.AlgebraicGeometry.diagonal G)).w
      _ = f.left ≫ (pullback.snd (Stacks.AlgebraicGeometry.sourceTarget G) (Stacks.AlgebraicGeometry.diagonal G)).left ≫
          G.objects.hom := by
            rw [(pullback.snd (Stacks.AlgebraicGeometry.sourceTarget G) (Stacks.AlgebraicGeometry.diagonal G)).w]
      _ = T.hom ≫ G.objects.hom := by
            rw [← Category.assoc]
            congr 1
            simpa [Stacks.AlgebraicGeometry.stabilizer] using f.w)

/-- A generalized stabilizer arrow composed with `s` is its object over `G.objects`, where `s` is
a projection of the source-target morphism. -/
private lemma _root_.Stacks.AlgebraicGeometry.stabilizerArrowHom_comp_eq {S : Scheme.{u}} (G : GroupoidScheme S)
    {T : Over G.objects.left} (f : T ⟶ Stacks.AlgebraicGeometry.stabilizer G) (s : G.arrows ⟶ G.objects)
    (π : G.objects ⊗ G.objects ⟶ G.objects) (h₁ : Stacks.AlgebraicGeometry.sourceTarget G ≫ π = s)
    (h₂ : Stacks.AlgebraicGeometry.diagonal G ≫ π = 𝟙 _) : Stacks.AlgebraicGeometry.stabilizerArrowHom G f ≫ s = Over.homMk T.hom := by
  ext
  have hs : pullback.fst (Stacks.AlgebraicGeometry.sourceTarget G) (Stacks.AlgebraicGeometry.diagonal G) ≫ s =
      pullback.snd (Stacks.AlgebraicGeometry.sourceTarget G) (Stacks.AlgebraicGeometry.diagonal G) := by
    rw [← h₁, ← Category.assoc, pullback.condition, Category.assoc, h₂, Category.comp_id]
  have hl := congrArg Over.Hom.left hs
  simp only [Over.comp_left] at hl
  change (f.left ≫ (pullback.fst (Stacks.AlgebraicGeometry.sourceTarget G) (Stacks.AlgebraicGeometry.diagonal G)).left) ≫ s.left = T.hom
  rw [Category.assoc, hl]
  simpa [Stacks.AlgebraicGeometry.stabilizer] using f.w

/-- A generalized stabilizer arrow has source equal to its object over `G.objects`. -/
lemma _root_.Stacks.AlgebraicGeometry.stabilizerArrowHom_source {S : Scheme.{u}} (G : GroupoidScheme S)
    {T : Over G.objects.left} (f : T ⟶ Stacks.AlgebraicGeometry.stabilizer G) :
    Stacks.AlgebraicGeometry.stabilizerArrowHom G f ≫ G.source = Over.homMk T.hom :=
  Stacks.AlgebraicGeometry.stabilizerArrowHom_comp_eq G f _ (snd _ _) (by simp [Stacks.AlgebraicGeometry.sourceTarget]) (by simp [Stacks.AlgebraicGeometry.diagonal])

/-- A generalized stabilizer arrow has target equal to its object over `G.objects`. -/
lemma _root_.Stacks.AlgebraicGeometry.stabilizerArrowHom_target {S : Scheme.{u}} (G : GroupoidScheme S)
    {T : Over G.objects.left} (f : T ⟶ Stacks.AlgebraicGeometry.stabilizer G) :
    Stacks.AlgebraicGeometry.stabilizerArrowHom G f ≫ G.target = Over.homMk T.hom :=
  Stacks.AlgebraicGeometry.stabilizerArrowHom_comp_eq G f _ (fst _ _) (by simp [Stacks.AlgebraicGeometry.sourceTarget]) (by simp [Stacks.AlgebraicGeometry.diagonal])

/-- Two generalized stabilizer arrows over the same object are composable in the groupoid. -/
lemma _root_.Stacks.AlgebraicGeometry.stabilizerArrowHom_composable {S : Scheme.{u}} (G : GroupoidScheme S)
    {T : Over G.objects.left} (f g : T ⟶ Stacks.AlgebraicGeometry.stabilizer G) :
    Stacks.AlgebraicGeometry.stabilizerArrowHom G f ≫ G.source = Stacks.AlgebraicGeometry.stabilizerArrowHom G g ≫ G.target :=
  (Stacks.AlgebraicGeometry.stabilizerArrowHom_source G f).trans (Stacks.AlgebraicGeometry.stabilizerArrowHom_target G g).symm

/-- A generalized point of the stabilizer is determined by the generalized arrow it induces. -/
lemma _root_.Stacks.AlgebraicGeometry.stabilizerArrowHom_injective {S : Scheme.{u}} (G : GroupoidScheme S)
    {T : Over G.objects.left} {f g : T ⟶ Stacks.AlgebraicGeometry.stabilizer G}
    (h : Stacks.AlgebraicGeometry.stabilizerArrowHom G f = Stacks.AlgebraicGeometry.stabilizerArrowHom G g) : f = g := by
  apply Over.OverMorphism.ext
  let T' : Over S := Over.mk (T.hom ≫ G.objects.hom)
  let F (k : T ⟶ Stacks.AlgebraicGeometry.stabilizer G) : T' ⟶ pullback (Stacks.AlgebraicGeometry.sourceTarget G) (Stacks.AlgebraicGeometry.diagonal G) :=
    Over.homMk k.left (by
      change k.left ≫ (pullback (Stacks.AlgebraicGeometry.sourceTarget G) (Stacks.AlgebraicGeometry.diagonal G)).hom =
        T.hom ≫ G.objects.hom
      simpa [Stacks.AlgebraicGeometry.stabilizer, Category.assoc] using
        congrArg (fun k => k ≫ G.objects.hom) k.w)
  have e : F f = F g := by
    apply pullback.hom_ext
    · exact Over.OverMorphism.ext (congrArg Over.Hom.left h)
    · apply Over.OverMorphism.ext
      simpa [F, Stacks.AlgebraicGeometry.stabilizer] using f.w.trans g.w.symm
  simpa [F] using congrArg Over.Hom.left e

/-- A group-object structure on the stabilizer whose multiplication is induced by composition
in the groupoid. -/
def _root_.Stacks.AlgebraicGeometry.IsStabilizerGroupStructure {S : Scheme.{u}} (G : GroupoidScheme S)
    (h : GrpObj (Stacks.AlgebraicGeometry.stabilizer G)) : Prop :=
  letI := h
  ∀ (T : Over G.objects.left) (f g : T ⟶ Stacks.AlgebraicGeometry.stabilizer G),
    Stacks.AlgebraicGeometry.stabilizerArrowHom G (lift f g ≫ μ[Stacks.AlgebraicGeometry.stabilizer G]) =
      G.compose (Stacks.AlgebraicGeometry.stabilizerArrowHom G f) (Stacks.AlgebraicGeometry.stabilizerArrowHom G g)
        (Stacks.AlgebraicGeometry.stabilizerArrowHom_composable G f g)

/-- Multiplication of the stabilizer: on generalized points it is composition in the
groupoid. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.stabilizerMul {S : Scheme.{u}} (G : GroupoidScheme S) :
    (Stacks.AlgebraicGeometry.stabilizer G ⊗ Stacks.AlgebraicGeometry.stabilizer G) ⟶ Stacks.AlgebraicGeometry.stabilizer G := by
  let P := Stacks.AlgebraicGeometry.stabilizer G ⊗ Stacks.AlgebraicGeometry.stabilizer G
  let f : (Over.map G.objects.hom).obj P ⟶ G.arrows :=
    Stacks.AlgebraicGeometry.stabilizerArrowHom G (fst (Stacks.AlgebraicGeometry.stabilizer G) (Stacks.AlgebraicGeometry.stabilizer G))
  let g : (Over.map G.objects.hom).obj P ⟶ G.arrows :=
    Stacks.AlgebraicGeometry.stabilizerArrowHom G (snd (Stacks.AlgebraicGeometry.stabilizer G) (Stacks.AlgebraicGeometry.stabilizer G))
  let u : (Over.map G.objects.hom).obj P ⟶ G.arrows :=
    G.compose f g (Stacks.AlgebraicGeometry.stabilizerArrowHom_composable G
      (fst (Stacks.AlgebraicGeometry.stabilizer G) (Stacks.AlgebraicGeometry.stabilizer G)) (snd (Stacks.AlgebraicGeometry.stabilizer G) (Stacks.AlgebraicGeometry.stabilizer G)))
  let v : (Over.map G.objects.hom).obj P ⟶ G.objects :=
    Over.homMk P.hom (by simp [P])
  exact Over.homMk (pullback.lift u v (by
    apply hom_ext
    · simp only [Category.assoc, Stacks.AlgebraicGeometry.sourceTarget, Stacks.AlgebraicGeometry.diagonal, lift_fst]
      dsimp [u, v]
      simp only [GroupoidScheme.compose, Category.assoc, G.target_comp,
        pullback.lift_fst_assoc, Category.comp_id]
      exact Stacks.AlgebraicGeometry.stabilizerArrowHom_target G (fst (Stacks.AlgebraicGeometry.stabilizer G) (Stacks.AlgebraicGeometry.stabilizer G))
    · simp only [Category.assoc, Stacks.AlgebraicGeometry.sourceTarget, Stacks.AlgebraicGeometry.diagonal, lift_snd]
      dsimp [u, v]
      simp only [GroupoidScheme.compose, Category.assoc, G.source_comp,
        pullback.lift_snd_assoc, Category.comp_id]
      exact Stacks.AlgebraicGeometry.stabilizerArrowHom_source G (snd (Stacks.AlgebraicGeometry.stabilizer G) (Stacks.AlgebraicGeometry.stabilizer G)))).left (by
    change (pullback.lift u v _).left ≫
      (pullback.snd (Stacks.AlgebraicGeometry.sourceTarget G) (Stacks.AlgebraicGeometry.diagonal G)).left = P.hom
    calc
      (pullback.lift u v _).left ≫
          (pullback.snd (Stacks.AlgebraicGeometry.sourceTarget G) (Stacks.AlgebraicGeometry.diagonal G)).left = v.left :=
        congrArg Over.Hom.left (pullback.lift_snd u v _)
      _ = P.hom := rfl)

/-- The unit of the stabilizer: the identity arrow at an object. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.stabilizerOne {S : Scheme.{u}} (G : GroupoidScheme S) :
    𝟙_ (Over G.objects.left) ⟶ Stacks.AlgebraicGeometry.stabilizer G := by
  let u : (Over.map G.objects.hom).obj (𝟙_ (Over G.objects.left)) ⟶ G.arrows :=
    Over.homMk (𝟙 G.objects.left ≫ G.identity.left) (by simp)
  let v : (Over.map G.objects.hom).obj (𝟙_ (Over G.objects.left)) ⟶ G.objects :=
    Over.homMk (𝟙 G.objects.left) (by simp)
  exact Over.homMk (pullback.lift u v (by
    apply hom_ext
    · ext
      simpa [u, v] using congrArg Over.Hom.left G.target_identity
    · ext
      simpa [u, v] using congrArg Over.Hom.left G.source_identity)).left (by
    change (pullback.lift u v _).left ≫
      (pullback.snd (Stacks.AlgebraicGeometry.sourceTarget G) (Stacks.AlgebraicGeometry.diagonal G)).left = 𝟙 G.objects.left
    simpa [v] using congrArg Over.Hom.left (pullback.lift_snd u v _))

/-- Inversion of the stabilizer: on generalized points it is inversion in the groupoid. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.stabilizerInv {S : Scheme.{u}} (G : GroupoidScheme S) :
    Stacks.AlgebraicGeometry.stabilizer G ⟶ Stacks.AlgebraicGeometry.stabilizer G := by
  let P := Stacks.AlgebraicGeometry.stabilizer G
  let u : (Over.map G.objects.hom).obj P ⟶ G.arrows :=
    Stacks.AlgebraicGeometry.stabilizerArrowHom G (𝟙 P) ≫ G.inverse
  let v : (Over.map G.objects.hom).obj P ⟶ G.objects :=
    Over.homMk P.hom (by simp [P])
  exact Over.homMk (pullback.lift u v (by
    simp only [Stacks.AlgebraicGeometry.sourceTarget, Stacks.AlgebraicGeometry.diagonal]
    apply hom_ext
    · dsimp [u, v]
      simp only [lift_fst, Category.assoc, Category.comp_id]
      simpa only [Category.assoc, G.target_inverse] using
        Stacks.AlgebraicGeometry.stabilizerArrowHom_source G (𝟙 P)
    · dsimp [u, v]
      simp only [lift_snd, Category.assoc, Category.comp_id]
      simpa only [Category.assoc, G.source_inverse] using
        Stacks.AlgebraicGeometry.stabilizerArrowHom_target G (𝟙 P))).left (by
    change (pullback.lift u v _).left ≫
      (pullback.snd (Stacks.AlgebraicGeometry.sourceTarget G) (Stacks.AlgebraicGeometry.diagonal G)).left = P.hom
    simpa [v] using congrArg Over.Hom.left (pullback.lift_snd u v _))

/-- The generalized arrow attached to a product of two generalized points of the stabilizer is
their groupoid composite. -/
private lemma _root_.Stacks.AlgebraicGeometry.stabilizerArrowHom_mul {S : Scheme.{u}} (G : GroupoidScheme S)
    {T : Over G.objects.left} (f g : T ⟶ Stacks.AlgebraicGeometry.stabilizer G) :
    Stacks.AlgebraicGeometry.stabilizerArrowHom G (lift f g ≫ Stacks.AlgebraicGeometry.stabilizerMul G) =
      G.compose (Stacks.AlgebraicGeometry.stabilizerArrowHom G f) (Stacks.AlgebraicGeometry.stabilizerArrowHom G g)
        (Stacks.AlgebraicGeometry.stabilizerArrowHom_composable G f g) := by
  let P := Stacks.AlgebraicGeometry.stabilizer G ⊗ Stacks.AlgebraicGeometry.stabilizer G
  let a : (Over.map G.objects.hom).obj P ⟶ G.arrows :=
    Stacks.AlgebraicGeometry.stabilizerArrowHom G (fst (Stacks.AlgebraicGeometry.stabilizer G) (Stacks.AlgebraicGeometry.stabilizer G))
  let b : (Over.map G.objects.hom).obj P ⟶ G.arrows :=
    Stacks.AlgebraicGeometry.stabilizerArrowHom G (snd (Stacks.AlgebraicGeometry.stabilizer G) (Stacks.AlgebraicGeometry.stabilizer G))
  have ab : a ≫ G.source = b ≫ G.target :=
    Stacks.AlgebraicGeometry.stabilizerArrowHom_composable G (fst (Stacks.AlgebraicGeometry.stabilizer G) (Stacks.AlgebraicGeometry.stabilizer G))
      (snd (Stacks.AlgebraicGeometry.stabilizer G) (Stacks.AlgebraicGeometry.stabilizer G))
  let c : (Over.map G.objects.hom).obj P ⟶ G.arrows :=
    G.compose a b ab
  let p : (Over.map G.objects.hom).obj P ⟶ G.objects := Over.homMk P.hom (by simp [P])
  have cp : c ≫ Stacks.AlgebraicGeometry.sourceTarget G = p ≫ Stacks.AlgebraicGeometry.diagonal G := by
    apply hom_ext
    · simp only [Category.assoc, Stacks.AlgebraicGeometry.sourceTarget, Stacks.AlgebraicGeometry.diagonal, lift_fst]
      dsimp [c, p, a, b]
      simp only [GroupoidScheme.compose, Category.assoc, G.target_comp,
        pullback.lift_fst_assoc, Category.comp_id]
      exact Stacks.AlgebraicGeometry.stabilizerArrowHom_target G (fst (Stacks.AlgebraicGeometry.stabilizer G) (Stacks.AlgebraicGeometry.stabilizer G))
    · simp only [Category.assoc, Stacks.AlgebraicGeometry.sourceTarget, Stacks.AlgebraicGeometry.diagonal, lift_snd]
      dsimp [c, p, a, b]
      simp only [GroupoidScheme.compose, Category.assoc, G.source_comp,
        pullback.lift_snd_assoc, Category.comp_id]
      exact Stacks.AlgebraicGeometry.stabilizerArrowHom_source G (snd (Stacks.AlgebraicGeometry.stabilizer G) (Stacks.AlgebraicGeometry.stabilizer G))
  apply Over.OverMorphism.ext
  change (lift f g).left ≫ (Stacks.AlgebraicGeometry.stabilizerMul G).left ≫ Stacks.AlgebraicGeometry.stabilizerArrow G =
    (G.compose (Stacks.AlgebraicGeometry.stabilizerArrowHom G f) (Stacks.AlgebraicGeometry.stabilizerArrowHom G g) _).left
  dsimp only [Stacks.AlgebraicGeometry.stabilizerMul]
  have hc := congrArg Over.Hom.left (pullback.lift_fst c p cp)
  change (pullback.lift c p cp).left ≫ Stacks.AlgebraicGeometry.stabilizerArrow G = c.left at hc
  change (lift f g).left ≫ (pullback.lift c p cp).left ≫ Stacks.AlgebraicGeometry.stabilizerArrow G = _
  rw [hc]
  have e := Stacks.AlgebraicGeometry.groupoidCompose_pre G
    (k := (Over.map G.objects.hom).map (lift f g)) (f := a) (g := b) ab
  have em : ∀ p : Stacks.AlgebraicGeometry.stabilizer G ⊗ Stacks.AlgebraicGeometry.stabilizer G ⟶ Stacks.AlgebraicGeometry.stabilizer G, (Over.map G.objects.hom).map
      (lift f g) ≫ Stacks.AlgebraicGeometry.stabilizerArrowHom G p = Stacks.AlgebraicGeometry.stabilizerArrowHom G (lift f g ≫ p) := fun p => by
    apply Over.OverMorphism.ext
    rfl
  have e' : (Over.map G.objects.hom).map (lift f g) ≫ G.compose a b ab =
      G.compose (Stacks.AlgebraicGeometry.stabilizerArrowHom G f) (Stacks.AlgebraicGeometry.stabilizerArrowHom G g)
        (Stacks.AlgebraicGeometry.stabilizerArrowHom_composable G f g) := by
    simpa only [a, b, em, lift_fst, lift_snd] using e
  simpa [c, a, b, Stacks.AlgebraicGeometry.stabilizerArrowHom, Over.comp_left] using congrArg Over.Hom.left e'

/-- The generalized arrow attached to the unit of the stabilizer is the identity arrow. -/
lemma _root_.Stacks.AlgebraicGeometry.stabilizerArrowHom_stabilizerOne {S : Scheme.{u}} (G : GroupoidScheme S)
    {T : Over G.objects.left} (k : T ⟶ 𝟙_ (Over G.objects.left)) :
    Stacks.AlgebraicGeometry.stabilizerArrowHom G (k ≫ Stacks.AlgebraicGeometry.stabilizerOne G) =
      Over.homMk T.hom ≫ G.identity := by
  apply Over.OverMorphism.ext
  change k.left ≫ (Stacks.AlgebraicGeometry.stabilizerOne G).left ≫ Stacks.AlgebraicGeometry.stabilizerArrow G =
    T.hom ≫ G.identity.left
  have h : (Stacks.AlgebraicGeometry.stabilizerOne G).left ≫ Stacks.AlgebraicGeometry.stabilizerArrow G = G.identity.left := by
    have hh : (Stacks.AlgebraicGeometry.stabilizerOne G).left ≫ Stacks.AlgebraicGeometry.stabilizerArrow G =
        𝟙 G.objects.left ≫ G.identity.left :=
      congrArg Over.Hom.left (pullback.lift_fst _ _ _)
    simpa only [Category.id_comp] using hh
  rw [h]
  simpa using congrArg (fun z => z ≫ G.identity.left) k.w

/-- The generalized arrow attached to the inverse of a generalized point of the stabilizer is
the groupoid inverse. -/
private lemma _root_.Stacks.AlgebraicGeometry.stabilizerArrowHom_inv {S : Scheme.{u}} (G : GroupoidScheme S)
    {T : Over G.objects.left} (f : T ⟶ Stacks.AlgebraicGeometry.stabilizer G) :
    Stacks.AlgebraicGeometry.stabilizerArrowHom G (f ≫ Stacks.AlgebraicGeometry.stabilizerInv G) =
      Stacks.AlgebraicGeometry.stabilizerArrowHom G f ≫ G.inverse := by
  apply Over.OverMorphism.ext
  change f.left ≫ (Stacks.AlgebraicGeometry.stabilizerInv G).left ≫ Stacks.AlgebraicGeometry.stabilizerArrow G =
    (f.left ≫ Stacks.AlgebraicGeometry.stabilizerArrow G) ≫ G.inverse.left
  have h : (Stacks.AlgebraicGeometry.stabilizerInv G).left ≫ Stacks.AlgebraicGeometry.stabilizerArrow G =
      Stacks.AlgebraicGeometry.stabilizerArrow G ≫ G.inverse.left := by
    have hh : (Stacks.AlgebraicGeometry.stabilizerInv G).left ≫ Stacks.AlgebraicGeometry.stabilizerArrow G =
        (Stacks.AlgebraicGeometry.stabilizerArrowHom G (𝟙 (Stacks.AlgebraicGeometry.stabilizer G)) ≫ G.inverse).left :=
      congrArg Over.Hom.left (pullback.lift_fst _ _ _)
    refine hh.trans ?_
    change (𝟙 (Stacks.AlgebraicGeometry.stabilizer G).left ≫ Stacks.AlgebraicGeometry.stabilizerArrow G) ≫ G.inverse.left =
      Stacks.AlgebraicGeometry.stabilizerArrow G ≫ G.inverse.left
    rw [Category.id_comp]
  rw [h]
  simp only [Category.assoc]

/-- Multiplication of the stabilizer is associative on generalized points. -/
private lemma _root_.Stacks.AlgebraicGeometry.stabilizerArrowHom_mul_assoc {S : Scheme.{u}} (G : GroupoidScheme S)
    {T : Over G.objects.left} (f g h : T ⟶ Stacks.AlgebraicGeometry.stabilizer G) :
    Stacks.AlgebraicGeometry.stabilizerArrowHom G
        (lift (lift f g ≫ Stacks.AlgebraicGeometry.stabilizerMul G) h ≫ Stacks.AlgebraicGeometry.stabilizerMul G) =
      Stacks.AlgebraicGeometry.stabilizerArrowHom G
        (lift f (lift g h ≫ Stacks.AlgebraicGeometry.stabilizerMul G) ≫ Stacks.AlgebraicGeometry.stabilizerMul G) := by
  let a := Stacks.AlgebraicGeometry.stabilizerArrowHom G f
  let b := Stacks.AlgebraicGeometry.stabilizerArrowHom G g
  let c := Stacks.AlgebraicGeometry.stabilizerArrowHom G h
  have wab : a ≫ G.source = b ≫ G.target := Stacks.AlgebraicGeometry.stabilizerArrowHom_composable G f g
  have wbc : b ≫ G.source = c ≫ G.target := Stacks.AlgebraicGeometry.stabilizerArrowHom_composable G g h
  have w₁ : G.compose a b wab ≫ G.source = c ≫ G.target := by
    simpa only [GroupoidScheme.compose, Category.assoc, G.source_comp,
      pullback.lift_snd_assoc] using wbc
  have w₂ : a ≫ G.source = G.compose b c wbc ≫ G.target := by
    simpa only [GroupoidScheme.compose, Category.assoc, G.target_comp,
      pullback.lift_fst_assoc] using wab
  simp only [Stacks.AlgebraicGeometry.stabilizerArrowHom_mul]
  simpa only [GroupoidScheme.compose, a, b, c] using G.assoc _ a b c wab wbc w₁ w₂

/-- **Stacks Project, Tag 0235.** The stabilizer of a groupoid scheme is canonically a group
scheme over its object scheme, with multiplication induced by groupoid composition. -/
@[stacks 0235,
  stacks 0236 "the stabilizer group scheme of a groupoid scheme",
  sga "3 V 10.2.1" "X-group scheme"]
noncomputable def _root_.Stacks.AlgebraicGeometry.stabilizerGroupStructure {S : Scheme.{u}} (G : GroupoidScheme S) :
    { h : GrpObj (Stacks.AlgebraicGeometry.stabilizer G) // Stacks.AlgebraicGeometry.IsStabilizerGroupStructure G h } := by
  let h : GrpObj (Stacks.AlgebraicGeometry.stabilizer G) :=
    { one := Stacks.AlgebraicGeometry.stabilizerOne G
      mul := Stacks.AlgebraicGeometry.stabilizerMul G
      inv := Stacks.AlgebraicGeometry.stabilizerInv G
      one_mul := by
        rw [← lift_comp_fst_snd (Stacks.AlgebraicGeometry.stabilizerOne G ▷ Stacks.AlgebraicGeometry.stabilizer G)]
        simp only [whiskerRight_fst, whiskerRight_snd]
        apply Stacks.AlgebraicGeometry.stabilizerArrowHom_injective G
        rw [Stacks.AlgebraicGeometry.stabilizerArrowHom_mul]
        let f := snd (𝟙_ (Over G.objects.left)) (Stacks.AlgebraicGeometry.stabilizer G)
        have hu : Stacks.AlgebraicGeometry.stabilizerArrowHom G
            (fst (𝟙_ (Over G.objects.left)) (Stacks.AlgebraicGeometry.stabilizer G) ≫ Stacks.AlgebraicGeometry.stabilizerOne G) =
            Stacks.AlgebraicGeometry.stabilizerArrowHom G f ≫ G.target ≫ G.identity := by
          rw [Stacks.AlgebraicGeometry.stabilizerArrowHom_stabilizerOne]
          simpa only [Category.assoc] using
            congrArg (fun z => z ≫ G.identity) (Stacks.AlgebraicGeometry.stabilizerArrowHom_target G f).symm
        simpa only [GroupoidScheme.compose, hu, f, leftUnitor_hom] using
          (G.left_identity _ (Stacks.AlgebraicGeometry.stabilizerArrowHom G f) (by
            simp only [Category.assoc, G.source_identity, Category.comp_id]))
      mul_one := by
        rw [← lift_comp_fst_snd (Stacks.AlgebraicGeometry.stabilizer G ◁ Stacks.AlgebraicGeometry.stabilizerOne G)]
        simp only [whiskerLeft_fst, whiskerLeft_snd]
        apply Stacks.AlgebraicGeometry.stabilizerArrowHom_injective G
        rw [Stacks.AlgebraicGeometry.stabilizerArrowHom_mul]
        let f := fst (Stacks.AlgebraicGeometry.stabilizer G) (𝟙_ (Over G.objects.left))
        have hu : Stacks.AlgebraicGeometry.stabilizerArrowHom G
            (snd (Stacks.AlgebraicGeometry.stabilizer G) (𝟙_ (Over G.objects.left)) ≫ Stacks.AlgebraicGeometry.stabilizerOne G) =
            Stacks.AlgebraicGeometry.stabilizerArrowHom G f ≫ G.source ≫ G.identity := by
          rw [Stacks.AlgebraicGeometry.stabilizerArrowHom_stabilizerOne]
          simpa only [Category.assoc] using
            congrArg (fun z => z ≫ G.identity) (Stacks.AlgebraicGeometry.stabilizerArrowHom_source G f).symm
        simpa only [GroupoidScheme.compose, hu, f, rightUnitor_hom] using
          (G.right_identity _ (Stacks.AlgebraicGeometry.stabilizerArrowHom G f) (by
            simp only [Category.assoc, G.target_identity, Category.comp_id]))
      mul_assoc := by
        let H := Stacks.AlgebraicGeometry.stabilizer G
        let f : (H ⊗ H) ⊗ H ⟶ H := fst (H ⊗ H) H ≫ fst H H
        let g : (H ⊗ H) ⊗ H ⟶ H := fst (H ⊗ H) H ≫ snd H H
        let h : (H ⊗ H) ⊗ H ⟶ H := snd (H ⊗ H) H
        have hfg : lift f g = fst (H ⊗ H) H := by
          dsimp [f, g]
          rw [← comp_lift, lift_fst_snd, Category.comp_id]
        have hgh : lift g h = (α_ H H H).hom ≫ snd H (H ⊗ H) := by
          apply hom_ext
          · simp only [lift_fst, Category.assoc, associator_hom_snd_fst]
            rfl
          · simp only [lift_snd, Category.assoc, associator_hom_snd_snd]
            rfl
        have eL : lift (lift f g ≫ Stacks.AlgebraicGeometry.stabilizerMul G) h =
            Stacks.AlgebraicGeometry.stabilizerMul G ▷ H := by
          apply hom_ext
          · simp only [lift_fst, whiskerRight_fst, hfg]
            rfl
          · simp only [lift_snd, whiskerRight_snd]
            rfl
        have eR : lift f (lift g h ≫ Stacks.AlgebraicGeometry.stabilizerMul G) =
            (α_ H H H).hom ≫ H ◁ Stacks.AlgebraicGeometry.stabilizerMul G := by
          apply hom_ext
          · simp only [lift_fst, Category.assoc, whiskerLeft_fst,
              associator_hom_fst]
            rfl
          · simp only [lift_snd, Category.assoc, whiskerLeft_snd, hgh]
        apply Stacks.AlgebraicGeometry.stabilizerArrowHom_injective G
        simpa only [eL, eR, Category.assoc, H] using
          Stacks.AlgebraicGeometry.stabilizerArrowHom_mul_assoc G f g h
      left_inv := by
        apply Stacks.AlgebraicGeometry.stabilizerArrowHom_injective G
        rw [Stacks.AlgebraicGeometry.stabilizerArrowHom_mul]
        let f := Stacks.AlgebraicGeometry.stabilizerArrowHom G (𝟙 (Stacks.AlgebraicGeometry.stabilizer G))
        have hi : Stacks.AlgebraicGeometry.stabilizerArrowHom G (Stacks.AlgebraicGeometry.stabilizerInv G) = f ≫ G.inverse := by
          simpa only [Category.id_comp] using Stacks.AlgebraicGeometry.stabilizerArrowHom_inv G (𝟙 (Stacks.AlgebraicGeometry.stabilizer G))
        have hu : Stacks.AlgebraicGeometry.stabilizerArrowHom G (toUnit (Stacks.AlgebraicGeometry.stabilizer G) ≫ Stacks.AlgebraicGeometry.stabilizerOne G) =
            f ≫ G.source ≫ G.identity := by
          rw [Stacks.AlgebraicGeometry.stabilizerArrowHom_stabilizerOne]
          simpa only [Category.assoc] using
            congrArg (fun z => z ≫ G.identity)
              (Stacks.AlgebraicGeometry.stabilizerArrowHom_source G (𝟙 (Stacks.AlgebraicGeometry.stabilizer G))).symm
        simpa only [GroupoidScheme.compose, hi, hu, f] using
          (G.left_inverse _ (Stacks.AlgebraicGeometry.stabilizerArrowHom G (𝟙 (Stacks.AlgebraicGeometry.stabilizer G))) (by
            simp only [Category.assoc, G.source_inverse]))
      right_inv := by
        apply Stacks.AlgebraicGeometry.stabilizerArrowHom_injective G
        rw [Stacks.AlgebraicGeometry.stabilizerArrowHom_mul]
        let f := Stacks.AlgebraicGeometry.stabilizerArrowHom G (𝟙 (Stacks.AlgebraicGeometry.stabilizer G))
        have hi : Stacks.AlgebraicGeometry.stabilizerArrowHom G (Stacks.AlgebraicGeometry.stabilizerInv G) = f ≫ G.inverse := by
          simpa only [Category.id_comp] using Stacks.AlgebraicGeometry.stabilizerArrowHom_inv G (𝟙 (Stacks.AlgebraicGeometry.stabilizer G))
        have hu : Stacks.AlgebraicGeometry.stabilizerArrowHom G (toUnit (Stacks.AlgebraicGeometry.stabilizer G) ≫ Stacks.AlgebraicGeometry.stabilizerOne G) =
            f ≫ G.target ≫ G.identity := by
          rw [Stacks.AlgebraicGeometry.stabilizerArrowHom_stabilizerOne]
          simpa only [Category.assoc] using
            congrArg (fun z => z ≫ G.identity)
              (Stacks.AlgebraicGeometry.stabilizerArrowHom_target G (𝟙 (Stacks.AlgebraicGeometry.stabilizer G))).symm
        simpa only [GroupoidScheme.compose, hi, hu, f] using
          (G.right_inverse _ (Stacks.AlgebraicGeometry.stabilizerArrowHom G (𝟙 (Stacks.AlgebraicGeometry.stabilizer G))) (by
            simp only [Category.assoc, G.target_inverse])) }
  exact ⟨h, by
    let _ := h
    intro T f g
    exact Stacks.AlgebraicGeometry.stabilizerArrowHom_mul G f g⟩

/-- The canonical group-object structure on the stabilizer. -/
noncomputable instance _root_.Stacks.AlgebraicGeometry.instGrpObjOverSchemeLeftObjectsStabilizer {S : Scheme.{u}} (G : GroupoidScheme S) :
    GrpObj (Stacks.AlgebraicGeometry.stabilizer G) :=
  (Stacks.AlgebraicGeometry.stabilizerGroupStructure G).val

/-- Multiplication in the stabilizer is composition in the groupoid. -/
lemma _root_.Stacks.AlgebraicGeometry.stabilizer_mul_comp_arrow {S : Scheme.{u}} (G : GroupoidScheme S)
    (T : Over G.objects.left) (f g : T ⟶ Stacks.AlgebraicGeometry.stabilizer G) :
    Stacks.AlgebraicGeometry.stabilizerArrowHom G (lift f g ≫ μ[Stacks.AlgebraicGeometry.stabilizer G]) =
      G.compose (Stacks.AlgebraicGeometry.stabilizerArrowHom G f) (Stacks.AlgebraicGeometry.stabilizerArrowHom G g)
        (Stacks.AlgebraicGeometry.stabilizerArrowHom_composable G f g) :=
  (Stacks.AlgebraicGeometry.stabilizerGroupStructure G).property T f g

end AlgebraicGeometry

end
