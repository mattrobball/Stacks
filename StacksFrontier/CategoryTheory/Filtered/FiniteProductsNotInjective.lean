module

public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import StacksFrontier.CategoryTheory.Filtered.FiniteProducts

/-!
# Colimits over a weakly filtered index do not commute with products (Stacks 09WQ)

Stacks 09WQ considers an index category `I` in which every pair of objects admits a
common upper bound, and states:

1. for diagrams of sets `M, N` over `I`, the comparison
   `colim (M ⨯ N) ⟶ colim M ⨯ colim N` is surjective
   (`CategoryTheory.Limits.surjective_prodComparison_colim`);
2. in general, colimits of diagrams of sets over such `I` do not commute with finite
   nonempty products.

This file proves part (2) by an explicit example and packages both parts as
`CategoryTheory.Limits.colim_prod_surjective_and_not_injective`.

The example: `I` is the walking parallel pair `0 ⇉ 1` (which satisfies the hypothesis,
every pair of objects mapping to `1`), and `M = N` is the pair of maps
`id, not : Bool ⟶ Bool` (lifted to `Type v`). The colimit of `M` is a point, while
`colim (M ⨯ N)` is `Bool × Bool` modulo `(a, b) ~ (¬a, ¬b)`, which has two elements,
separated by `a xor b`. So the comparison map is not injective, and in particular is not
an isomorphism. (Stacks uses the one-object category of a nontrivial group instead; any
example proves the negative statement.)
-/

@[expose] public section

namespace Stacks
namespace CategoryTheory.Limits
open scoped _root_.CategoryTheory _root_.CategoryTheory.Limits

universe v u

open _root_.CategoryTheory.Limits.WalkingParallelPair

/-- The two maps `id, not : Bool ⟶ Bool` (on `ULift Bool`), indexed by the morphisms of
the walking parallel pair. -/
def boolNotMap : {j k : CategoryTheory.Limits.WalkingParallelPair} → (j ⟶ k) → ULift.{v} Bool → ULift.{v} Bool
  | _, _, CategoryTheory.Limits.WalkingParallelPairHom.left, b => b
  | _, _, CategoryTheory.Limits.WalkingParallelPairHom.right, b => ⟨!b.down⟩
  | _, _, CategoryTheory.Limits.WalkingParallelPairHom.id _, b => b

/-- The diagram `id, not : Bool ⇉ Bool` of sets, lifted to `Type v`. -/
@[simps]
def boolNotParallelPair : CategoryTheory.Limits.WalkingParallelPair ⥤ Type v where
  obj _ := ULift.{v} Bool
  map f := TypeCat.ofHom (boolNotMap f)
  map_id _ := rfl
  map_comp f g := by cases f <;> cases g <;> rfl

/-- The cocone on `M ⨯ M` (for `M = boolNotParallelPair`) given by `(a, b) ↦ a xor b`,
which is invariant under negating both coordinates. -/
noncomputable def boolNotParallelPairProdXorCocone :
    CategoryTheory.Limits.Cocone (boolNotParallelPair.{v} ⨯ boolNotParallelPair.{v}) where
  pt := ULift.{v} Bool
  ι :=
    { app := fun j => TypeCat.ofHom fun w => ULift.up <|
        xor ((CategoryTheory.Limits.prod.fst (X := boolNotParallelPair.{v})).app j w).down
          ((CategoryTheory.Limits.prod.snd (X := boolNotParallelPair.{v})).app j w).down
      naturality := by
        intro j k f
        refine CategoryTheory.ConcreteCategory.hom_ext _ _ fun w => ?_
        have h1 := CategoryTheory.ConcreteCategory.congr_hom
          ((CategoryTheory.Limits.prod.fst (X := boolNotParallelPair.{v})).naturality f) w
        have h2 := CategoryTheory.ConcreteCategory.congr_hom
          ((CategoryTheory.Limits.prod.snd (X := boolNotParallelPair.{v})).naturality f) w
        simp only [CategoryTheory.ConcreteCategory.comp_apply] at h1 h2
        simp only [CategoryTheory.ConcreteCategory.comp_apply, TypeCat.ofHom_apply, CategoryTheory.Functor.const_obj_map, h1, h2,
          boolNotParallelPair_map]
        cases f
        · rfl
        · exact congrArg ULift.up (Bool.not_xor_not _ _)
        · rfl }

/-- **Stacks 09WQ (2).** There are an index category in which every pair of objects
admits a common upper bound, and diagrams of sets `M, N` over it, for which the
comparison `colim (M ⨯ N) ⟶ colim M ⨯ colim N` is not injective: colimits over such
index categories do not commute with finite nonempty products. -/
theorem exists_not_injective_prodComparison_colim :
    ∃ (I : Type) (_ : CategoryTheory.SmallCategory I),
      (∀ x y : I, ∃ (z : I) (_ : x ⟶ z) (_ : y ⟶ z), True) ∧
      ∃ M N : I ⥤ Type v,
        ¬ Function.Injective (CategoryTheory.Limits.prodComparison (CategoryTheory.Limits.colim : (I ⥤ Type v) ⥤ Type v) M N) := by
  refine ⟨CategoryTheory.Limits.WalkingParallelPair, inferInstance, fun x y => ⟨one, ?_, ?_, trivial⟩,
    boolNotParallelPair, boolNotParallelPair, ?_⟩
  · cases x
    exacts [CategoryTheory.Limits.WalkingParallelPairHom.left, 𝟙 _]
  · cases y
    exacts [CategoryTheory.Limits.WalkingParallelPairHom.left, 𝟙 _]
  set M : CategoryTheory.Limits.WalkingParallelPair ⥤ Type v := boolNotParallelPair.{v}
  have key : ∀ {P : CategoryTheory.Limits.WalkingParallelPair ⥤ Type v} (f : M ⨯ M ⟶ P)
      (g : CategoryTheory.Limits.colim.obj M ⨯ CategoryTheory.Limits.colim.obj M ⟶ CategoryTheory.Limits.colim.obj P),
      CategoryTheory.Limits.prodComparison (CategoryTheory.Limits.colim : (CategoryTheory.Limits.WalkingParallelPair ⥤ Type v) ⥤ Type v) M M ≫ g = CategoryTheory.Limits.colim.map f →
      ∀ (k : CategoryTheory.Limits.WalkingParallelPair) (w : (M ⨯ M).obj k),
      g (CategoryTheory.Limits.prodComparison (CategoryTheory.Limits.colim : (CategoryTheory.Limits.WalkingParallelPair ⥤ Type v) ⥤ Type v) M M
          (CategoryTheory.Limits.colimit.ι (M ⨯ M) k w)) = CategoryTheory.Limits.colimit.ι P k (f.app k w) := by
    intro P f g hfg k w
    have e1 := CategoryTheory.ConcreteCategory.congr_hom hfg (CategoryTheory.Limits.colimit.ι (M ⨯ M) k w)
    have e2 := CategoryTheory.ConcreteCategory.congr_hom (CategoryTheory.Limits.ι_colimMap f k) w
    simp only [CategoryTheory.ConcreteCategory.comp_apply, CategoryTheory.Limits.colim_map] at e1 e2
    exact e1.trans e2
  -- the comparison only sees the classes of the two coordinates
  have hcomp : ∀ a b c d : M.obj one, CategoryTheory.Limits.colimit.ι M one a = CategoryTheory.Limits.colimit.ι M one c →
      CategoryTheory.Limits.colimit.ι M one b = CategoryTheory.Limits.colimit.ι M one d →
      CategoryTheory.Limits.prodComparison (CategoryTheory.Limits.colim : (CategoryTheory.Limits.WalkingParallelPair ⥤ Type v) ⥤ Type v) M M
          (CategoryTheory.Limits.colimit.ι (M ⨯ M) one (CategoryTheory.FunctorToTypes.prodMk a b)) =
        CategoryTheory.Limits.prodComparison (CategoryTheory.Limits.colim : (CategoryTheory.Limits.WalkingParallelPair ⥤ Type v) ⥤ Type v) M M
          (CategoryTheory.Limits.colimit.ι (M ⨯ M) one (CategoryTheory.FunctorToTypes.prodMk c d)) := by
    intro a b c d hac hbd
    apply (CategoryTheory.Limits.Types.binaryProductIso (CategoryTheory.Limits.colim.obj M) (CategoryTheory.Limits.colim.obj M)).toEquiv.injective
    simp only [CategoryTheory.Iso.toEquiv_fun]
    refine Prod.ext ?_ ?_
    · simp only [CategoryTheory.Limits.Types.binaryProductIso_hom_comp_fst_apply]
      rw [key _ _ (CategoryTheory.Limits.prodComparison_fst _ _ _), key _ _ (CategoryTheory.Limits.prodComparison_fst _ _ _),
        CategoryTheory.FunctorToTypes.prodMk_fst, CategoryTheory.FunctorToTypes.prodMk_fst, hac]
    · simp only [CategoryTheory.Limits.Types.binaryProductIso_hom_comp_snd_apply]
      rw [key _ _ (CategoryTheory.Limits.prodComparison_snd _ _ _), key _ _ (CategoryTheory.Limits.prodComparison_snd _ _ _),
        CategoryTheory.FunctorToTypes.prodMk_snd, CategoryTheory.FunctorToTypes.prodMk_snd, hbd]
  -- the cocone `xor` separates classes of `colim (M ⨯ M)`
  have hdesc : ∀ a b : M.obj one,
      CategoryTheory.Limits.colimit.desc (M ⨯ M) boolNotParallelPairProdXorCocone
          (CategoryTheory.Limits.colimit.ι (M ⨯ M) one (CategoryTheory.FunctorToTypes.prodMk a b)) =
        ULift.up (xor (ULift.down (α := Bool) a) (ULift.down (α := Bool) b)) := by
    intro a b
    rw [CategoryTheory.Limits.colimit.ι_desc_apply]
    change ULift.up (xor ((CategoryTheory.Limits.prod.fst (X := M)).app one (CategoryTheory.FunctorToTypes.prodMk a b)).down
      ((CategoryTheory.Limits.prod.snd (X := M)).app one (CategoryTheory.FunctorToTypes.prodMk a b)).down) = _
    rw [CategoryTheory.FunctorToTypes.prodMk_fst, CategoryTheory.FunctorToTypes.prodMk_snd]
  -- in `colim M`, the two points of `M.obj one` are identified
  have hM : CategoryTheory.Limits.colimit.ι M one (⟨true⟩ : M.obj one) = CategoryTheory.Limits.colimit.ι M one (⟨false⟩ : M.obj one) := by
    have e1 := CategoryTheory.Limits.colimit.w_apply M CategoryTheory.Limits.WalkingParallelPairHom.left (⟨false⟩ : M.obj zero)
    have e2 := CategoryTheory.Limits.colimit.w_apply M CategoryTheory.Limits.WalkingParallelPairHom.right (⟨false⟩ : M.obj zero)
    exact e2.trans e1.symm
  intro hinj
  have hne := congrArg (CategoryTheory.Limits.colimit.desc (M ⨯ M) boolNotParallelPairProdXorCocone)
    (hinj (hcomp ⟨true⟩ ⟨false⟩ ⟨false⟩ ⟨false⟩ hM rfl))
  have h := (hdesc ⟨true⟩ ⟨false⟩).symm.trans (hne.trans (hdesc ⟨false⟩ ⟨false⟩))
  exact absurd (congrArg ULift.down h) (by decide)

/-- **Stacks 09WQ.** Let `I` be a category in which every pair of objects `x, y` admits
an object `z` with morphisms `x ⟶ z` and `y ⟶ z`. Then

1. for all diagrams of sets `M, N` over `I`, the comparison
   `colim (M ⨯ N) ⟶ colim M ⨯ colim N` is surjective;
2. in general colimits of diagrams of sets over such index categories do not commute
   with finite nonempty products: there are such an `I` and diagrams `M, N` for which
   the comparison is not injective.

Part (1) is `surjective_prodComparison_colim`, part (2) is
`exists_not_injective_prodComparison_colim`. The instance `HasColimitsOfShape I (Type v)`
in part (1) only makes the colimit functor available; it holds for every small `I`. -/
@[stacks 09WQ]
theorem colim_prod_surjective_and_not_injective :
    (∀ (I : Type u) [CategoryTheory.Category.{v} I] [CategoryTheory.Limits.HasColimitsOfShape I (Type v)],
      (∀ x y : I, ∃ (z : I) (_ : x ⟶ z) (_ : y ⟶ z), True) →
      ∀ M N : I ⥤ Type v,
        Function.Surjective (CategoryTheory.Limits.prodComparison (CategoryTheory.Limits.colim : (I ⥤ Type v) ⥤ Type v) M N)) ∧
    ∃ (I : Type) (_ : CategoryTheory.SmallCategory I),
      (∀ x y : I, ∃ (z : I) (_ : x ⟶ z) (_ : y ⟶ z), True) ∧
      ∃ M N : I ⥤ Type v,
        ¬ Function.Injective (CategoryTheory.Limits.prodComparison (CategoryTheory.Limits.colim : (I ⥤ Type v) ⥤ Type v) M N) :=
  ⟨fun _ _ _ h M N => surjective_prodComparison_colim h M N,
    exists_not_injective_prodComparison_colim⟩

end CategoryTheory.Limits
end Stacks
