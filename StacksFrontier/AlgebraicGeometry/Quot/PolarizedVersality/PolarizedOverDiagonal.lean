module

public import StacksFrontier.AlgebraicGeometry.Quot.PolarizedVersality.PolarizedOverLimit
public import StacksFrontier.AlgebraicGeometry.Quot.PolarizedDiagonal
public import StacksFrontier.CategoryTheory.Sites.Stack.MorPresheafOfLifts

/-!
# The diagonal of `S-𝒫olarized` is representable by algebraic spaces

For an object `U` of the big fppf site of `S` and two objects `x`, `y` of `S-𝒫olarized` over `U`,
the presheaf `Isom(x, y)` on `(Sch/U)_{fppf}` is the presheaf `Isom(x, y)` of the underlying
polarized families, read over a terminal base. Consequently the diagonal of `S-𝒫olarized` is
representable by algebraic spaces.

## Main results

* `AlgebraicGeometry.PolarizedVersality.PolarizedOver.isomPresheafIso`: the isomorphism presheaf
  of two objects of `S-𝒫olarized` is that of the underlying polarized families.
* `AlgebraicGeometry.PolarizedVersality.PolarizedOver.hasRepresentableDiagonal_stack`: the
  diagonal of `S-𝒫olarized` is representable by algebraic spaces.

## References

* [Stacks Project, Tag 0D42](https://stacks.math.columbia.edu/tag/0D42)
* [Stacks Project, Tag 045G](https://stacks.math.columbia.edu/tag/045G)
* [Stacks Project, Tag 02ZB](https://stacks.math.columbia.edu/tag/02ZB)
-/

namespace Stacks
@[expose] public noncomputable section

universe u

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Functor Opposite

attribute [local implicit_reducible] CategoryTheory.Functor.Fiber
  CategoryTheory.Functor.Fiber.fiberInclusion

namespace AlgebraicGeometry.PolarizedVersality.PolarizedOver
open scoped _root_.AlgebraicGeometry

variable {B : BigFppfSite.{u}} {S : AlgebraicGeometry.Scheme.{u}} {hS : B.Contains S} {T : AlgebraicGeometry.Scheme.{u}}
  {hT' : B.Contains T} (hT : IsTerminal (B.obj hT'))

/-- The fibres of a category fibred in groupoids are groupoids. -/
theorem isGroupoid_fiber {𝒳 C : Type*} [Category 𝒳] [Category C] (p : 𝒳 ⥤ C)
    [p.IsFibered] (hp : (CategoryTheory.Functor.IsFiberedInGroupoids p)) (V : C) : IsGroupoid (p.Fiber V) where
  all_isIso {a b} φ := by
    have : p.IsHomLift (𝟙 V) φ.val := φ.property
    have := hp.isStronglyCartesian_homLift (𝟙 V) φ.val
    have : IsIso φ.val := IsStronglyCartesian.isIso_of_base_isIso p (𝟙 V) φ.val
    have hinv : p.IsHomLift (𝟙 V) (CategoryTheory.inv φ.val) := by
      simpa using (inferInstance : p.IsHomLift (CategoryTheory.inv (𝟙 V)) (CategoryTheory.inv φ.val))
    exact ⟨⟨CategoryTheory.inv φ.val, hinv⟩, Fiber.hom_ext (IsIso.hom_inv_id φ.val),
      Fiber.hom_ext (IsIso.inv_hom_id φ.val)⟩

/-- The chosen pullbacks of a fibred category form a system of cartesian lifts. -/
abbrev chosenLiftSystem {𝒳 C : Type*} [Category 𝒳] [Category C] (p : 𝒳 ⥤ C)
    [p.IsFibered] {U : C} (x : p.Fiber U) : CategoryTheory.Functor.CartesianLiftSystem p x where
  obj f := (CategoryTheory.Functor.pullbackFiber p x f.hom).val
  hom f := IsPreFibered.pullbackMap x.property f.hom
  isStronglyCartesian f := IsFibered.isStronglyCartesian_of_isCartesian p f.hom _
  trans h := CategoryTheory.Functor.pullbackFiberMap p x h
  trans_isHomLift _ := inferInstance
  trans_hom h := CategoryTheory.Functor.pullbackFiberMap_fac p x h

variable {U : BigFppfOver B S hS} (x : (projection B S hS).Fiber U)

/-- The chosen pullbacks of the polarized family of `x` along the morphisms of the site of `S`
into `U`, lifted to `S-𝒫olarized`: a system of cartesian lifts of `x`. -/
abbrev liftSystem : CategoryTheory.Functor.CartesianLiftSystem (projection B S hS) x where
  obj f := ofBase (CategoryTheory.Functor.pullbackFiber (polarizedSliceProjection B hT' hT) (toSliceFiber hT x)
      ((toTerminal hT).map f.hom)).val f.left (congrArg Comma.left (CategoryTheory.Functor.pullbackFiber
        (polarizedSliceProjection B hT' hT) (toSliceFiber hT x)
            ((toTerminal hT).map f.hom)).property)
  hom f := liftHom (projection_obj_ofBase _ _ _) x.property f.hom
    (IsPreFibered.pullbackMap (toSliceFiber hT x).property ((toTerminal hT).map f.hom))
    (CategoryTheory.Functor.isHomLift_left_of_sliceAtTerminal (polarizedProjection B) hT ((toTerminal hT).map f.hom) _
      (inferInstance : (polarizedSliceProjection B hT' hT).IsHomLift ((toTerminal hT).map f.hom)
        (IsPreFibered.pullbackMap (toSliceFiber hT x).property ((toTerminal hT).map f.hom))))
  isStronglyCartesian f :=
    @CategoryTheory.Functor.IsFiberedInGroupoids.isStronglyCartesian_homLift _ _ _ _ _
      (isFiberedInGroupoids_projection B S hS) _ _ _ _ f.hom _ <|
      isHomLift_liftHom (projection_obj_ofBase _ _ _) x.property f.hom
        (IsPreFibered.pullbackMap (toSliceFiber hT x).property ((toTerminal hT).map f.hom))
        (CategoryTheory.Functor.isHomLift_left_of_sliceAtTerminal (polarizedProjection B) hT ((toTerminal hT).map f.hom) _
          (inferInstance : (polarizedSliceProjection B hT' hT).IsHomLift ((toTerminal hT).map f.hom)
            (IsPreFibered.pullbackMap (toSliceFiber hT x).property ((toTerminal hT).map f.hom))))
  trans h := liftHom (projection_obj_ofBase _ _ _) (projection_obj_ofBase _ _ _) h.left
    (CategoryTheory.Functor.pullbackFiberMap (polarizedSliceProjection B hT' hT) (toSliceFiber hT x)
      ((Over.post (toTerminal hT)).map h))
    (CategoryTheory.Functor.isHomLift_left_of_sliceAtTerminal (polarizedProjection B) hT ((toTerminal hT).map h.left) _
      (CategoryTheory.Functor.pullbackFiberMap_isHomLift (polarizedSliceProjection B hT' hT) (toSliceFiber hT x)
        ((Over.post (toTerminal hT)).map h)))
  trans_isHomLift _ := isHomLift_liftHom _ _ _ _ _
  trans_hom h := PolarizedFamilyOver.Hom.ext
    (CategoryTheory.Functor.pullbackFiberMap_fac (polarizedSliceProjection B hT' hT) (toSliceFiber hT x)
      ((Over.post (toTerminal hT)).map h))

variable (y : (projection B S hS).Fiber U)

/-- The morphisms of `S-𝒫olarized` out of the lift of `x` along `f` into `y`, over `f`, are the
morphisms of polarized families over the underlying morphism. -/
def homOverEquiv (f : Over U) :
    (liftSystem hT x).homOver y.val f ≃
      (chosenLiftSystem (polarizedSliceProjection B hT' hT) (toSliceFiber hT x)).homOver
        y.val.polarized ((Over.post (toTerminal hT)).obj f) where
  toFun φ := ⟨φ.val.polarizedHom, isHomLift_slice hT _ φ.val.polarizedHom
    (projection_obj_ofBase _ _ _) y.property (isHomLift_polarizedProjection f.hom φ.val φ.property)⟩
  invFun φ := ⟨liftHom (projection_obj_ofBase _ _ _) y.property f.hom φ.val
      (CategoryTheory.Functor.isHomLift_left_of_sliceAtTerminal (polarizedProjection B) hT _ φ.val φ.property),
    isHomLift_liftHom _ _ _ _ _⟩
  left_inv _ := Subtype.ext (PolarizedFamilyOver.Hom.ext rfl)
  right_inv _ := rfl

/-- **The presheaf of morphisms of `S-𝒫olarized` is that of the underlying polarized families**,
read through the functor `Over U ⥤ Over U'` of the site over a terminal base. -/
def morPresheafIso :
    (Over.post (toTerminal hT)).op ⋙
        CategoryTheory.Functor.morPresheaf (polarizedSliceProjection B hT' hT) (toSliceFiber hT x) (toSliceFiber hT y) ≅
      CategoryTheory.Functor.morPresheaf (projection B S hS) x y :=
  (liftSystem hT x).morPresheafIso y _
    (fun f => ((chosenLiftSystem (polarizedSliceProjection B hT' hT)
      (toSliceFiber hT x)).morPresheafEquiv (toSliceFiber hT y)
        ((Over.post (toTerminal hT)).obj f)).trans (homOverEquiv hT x y f).symm)
    (fun {_ _} h q => PolarizedFamilyOver.Hom.ext
      ((chosenLiftSystem (polarizedSliceProjection B hT' hT)
        (toSliceFiber hT x)).morPresheafEquiv_morRestrict
          (toSliceFiber hT y) ((Over.post (toTerminal hT)).map h) q))

/-- The iterated slice of the site of `S` at `U`, read over the terminal base, is the iterated
slice of the site of the terminal base at `U` read there. -/
def iteratedSliceIso :
    Over.iteratedSliceBackward U ⋙ Over.post (toTerminal hT) ≅
      Over.iteratedSliceBackward ((toTerminal hT).obj U) :=
  NatIso.ofComponents
    (fun _ => Over.isoMk (Over.isoMk (Iso.refl _) (hT.hom_ext _ _))
      (Over.OverMorphism.ext (Category.id_comp _)))
    (fun {_ _} _ => Over.OverMorphism.ext (Over.OverMorphism.ext
      ((Category.comp_id _).trans (Category.id_comp _).symm)))

/-- **`Isom(x, y)` for `S-𝒫olarized` is `Isom(x, y)` for the underlying polarized families**, on
the big fppf site of the base of `x` and `y`. -/
def isomPresheafIso :
    (Over.iteratedSliceBackward U).op ⋙ (CategoryTheory.Functor.isomPresheaf (projection B S hS) x y) ≅
      (Over.iteratedSliceBackward ((toTerminal hT).obj U)).op ⋙
        (CategoryTheory.Functor.isomPresheaf (polarizedSliceProjection B hT' hT) (toSliceFiber hT x) (toSliceFiber hT y)) :=
  letI : (polarizedSliceProjection B hT' hT).IsFibered :=
    (polarizedProjection_isFiberedInGroupoids_unconditional.sliceAtTerminal hT).isFibered
  isoWhiskerLeft _ (CategoryTheory.Functor.isomPresheafIsoMorPresheafOfGroupoid (projection B S hS)
      (isGroupoid_fiber _ (isFiberedInGroupoids_projection B S hS)) x y ≪≫
      (morPresheafIso hT x y).symm) ≪≫
    isoWhiskerRight (NatIso.op (iteratedSliceIso (U := U) hT)).symm
      (CategoryTheory.Functor.morPresheaf (polarizedSliceProjection B hT' hT) (toSliceFiber hT x) (toSliceFiber hT y)) ≪≫
    isoWhiskerLeft _ (CategoryTheory.Functor.isomPresheafIsoMorPresheafOfGroupoid (polarizedSliceProjection B hT' hT)
      (isGroupoid_fiber _ (polarizedProjection_isFiberedInGroupoids_unconditional.sliceAtTerminal
        hT)) (toSliceFiber hT x) (toSliceFiber hT y)).symm

variable (B S hS) in
/-- **The diagonal of `S-𝒫olarized` is representable by algebraic spaces.** -/
theorem hasRepresentableDiagonal_stack : Stack.HasRepresentableDiagonal B S hS (stack B S hS) := by
  refine (Stack.hasRepresentableDiagonal_iff_isAlgebraicSpaceIsomPresheaf B S hS _).2 ?_
  intro U x y
  have hZ : B.Contains (AlgebraicGeometry.Spec (CommRingCat.of (ULift.{u} ℤ))) := by
    change (AlgebraicGeometry.Scheme.size (AlgebraicGeometry.Spec (CommRingCat.of (ULift.{u} ℤ)))) < B.cutoff
    rw [Scheme.size_Spec]
    simpa using B.aleph0_lt_cutoff
  let hT := isTerminal_obj_specULiftZ B hZ
  obtain ⟨F, hF, ⟨e⟩⟩ := (Stack.hasRepresentableDiagonal_iff_isAlgebraicSpaceIsomPresheaf B _ hZ
    _).1 (hasRepresentableDiagonal_polarizedStackUnconditional B hZ hT) ((toTerminal hT).obj U)
    (toSliceFiber hT x) (toSliceFiber hT y)
  exact ⟨F, hF, ⟨e ≪≫ isoWhiskerRight (isomPresheafIso hT x y).symm uliftFunctor⟩⟩

end AlgebraicGeometry.PolarizedVersality.PolarizedOver

end
end Stacks
