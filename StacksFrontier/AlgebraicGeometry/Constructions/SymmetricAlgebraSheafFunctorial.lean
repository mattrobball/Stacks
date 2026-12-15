module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.UngradedRealizationFunctorial
public import StacksFrontier.AlgebraicGeometry.Constructions.VectorBundleOfModule
public import StacksFrontier.AlgebraicGeometry.AffineAlgebraEquivalence2.UniversalProperty
public import StacksFrontier.AlgebraicGeometry.RelativeSpecEssSurj.Basic
import StacksCore.Tactic.EgaSgaAttribute

/-!
# Functoriality of `Sym` and of the vector bundle `𝐕(ℱ)` in the module

A morphism `f : ℱ ⟶ 𝒢` of `𝒪_X`-modules induces a morphism of sheaves of commutative
`𝒪_X`-algebras

`Sym(f) : Sym(ℱ) ⟶ Sym(𝒢)`

and hence, contravariantly, a morphism of schemes over `X`

`𝐕(f) : 𝐕(𝒢) ⟶ 𝐕(ℱ)`,

both compatibly with identities and composition.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.symmetricAlgebraUnitalHom`: the unital homomorphism of
  sheaves of graded algebras `Sym(ℱ) ⟶ Sym(𝒢)` induced by `f : ℱ ⟶ 𝒢`.
* `AlgebraicGeometry.Scheme.Modules.symmetricAlgebraSheafMap`: `Sym(f) : Sym(ℱ) ⟶ Sym(𝒢)` as a
  morphism of sheaves of commutative `𝒪_X`-algebras, and `symmetricAlgebraSheafFunctor` the
  functor from `𝒪_X`-modules to sheaves of commutative `𝒪_X`-algebras it assembles into.
* `AlgebraicGeometry.Scheme.Modules.vectorBundleMap`: `𝐕(f) : 𝐕(𝒢) ⟶ 𝐕(ℱ)` as a morphism of
  schemes over `X`.

## Main results

* `Stacks.RelativeSpec.gradedAlgebraSheafMap_id` and `gradedAlgebraSheafMap_comp`: functoriality
  of `Stacks.RelativeSpec.gradedAlgebraSheafMap`.
* `AlgebraicGeometry.Scheme.Modules.symmetricAlgebraSheafMap_id` and
  `symmetricAlgebraSheafMap_comp`: functoriality of `Sym` in the module, and
  `symmetricAlgebraSheafMap_ungradedIncl` the formula on a homogeneous local section.
* `AlgebraicGeometry.Scheme.Modules.pushforwardAlgebraMap_vectorBundleMap`: `𝐕(f)` is the
  morphism of schemes over `X` classified by `Sym(f)` under the universal property of the
  relative spectrum.
* `AlgebraicGeometry.Scheme.Modules.vectorBundleMap_id` and `vectorBundleMap_comp`:
  functoriality of `𝐕` in the module.

## References

* [Stacks Project, Section 17.21](https://stacks.math.columbia.edu/tag/01CF)
* [Stacks Project, Tag 01M2](https://stacks.math.columbia.edu/tag/01M2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open Stacks.AffineAlgebraEquivalence

universe u

/-! ### The algebra sheaf of a sheaf of graded algebras is functorial -/

namespace Stacks.RelativeSpec

variable (X : Scheme.{u}) (A B D : SheafOfModules.GradedAlgebra.{u, u} X.ringCatSheaf)
  (hA : ∀ (i j : ℤ) (W : (Opens ↥X)ᵒᵖ) (a : (A.piece i).val.obj W) (b : (A.piece j).val.obj W),
    HEq ((A.mul i j).app W a b) ((A.mul j i).app W b a))
  (hB : ∀ (i j : ℤ) (W : (Opens ↥X)ᵒᵖ) (a : (B.piece i).val.obj W) (b : (B.piece j).val.obj W),
    HEq ((B.mul i j).app W a b) ((B.mul j i).app W b a))

/-- The underlying morphism of sheaves of commutative rings of the algebra sheaf map induced by
`ψ` is the ungraded realization `SheafOfModules.GradedAlgebra.ungradedCommSheafMap ψ`. -/
@[simp]
theorem gradedAlgebraSheafMap_right (ψ : SheafOfModules.GradedAlgebra.UnitalHom A B) :
    (gradedAlgebraSheafMap X ψ hA hB).right =
      SheafOfModules.GradedAlgebra.ungradedCommSheafMap ψ hA hB :=
  rfl

/-- The algebra sheaf map of the identity is the identity. -/
theorem gradedAlgebraSheafMap_id :
    gradedAlgebraSheafMap X (SheafOfModules.GradedAlgebra.UnitalHom.id A) hA hA =
      𝟙 (gradedAlgebraSheaf X A hA) :=
  Under.UnderMorphism.ext (SheafOfModules.GradedAlgebra.ungradedCommSheafMap_id hA)

/-- The algebra sheaf map of a composite is the composite of the algebra sheaf maps. -/
theorem gradedAlgebraSheafMap_comp
    (hD : ∀ (i j : ℤ) (W : (Opens ↥X)ᵒᵖ) (a : (D.piece i).val.obj W)
      (b : (D.piece j).val.obj W), HEq ((D.mul i j).app W a b) ((D.mul j i).app W b a))
    (ψ : SheafOfModules.GradedAlgebra.UnitalHom A B)
    (χ : SheafOfModules.GradedAlgebra.UnitalHom B D) :
    gradedAlgebraSheafMap X (ψ.comp χ) hA hD =
      gradedAlgebraSheafMap X ψ hA hB ≫ gradedAlgebraSheafMap X χ hB hD :=
  Under.UnderMorphism.ext
    (SheafOfModules.GradedAlgebra.ungradedCommSheafMap_comp hA hB hD ψ χ)

end Stacks.RelativeSpec

/-! ### `Sym` is functorial in the module -/

namespace AlgebraicGeometry.Scheme.Modules

variable (X : Scheme.{u}) {F G H : SheafOfModules.{u} X.ringCatSheaf}

/-- The unital homomorphism of sheaves of graded algebras `Sym(ℱ) ⟶ Sym(𝒢)` induced by a
morphism `f : ℱ ⟶ 𝒢` of `𝒪_X`-modules: the unique one extending `f` followed by the degree-one
generator of `Sym(𝒢)`. -/
def _root_.Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraUnitalHom (f : F ⟶ G) :
    Stacks.SheafOfModules.GradedAlgebra.UnitalHom (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebra X F) (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebra X G) :=
  Stacks.SheafOfModules.GradedAlgebra.IsUniversal.descComp
    (Stacks.AlgebraicGeometry.Scheme.Modules.isSymmetricAlgebra_symmetricAlgebra X F) f (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraGen X G)
    (Stacks.SheafOfModules.GradedAlgebra.pairwiseCommutes_comp f
      (Stacks.AlgebraicGeometry.Scheme.Modules.isSymmetricAlgebra_symmetricAlgebra X G).1)

/-- The induced homomorphism extends `f`: in degree one it carries the generator of `Sym(ℱ)` to
the image under `f` of the generator of `Sym(𝒢)`. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraGen_comp_symmetricAlgebraUnitalHom (f : F ⟶ G) :
    Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraGen X F ≫ (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraUnitalHom X f).app 1 =
      f ≫ Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraGen X G :=
  Stacks.SheafOfModules.GradedAlgebra.IsUniversal.descComp_extends
    (Stacks.AlgebraicGeometry.Scheme.Modules.isSymmetricAlgebra_symmetricAlgebra X F) f (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraGen X G) _

/-- The homomorphism induced by the identity is the identity. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraUnitalHom_id :
    Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraUnitalHom X (𝟙 F) =
      Stacks.SheafOfModules.GradedAlgebra.UnitalHom.id (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebra X F) :=
  Stacks.SheafOfModules.GradedAlgebra.IsUniversal.descComp_id
    (Stacks.AlgebraicGeometry.Scheme.Modules.isSymmetricAlgebra_symmetricAlgebra X F) _

/-- The homomorphism induced by a composite is the composite of the induced homomorphisms. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraUnitalHom_comp (f : F ⟶ G) (g : G ⟶ H) :
    Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraUnitalHom X (f ≫ g) =
      (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraUnitalHom X f).comp (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraUnitalHom X g) :=
  Stacks.SheafOfModules.GradedAlgebra.IsUniversal.descComp_comp
    (Stacks.AlgebraicGeometry.Scheme.Modules.isSymmetricAlgebra_symmetricAlgebra X F) (Stacks.AlgebraicGeometry.Scheme.Modules.isSymmetricAlgebra_symmetricAlgebra X G)
    f g (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraGen X H) _ _ _

/-- **`Sym(f) : Sym(ℱ) ⟶ Sym(𝒢)`, the morphism of sheaves of commutative `𝒪_X`-algebras induced
by a morphism `f : ℱ ⟶ 𝒢` of `𝒪_X`-modules.** -/
@[ega "II 1.7.4" "special case"]
def _root_.Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraSheafMap (f : F ⟶ G) :
    Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraSheaf X F ⟶ Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraSheaf X G :=
  Stacks.RelativeSpec.gradedAlgebraSheafMap X (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraUnitalHom X f)
    (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebra_mul_comm X F) (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebra_mul_comm X G)

/-- `Sym(f)` carries a homogeneous local section of `Sym(ℱ)` of degree `n` to its image under the
degree-`n` component of the induced homomorphism. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraSheafMap_ungradedIncl (f : F ⟶ G) (W : X.Opensᵒᵖ) (n : ℤ)
    (x : ((Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebra X F).piece n).val.obj W) :
    ((Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraSheafMap X f).right.hom.app W).hom
        ((Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebra X F).ungradedIncl n x) =
      (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebra X G).ungradedIncl n
        (((Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraUnitalHom X f).app n).val.app W x) :=
  Stacks.SheafOfModules.GradedAlgebra.ungradedIncl_ungradedSheafMap
    (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraUnitalHom X f) n x

/-- `Sym` is functorial: the identity induces the identity. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraSheafMap_id :
    Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraSheafMap X (𝟙 F) = 𝟙 (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraSheaf X F) := by
  rw [Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraSheafMap, Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraUnitalHom_id]
  exact Stacks.RelativeSpec.gradedAlgebraSheafMap_id X (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebra X F)
    (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebra_mul_comm X F)

/-- `Sym` is functorial: a composite induces the composite. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraSheafMap_comp (f : F ⟶ G) (g : G ⟶ H) :
    Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraSheafMap X (f ≫ g) =
      Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraSheafMap X f ≫ Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraSheafMap X g := by
  rw [Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraSheafMap, Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraUnitalHom_comp]
  exact Stacks.RelativeSpec.gradedAlgebraSheafMap_comp X (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebra X F)
    (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebra X G) (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebra X H) (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebra_mul_comm X F)
    (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebra_mul_comm X G) (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebra_mul_comm X H)
    (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraUnitalHom X f) (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraUnitalHom X g)

/-- **The symmetric algebra as a functor from `𝒪_X`-modules to sheaves of commutative
`𝒪_X`-algebras.** -/
@[ega "II 1.7.4" "special case"]
def _root_.Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraSheafFunctor :
    SheafOfModules.{u} X.ringCatSheaf ⥤ Stacks.RelativeSpec.AlgebraSheaf X where
  obj F := Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraSheaf X F
  map f := Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraSheafMap X f
  map_id _ := Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraSheafMap_id X
  map_comp f g := Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraSheafMap_comp X f g

/-! ### The vector bundle `𝐕(ℱ)` is functorial in the module -/

section VectorBundle

variable [F.IsQuasicoherent] [G.IsQuasicoherent] [H.IsQuasicoherent]

/-- The vector bundle `𝐕(ℱ)` together with its projection, as an object of the category of
schemes over `X`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleOver : Over X := Over.mk (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleToBase X F)

/-- The structure morphism of the vector bundle `𝐕(ℱ)`, as an object over `X`, is affine. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Modules.isAffineHom_vectorBundleOver : IsAffineHom (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleOver X (F := F)).hom :=
  Stacks.AlgebraicGeometry.Scheme.Modules.isAffineHom_vectorBundleToBase X F

/-- The comparison isomorphism `(𝐕(ℱ) ⟶ X)_* 𝒪 ≅ Sym(ℱ)`. -/
def _root_.Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundlePushforwardIso :
    pushforwardAlgebra (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleOver X (F := F)).hom ≅ Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraSheaf X F :=
  pushforwardAlgebraIso (Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraSheaf X F)

/-- `𝐕(f) : 𝐕(𝒢) ⟶ 𝐕(ℱ)`, the morphism of schemes over `X` induced by a morphism
`f : ℱ ⟶ 𝒢` of quasi-coherent `𝒪_X`-modules: the morphism classified by `Sym(f)` under the
universal property of the relative spectrum. -/
def _root_.Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleMap (f : F ⟶ G) :
    Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleOver X (F := G) ⟶ Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleOver X (F := F) :=
  haveI := Stacks.AlgebraicGeometry.Scheme.Modules.isAffineHom_vectorBundleOver X (F := F)
  (overHomEquivAlgebraHom (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleOver X (F := G)) (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleOver X (F := F))).symm
    ((Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundlePushforwardIso X (F := F)).hom ≫ Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraSheafMap X f ≫
      (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundlePushforwardIso X (F := G)).inv)

/-- `𝐕(f)` is the morphism over `X` classified by `Sym(f)`: its canonical map on pushed-forward
structure sheaves is `Sym(f)`, read through the two comparison isomorphisms. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Modules.pushforwardAlgebraMap_vectorBundleMap (f : F ⟶ G) :
    haveI := Stacks.AlgebraicGeometry.Scheme.Modules.isAffineHom_vectorBundleOver X (F := F)
    pushforwardAlgebraMap (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleMap X f) =
      (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundlePushforwardIso X (F := F)).hom ≫ Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraSheafMap X f ≫
        (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundlePushforwardIso X (F := G)).inv :=
  have := Stacks.AlgebraicGeometry.Scheme.Modules.isAffineHom_vectorBundleOver X (F := F)
  (overHomEquivAlgebraHom_apply (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleMap X f)).symm.trans
    (Equiv.apply_symm_apply _ _)

/-- `𝐕(f)` commutes with the projections `vectorBundleToBase` of the two vector bundles to `X`. -/
@[reassoc]
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleMap_left_comp (f : F ⟶ G) :
    (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleMap X f).left ≫ Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleToBase X F = Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleToBase X G :=
  Over.w (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleMap X f)

/-- `𝐕` is functorial: the identity induces the identity. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleMap_id : Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleMap X (𝟙 F) = 𝟙 (Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleOver X (F := F)) := by
  have := Stacks.AlgebraicGeometry.Scheme.Modules.isAffineHom_vectorBundleOver X (F := F)
  refine eq_of_pushforwardAlgebraMap_eq ?_
  rw [Stacks.AlgebraicGeometry.Scheme.Modules.pushforwardAlgebraMap_vectorBundleMap, Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraSheafMap_id, Category.id_comp,
    Iso.hom_inv_id, pushforwardAlgebraMap_id]

/-- `𝐕` is functorial: a composite induces the composite, contravariantly. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleMap_comp (f : F ⟶ G) (g : G ⟶ H) :
    Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleMap X (f ≫ g) = Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleMap X g ≫ Stacks.AlgebraicGeometry.Scheme.Modules.vectorBundleMap X f := by
  have := Stacks.AlgebraicGeometry.Scheme.Modules.isAffineHom_vectorBundleOver X (F := F)
  have := Stacks.AlgebraicGeometry.Scheme.Modules.isAffineHom_vectorBundleOver X (F := G)
  refine eq_of_pushforwardAlgebraMap_eq ?_
  rw [Stacks.AlgebraicGeometry.Scheme.Modules.pushforwardAlgebraMap_vectorBundleMap, pushforwardAlgebraMap_comp,
    Stacks.AlgebraicGeometry.Scheme.Modules.pushforwardAlgebraMap_vectorBundleMap, Stacks.AlgebraicGeometry.Scheme.Modules.pushforwardAlgebraMap_vectorBundleMap,
    Stacks.AlgebraicGeometry.Scheme.Modules.symmetricAlgebraSheafMap_comp]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

end VectorBundle

end AlgebraicGeometry.Scheme.Modules

end
