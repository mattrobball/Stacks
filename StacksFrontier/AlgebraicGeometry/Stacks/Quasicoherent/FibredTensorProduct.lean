module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.Monoidal
public import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.Descent.Smallness
public import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.Modules
public import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.TensorProduct
public import StacksCore.Tactic.StacksAttribute

/-!
# Tensor products of module sheaves on the associated sites of a fibred category

A category fibred in groupoids over the big fppf category of schemes over `S` carries five
associated topologies, all on the same category and all with the same structure sheaf. That
structure sheaf is the structure sheaf of a ringed site, so sheaves of modules on each of the five
sites have a tensor product, and the tensor product formed on any one of them is the tensor
product in the category of sheaves of modules for the inherited fppf topology: a bilinear map into
any fppf sheaf of modules factors through it uniquely.

## Main definitions

* `AlgebraicGeometry.FibredSite.monoidalCategory` is the monoidal structure on sheaves of
  modules on an associated site of the fibred category.
* `Stacks.Modules.toTensorSheaf` is the pure-tensor bilinear map from a pair of sheaves of
  modules on a ringed site into the sheafification of their objectwise tensor product.
* `AlgebraicGeometry.FibredSite.tensorSheaf` is that sheafification on an associated site, and
  `AlgebraicGeometry.FibredSite.toTensorSheaf` its pure-tensor bilinear map.

## Main results

* `AlgebraicGeometry.FibredSite.ringStructureSheafCore_eq_structureSheaf`: the coefficient
  sheaf of rings of an associated site is the structure sheaf of a ringed site, on the nose.
* `Stacks.Modules.existsUnique_hom_toTensorSheaf`: the sheafification of the objectwise tensor
  product of two sheaves of modules on a ringed site is their tensor product in the category of
  sheaves of modules for *every* topology finer than the one it is formed on.
* `AlgebraicGeometry.FibredSite.existsUnique_hom_tensorSheaf`: consequently the tensor product
  formed on any associated site of the fibred category is the tensor product in the category of
  sheaves of modules for the inherited fppf topology.

## Implementation notes

`Stacks.SheafOfModules.Tensor.sheafTensor` sheafifies with the sealed
`Stacks.SheafOfModules.Tensor.sheafification`, so the pure-tensor map is the unit of its
adjunction `Stacks.SheafOfModules.Tensor.sheafificationAdjunction`, not Mathlib's
`PresheafOfModules.sheafificationAdjunction`. Its local injectivity and surjectivity are the
sealed instances, supplied as terms: the objectwise tensor product is a presheaf of modules over
`𝒪 ⋙ forget₂ CommRingCat RingCat`, the instances are stated over `(ringSheaf _).obj`, and the two
rings agree only after unfolding `Stacks.SheafOfModules.Tensor.ringSheaf`, which instance
synthesis does not do.

## References

* [Stacks Project, Tag 06WN](https://stacks.math.columbia.edu/tag/06WN)
* [Stacks Project, Tag 06TV](https://stacks.math.columbia.edu/tag/06TV)
* [Stacks Project, Tag 05NA](https://stacks.math.columbia.edu/tag/05NA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u v w

namespace Stacks.Modules

open _root_.AlgebraicGeometry
open Stacks.SheafOfModules.TensorSheafification (structureRingPresheaf)

variable {C : Type v} [Category.{w} C] {J : GrothendieckTopology C}
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{u})
  (h𝒪 : Presheaf.IsSheaf J (structureRingPresheaf 𝒪))
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasWeakSheafify J AddCommGrpCat.{u}]

/-- The pure-tensor bilinear map from a pair of sheaves of modules on a ringed site into the
sheafification of their objectwise tensor product: the unit of
`Stacks.SheafOfModules.Tensor.sheafificationAdjunction`, read as a bilinear map on sections. -/
public noncomputable def toTensorSheaf
    (F G : SheafOfModules.{u} (SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)) :
    BilinearMap 𝒪 F.val G.val (((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat)
          h𝒪⟩).obj F).obj G).val :=
  BilinearMap.ofTensorHom
    ((Stacks.SheafOfModules.Tensor.sheafificationAdjunction
        ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩).unit.app
      (PresheafOfModules.tensorObj (O := 𝒪) F.val G.val))

/-- The morphism out of the objectwise tensor product associated with the pure-tensor bilinear
map is the sheafification unit itself. -/
public theorem tensorHom_toTensorSheaf
    (F G : SheafOfModules.{u} (SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)) :
    (toTensorSheaf 𝒪 h𝒪 F G).tensorHom =
      (Stacks.SheafOfModules.Tensor.sheafificationAdjunction
          ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩).unit.app
        (PresheafOfModules.tensorObj (O := 𝒪) F.val G.val) :=
  BilinearMap.homEquiv.left_inv _

/-- The sheafification unit of the objectwise tensor product is locally injective on
sections. -/
public theorem isLocallyInjective_toTensorSheaf
    (F G : SheafOfModules.{u} (SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)) :
    Presheaf.IsLocallyInjective J (sectionsMap (toTensorSheaf 𝒪 h𝒪 F G).tensorHom) := by
  rw [tensorHom_toTensorSheaf]
  exact (Presheaf.isLocallyInjective_forget_iff J _).mpr
    (Stacks.SheafOfModules.Tensor.isLocallyInjective_sheafificationAdjunction_unit_app
      ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩ _)

/-- The sheafification unit of the objectwise tensor product is locally surjective on
sections. -/
public theorem isLocallySurjective_toTensorSheaf
    (F G : SheafOfModules.{u} (SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)) :
    Presheaf.IsLocallySurjective J (sectionsMap (toTensorSheaf 𝒪 h𝒪 F G).tensorHom) := by
  rw [tensorHom_toTensorSheaf]
  exact (Presheaf.isLocallySurjective_iff_whisker_forget J _).mp
    (Stacks.SheafOfModules.Tensor.isLocallySurjective_sheafificationAdjunction_unit_app
      ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩ _)

/-- The sheafification of the objectwise tensor product of two sheaves of modules on a ringed
site is their tensor product in the category of sheaves of modules for *every* topology finer
than the one it is formed on: a bilinear map into a presheaf of modules whose sections form a
sheaf for the finer topology factors through the pure-tensor map uniquely. -/
public theorem existsUnique_hom_toTensorSheaf {K : GrothendieckTopology C} (hJK : J ≤ K)
    (F G : SheafOfModules.{u} (SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))
    {H : PresheafOfModules.{u} (structureRingPresheaf 𝒪)}
    (hH : Presheaf.IsSheaf K (AlgebraicGeometry.SheafOfModules.moduleTypes H))
    (b : BilinearMap 𝒪 F.val G.val H) :
    ∃! f : (((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat)
          h𝒪⟩).obj F).obj G).val ⟶ H,
      ∀ (U : Cᵒᵖ) (x : F.val.obj U) (y : G.val.obj U),
        f.app U ((toTensorSheaf 𝒪 h𝒪 F G).app U x y) = b.app U x y :=
  existsUnique_hom_of_le hJK (toTensorSheaf 𝒪 h𝒪 F G)
    (isLocallyInjective_toTensorSheaf 𝒪 h𝒪 F G)
    (isLocallySurjective_toTensorSheaf 𝒪 h𝒪 F G) hH b

end Stacks.Modules

namespace AlgebraicGeometry.FibredSite

open Stacks.SheafOfModules.TensorSheafification (structureRingPresheaf)

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {𝒳 : Type v} [Category.{w} 𝒳] (p : 𝒳 ⥤ Stacks.AlgebraicGeometry.BigFppfOver B S hS)
  (hp : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids p))

/-- The ring presheaf underlying the structure sheaf of an associated site of the fibred
category is a sheaf for that topology: it is the coefficient sheaf of rings. -/
public theorem _root_.Stacks.AlgebraicGeometry.FibredSite.structureRingPresheaf_isSheaf (τ : Stacks.AlgebraicGeometry.SiteKind) :
    Presheaf.IsSheaf (Stacks.AlgebraicGeometry.BigFppfOver.associatedTopology B S hS p τ)
      (structureRingPresheaf (Stacks.AlgebraicGeometry.FibredSite.structureSheaf B S hS p hp τ).obj) :=
  (Stacks.AlgebraicGeometry.FibredSite.ringStructureSheafCore B S hS p hp τ).property

/-- The coefficient sheaf of rings of an associated site of the fibred category is the
structure sheaf of the corresponding ringed site, on the nose. -/
public theorem _root_.Stacks.AlgebraicGeometry.FibredSite.ringStructureSheafCore_eq_structureSheaf (τ : Stacks.AlgebraicGeometry.SiteKind) :
    Stacks.AlgebraicGeometry.FibredSite.ringStructureSheafCore B S hS p hp τ =
      Stacks.SheafOfModules.TensorSheafification.structureSheaf (Stacks.AlgebraicGeometry.FibredSite.structureSheaf B S hS p hp τ).obj
        (Stacks.AlgebraicGeometry.FibredSite.structureRingPresheaf_isSheaf B S hS p hp τ) :=
  rfl

variable [EssentiallySmall.{u} 𝒳]

attribute [local instance] Stacks.AlgebraicGeometry.FibredSite.hasWeakSheafify_associatedTopology
  Stacks.AlgebraicGeometry.FibredSite.wEqualsLocallyBijective_associatedTopology

/-- The monoidal structure on sheaves of modules on an associated site of the fibred category:
the tensor product is the sheafification of the objectwise tensor product and the unit is the
structure sheaf. -/
@[instance_reducible]
public noncomputable def _root_.Stacks.AlgebraicGeometry.FibredSite.monoidalCategory (τ : Stacks.AlgebraicGeometry.SiteKind) :
    MonoidalCategory (SheafOfModules.{u} (Stacks.AlgebraicGeometry.FibredSite.ringStructureSheafCore B S hS p hp τ)) :=
  letI := Stacks.AlgebraicGeometry.FibredSite.hasWeakSheafify_associatedTopology B S hS p τ
  letI := Stacks.AlgebraicGeometry.FibredSite.wEqualsLocallyBijective_associatedTopology B S hS p τ
  Stacks.SheafOfModules.monoidalCategory
    (J := Stacks.AlgebraicGeometry.BigFppfOver.associatedTopology B S hS p τ)
    (Stacks.AlgebraicGeometry.FibredSite.structureSheaf B S hS p hp τ).obj (Stacks.AlgebraicGeometry.FibredSite.structureRingPresheaf_isSheaf B S hS p hp τ)

/-- The pure-tensor bilinear map of two sheaves of modules on an associated site of the fibred
category into their tensor product. -/
public noncomputable def _root_.Stacks.AlgebraicGeometry.FibredSite.toTensorSheaf (τ : Stacks.AlgebraicGeometry.SiteKind)
    (F G : SheafOfModules.{u} (Stacks.AlgebraicGeometry.FibredSite.ringStructureSheafCore B S hS p hp τ)) :
    Stacks.Modules.BilinearMap (Stacks.AlgebraicGeometry.FibredSite.structureSheaf B S hS p hp τ).obj F.val G.val
      (((Stacks.SheafOfModules.Tensor.sheafTensor
        (Stacks.AlgebraicGeometry.FibredSite.structureSheaf B S hS p hp τ)).obj F).obj G).val :=
  letI := Stacks.AlgebraicGeometry.FibredSite.hasWeakSheafify_associatedTopology B S hS p τ
  letI := Stacks.AlgebraicGeometry.FibredSite.wEqualsLocallyBijective_associatedTopology B S hS p τ
  Stacks.Modules.toTensorSheaf (Stacks.AlgebraicGeometry.FibredSite.structureSheaf B S hS p hp τ).obj
    (Stacks.AlgebraicGeometry.FibredSite.structureRingPresheaf_isSheaf B S hS p hp τ) F G

/-- The tensor product of two sheaves of modules formed on any one of the five associated sites
of the fibred category is already the tensor product in the category of sheaves of modules for
the inherited fppf topology: every bilinear map into a presheaf of modules whose sections form
an fppf sheaf factors through the pure-tensor map uniquely. -/
public theorem _root_.Stacks.AlgebraicGeometry.FibredSite.existsUnique_hom_tensorSheaf
 (τ : Stacks.AlgebraicGeometry.SiteKind)
    (F G : SheafOfModules.{u} (Stacks.AlgebraicGeometry.FibredSite.ringStructureSheafCore B S hS p hp τ))
    {H : PresheafOfModules.{u}
      (structureRingPresheaf (Stacks.AlgebraicGeometry.FibredSite.structureSheaf B S hS p hp τ).obj)}
    (hH : Presheaf.IsSheaf (Stacks.AlgebraicGeometry.BigFppfOver.associatedTopology B S hS p .fppf)
      (Stacks.AlgebraicGeometry.SheafOfModules.moduleTypes H))
    (b : Stacks.Modules.BilinearMap (Stacks.AlgebraicGeometry.FibredSite.structureSheaf B S hS p hp τ).obj F.val G.val H) :
    ∃! f : (((Stacks.SheafOfModules.Tensor.sheafTensor
        (Stacks.AlgebraicGeometry.FibredSite.structureSheaf B S hS p hp τ)).obj F).obj G).val ⟶ H,
      ∀ (U : 𝒳ᵒᵖ) (x : F.val.obj U) (y : G.val.obj U),
        f.app U ((Stacks.AlgebraicGeometry.FibredSite.toTensorSheaf B S hS p hp τ F G).app U x y) = b.app U x y :=
  let := Stacks.AlgebraicGeometry.FibredSite.hasWeakSheafify_associatedTopology B S hS p τ
  let := Stacks.AlgebraicGeometry.FibredSite.wEqualsLocallyBijective_associatedTopology B S hS p τ
  Stacks.Modules.existsUnique_hom_toTensorSheaf (Stacks.AlgebraicGeometry.FibredSite.structureSheaf B S hS p hp τ).obj
    (Stacks.AlgebraicGeometry.FibredSite.structureRingPresheaf_isSheaf B S hS p hp τ)
    (Stacks.AlgebraicGeometry.BigFppfOver.associatedTopology_le_fppf B S hS p τ) F G hH b

end AlgebraicGeometry.FibredSite

end
