module

public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.NaiveCotangentSixTermFirstTerms
public import StacksFrontier.AlgebraicGeometry.Scheme.NaiveCotangentImmersionDegreeZero
public import StacksFrontier.Cotangent.SheavesOfRings.RingedSpaceInverseImageExt
public import StacksFrontier.Cotangent.SheavesOfRings.ThickeningLocalHom
public import StacksFrontier.Topology.Sheaves.Cohomology.SupportedComplexes.ClosedSubsetPullbackLeftExact
public import StacksFrontier.Topology.Sheaves.Functors.Pullback.UnitOnSections

/-!
# Morphisms of ringed spaces over a fixed continuous map, and the inverse image along a
homeomorphism

## Main definitions

* `AlgebraicGeometry.RingedSpace.homOverEquiv`: morphisms of ringed spaces `Z ⟶ W` lying over a
  given continuous map `β` are the morphisms `β⁻¹𝒪_W ⟶ 𝒪_Z` of sheaves of rings.
* `AlgebraicGeometry.Scheme.liftsEquivSheafHom`: for `i : X ⟶ X'` a homeomorphism on points
  (e.g. a thickening), `j : Y ⟶ Y'`, `f : X ⟶ Y` and `i ≫ pX' = f ≫ j ≫ pY'`, the morphisms of
  schemes `b : X' ⟶ Y'` over `T` with `i ≫ b = f ≫ j` are the maps
  `φ : f⁻¹𝒪_{Y'} ⟶ i⁻¹𝒪_{X'}` of sheaves of rings on `|X|` lying over `f` and under
  `(i ≫ pX')⁻¹𝒪_T`.
* `AlgebraicGeometry.Scheme.liftSourceReduction`: the reduction `f⁻¹𝒪_{Y'} ⟶ f⁻¹𝒪_Y`, with
  `liftSourceReduction_comp`.

## Main results

* `AlgebraicGeometry.RingedSpace.isIso_inverseImageProjection`: for a homeomorphism
  `i : Z ⟶ X`, the projection `(Z, i⁻¹𝒪_X) ⟶ (X, 𝒪_X)` is an isomorphism of ringed spaces.
* `AlgebraicGeometry.Scheme.isLocallySurjective_liftTargetReduction` and
  `AlgebraicGeometry.Scheme.isLocallySurjective_liftSourceReduction`: the two reductions
  `i⁻¹𝒪_{X'} ⟶ 𝒪_X` and `f⁻¹𝒪_{Y'} ⟶ f⁻¹𝒪_Y` are locally surjective when `i`, resp. `j`, is
  surjective on stalks (e.g. a closed immersion).
* `Stacks.Topology.isLocallySurjective_pullback_map`: the inverse image of a locally surjective
  map of sheaves of rings on a space is locally surjective.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace
open Stacks.SheafOfModules (ringedSpaceStructureMap)

universe u

namespace Stacks.Topology

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

/-- The inverse image of a locally surjective map of sheaves of rings is locally surjective. -/
theorem isLocallySurjective_pullback_map {F G : TopCat.Sheaf CommRingCat.{u} Y} (φ : F ⟶ G)
    (hφ : TopCat.Presheaf.IsLocallySurjective φ.hom) :
    TopCat.Presheaf.IsLocallySurjective ((TopCat.Sheaf.pullback CommRingCat.{u} f).map φ).hom := by
  rw [TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks] at hφ ⊢
  intro x t
  obtain ⟨U, hU, s, rfl⟩ := exists_ambientSection_germ f G x t
  obtain ⟨g, hg⟩ := hφ (f x) (G.presheaf.germ U (f x) hU s)
  obtain ⟨U', hU', s', rfl⟩ := F.presheaf.exists_germ_eq g
  have hx : x ∈ (Opens.map f).obj U' := hU'
  refine ⟨((TopCat.Sheaf.pullback CommRingCat.{u} f).obj F).presheaf.germ _ x hx
    (ambientSection f F (le_refl _) s'), ?_⟩
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, ← hg,
    TopCat.Presheaf.stalkFunctor_map_germ_apply, ← germ_ambientSection f G (le_refl _) x hx,
    ambientSection_eq_unit, ambientSection_eq_unit]
  congr 1
  exact (ConcreteCategory.congr_hom (congrArg (fun t => t.hom.app (Opposite.op U'))
    ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} f).unit.naturality φ)) s').symm

end Stacks.Topology

namespace AlgebraicGeometry.RingedSpace

/-- The projection `(Z, i⁻¹𝒪_X) ⟶ (X, 𝒪_X)` is an isomorphism of ringed spaces when `i` is a
homeomorphism. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSpace.isIso_inverseImageProjection (X : RingedSpace.{u, u}) {Z : TopCat.{u}}
    (i : Z ⟶ X.carrier) (hi : IsHomeomorph i) : IsIso (Stacks.AlgebraicGeometry.RingedSpace.inverseImageProjection X i) := by
  have : SheafedSpace.IsOpenImmersion (Stacks.AlgebraicGeometry.RingedSpace.inverseImageProjection X i) :=
    SheafedSpace.IsOpenImmersion.of_stalk_iso _ hi.isOpenEmbedding
      (H := Stacks.AlgebraicGeometry.RingedSpace.isIso_stalkMap_inverseImageProjection X i)
  have : Epi (Stacks.AlgebraicGeometry.RingedSpace.inverseImageProjection X i).hom.base :=
    (TopCat.epi_iff_surjective _).2 hi.surjective
  exact SheafedSpace.IsOpenImmersion.to_iso _

variable {Z W : RingedSpace.{u, u}}

/-- The morphism of ringed spaces over `β` with structure map adjoint to `φ : β⁻¹𝒪_W ⟶ 𝒪_Z`. -/
def _root_.Stacks.AlgebraicGeometry.RingedSpace.homOver (β : Z.carrier ⟶ W.carrier)
    (φ : (TopCat.Sheaf.pullback CommRingCat.{u} β).obj W.sheaf ⟶ Z.sheaf) : Z ⟶ W :=
  InducedCategory.homMk
    { base := β
      c := (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} β).homEquiv
        W.sheaf Z.sheaf) φ).hom }

/-- The base of `homOver β φ` is `β`. -/
@[simp]
theorem _root_.Stacks.AlgebraicGeometry.RingedSpace.homOver_base (β : Z.carrier ⟶ W.carrier)
    (φ : (TopCat.Sheaf.pullback CommRingCat.{u} β).obj W.sheaf ⟶ Z.sheaf) :
    (Stacks.AlgebraicGeometry.RingedSpace.homOver β φ).hom.base = β :=
  rfl

/-- The structure map of `homOver β φ` is `φ`. -/
@[simp]
theorem _root_.Stacks.AlgebraicGeometry.RingedSpace.ringedSpaceStructureMap_homOver (β : Z.carrier ⟶ W.carrier)
    (φ : (TopCat.Sheaf.pullback CommRingCat.{u} β).obj W.sheaf ⟶ Z.sheaf) :
    ringedSpaceStructureMap (Stacks.AlgebraicGeometry.RingedSpace.homOver β φ) = φ :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} β).homEquiv
    W.sheaf Z.sheaf).symm_apply_apply φ

/-- A morphism of ringed spaces over `β` is `homOver β` of its structure map. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSpace.homOver_ringedSpaceStructureMap {β : Z.carrier ⟶ W.carrier} (χ : Z ⟶ W)
    (h : χ.hom.base = β) :
    Stacks.AlgebraicGeometry.RingedSpace.homOver β (eqToHom (by rw [h]) ≫ ringedSpaceStructureMap χ) = χ := by
  subst h
  rw [eqToHom_refl, Category.id_comp]
  apply InducedCategory.hom_ext
  refine PresheafedSpace.hext _ _ rfl (heq_of_eq ?_)
  exact congrArg (fun t => t.hom) (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
    χ.hom.base).homEquiv W.sheaf Z.sheaf).apply_symm_apply
      (⟨χ.hom.c⟩ : W.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat.{u} χ.hom.base).obj Z.sheaf))

/-- A morphism of ringed spaces is `homOver` of its own base and structure map. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSpace.homOver_base_ringedSpaceStructureMap (χ : Z ⟶ W) :
    Stacks.AlgebraicGeometry.RingedSpace.homOver χ.hom.base (ringedSpaceStructureMap χ) = χ := by
  simpa using Stacks.AlgebraicGeometry.RingedSpace.homOver_ringedSpaceStructureMap χ rfl

/-- Morphisms of ringed spaces `Z ⟶ W` over a fixed continuous map `β` are morphisms
`β⁻¹𝒪_W ⟶ 𝒪_Z` of sheaves of rings. -/
def _root_.Stacks.AlgebraicGeometry.RingedSpace.homOverEquiv (β : Z.carrier ⟶ W.carrier) :
    { χ : Z ⟶ W // χ.hom.base = β } ≃
      ((TopCat.Sheaf.pullback CommRingCat.{u} β).obj W.sheaf ⟶ Z.sheaf) where
  toFun χ := eqToHom (by rw [χ.property]) ≫ ringedSpaceStructureMap χ.val
  invFun φ := ⟨Stacks.AlgebraicGeometry.RingedSpace.homOver β φ, rfl⟩
  left_inv χ := Subtype.ext (Stacks.AlgebraicGeometry.RingedSpace.homOver_ringedSpaceStructureMap χ.val χ.property)
  right_inv φ := Stacks.AlgebraicGeometry.RingedSpace.ringedSpaceStructureMap_homOver β φ

/-- Precomposing `homOver β φ` with the morphism `ι : (X, 𝒪_X) ⟶ (X, i⁻¹𝒪_{X'})` of the
inverse-image ringed space of a morphism `i : X ⟶ X'` postcomposes `φ` with the structure map
`i⁻¹𝒪_{X'} ⟶ 𝒪_X` of `i`. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSpace.inverseImageSourceInclusion_comp_homOver {X X' : RingedSpace.{u, u}} (i : X ⟶ X')
    (β : X.carrier ⟶ W.carrier)
    (φ : (TopCat.Sheaf.pullback CommRingCat.{u} β).obj W.sheaf ⟶
      (Stacks.AlgebraicGeometry.RingedSpace.inverseImage X' i.hom.base).sheaf) :
    Stacks.AlgebraicGeometry.RingedSpace.inverseImageSourceInclusion i ≫ Stacks.AlgebraicGeometry.RingedSpace.homOver (Z := Stacks.AlgebraicGeometry.RingedSpace.inverseImage X' i.hom.base) β φ =
      Stacks.AlgebraicGeometry.RingedSpace.homOver β (φ ≫ ringedSpaceStructureMap i) := by
  apply InducedCategory.hom_ext
  refine PresheafedSpace.hext _ _ rfl (heq_of_eq ?_)
  exact (congrArg (fun t => t.hom)
    (Adjunction.homEquiv_naturality_right
      (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} β) φ
      (ringedSpaceStructureMap i))).symm

/-- `homOver β` is injective. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSpace.homOver_injective (β : Z.carrier ⟶ W.carrier) :
    Function.Injective (Stacks.AlgebraicGeometry.RingedSpace.homOver (Z := Z) (W := W) β) := fun _ _ h =>
  (Stacks.AlgebraicGeometry.RingedSpace.homOverEquiv β).symm.injective (Subtype.ext h)

/-- The structure map of `homOver β φ ≫ q` is `φ` precomposed with the inverse image along `β`
of the structure map of `q`, read through the comparison `(β ≫ q)⁻¹ ≅ β⁻¹ ∘ q⁻¹`. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSpace.ringedSpaceStructureMap_homOver_comp {V : RingedSpace.{u, u}} (β : Z.carrier ⟶ W.carrier)
    (φ : (TopCat.Sheaf.pullback CommRingCat.{u} β).obj W.sheaf ⟶ Z.sheaf) (q : W ⟶ V) :
    ringedSpaceStructureMap (Stacks.AlgebraicGeometry.RingedSpace.homOver β φ ≫ q) =
      (Stacks.SheafOfModules.inverseImageCompIso (Stacks.AlgebraicGeometry.RingedSpace.homOver β φ) q).hom ≫
        (TopCat.Sheaf.pullback CommRingCat.{u} β).map (ringedSpaceStructureMap q) ≫ φ := by
  exact (Stacks.SheafOfModules.inverseImageCompIso_hom_comp (Stacks.AlgebraicGeometry.RingedSpace.homOver β φ) q).symm.trans <|
    congrArg (fun t : (TopCat.Sheaf.pullback CommRingCat.{u} β).obj W.sheaf ⟶ Z.sheaf =>
    (Stacks.SheafOfModules.inverseImageCompIso (Stacks.AlgebraicGeometry.RingedSpace.homOver β φ) q).hom ≫
      (TopCat.Sheaf.pullback CommRingCat.{u} β).map (ringedSpaceStructureMap q) ≫ t)
    (Stacks.AlgebraicGeometry.RingedSpace.ringedSpaceStructureMap_homOver β φ)

end AlgebraicGeometry.RingedSpace

namespace AlgebraicGeometry.Scheme

open RingedSpace

variable {X X' Y Y' T : Scheme.{u}} (i : X ⟶ X') (j : Y ⟶ Y') (pX' : X' ⟶ T) (pY' : Y' ⟶ T)
  (f : X ⟶ Y)

/-- `(X, i⁻¹𝒪_{X'})`, the ringed space on `|X|` carrying `𝒪_{X'}` transported along `i`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Scheme.liftTargetSpace : RingedSpace.{u, u} :=
  Stacks.AlgebraicGeometry.RingedSpace.inverseImage X'.toSheafedSpace i.toLRSHom.toShHom.hom.base

/-- The projection `(X, i⁻¹𝒪_{X'}) ⟶ X'`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Scheme.liftTargetProjection : Stacks.AlgebraicGeometry.Scheme.liftTargetSpace i ⟶ X'.toSheafedSpace :=
  Stacks.AlgebraicGeometry.RingedSpace.inverseImageProjection X'.toSheafedSpace i.toLRSHom.toShHom.hom.base

/-- The morphism `X ⟶ (X, i⁻¹𝒪_{X'})` through which `i` factors. -/
abbrev _root_.Stacks.AlgebraicGeometry.Scheme.liftTargetInclusion : X.toSheafedSpace ⟶ Stacks.AlgebraicGeometry.Scheme.liftTargetSpace i :=
  Stacks.AlgebraicGeometry.RingedSpace.inverseImageSourceInclusion i.toLRSHom.toShHom

/-- `f⁻¹𝒪_{Y'}` on `|X|`: the inverse image of `𝒪_{Y'}` along `f ≫ j`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Scheme.liftSource : TopCat.Sheaf CommRingCat.{u} X.carrier :=
  (TopCat.Sheaf.pullback CommRingCat.{u} (f ≫ j).toLRSHom.toShHom.hom.base).obj Y'.sheaf

/-- `𝒪_{X'}` on `|X|`: the inverse image of `𝒪_{X'}` along `i`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Scheme.liftTarget : TopCat.Sheaf CommRingCat.{u} X.carrier :=
  (TopCat.Sheaf.pullback CommRingCat.{u} i.toLRSHom.toShHom.hom.base).obj X'.sheaf

/-- The inverse image `(i ≫ pX')⁻¹𝒪_T` of the structure sheaf of the base on `|X|`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Scheme.liftBase : TopCat.Sheaf CommRingCat.{u} X.carrier :=
  (TopCat.Sheaf.pullback CommRingCat.{u} (i ≫ pX').toLRSHom.toShHom.hom.base).obj T.sheaf

/-- The `𝒪_T`-algebra structure of `i⁻¹𝒪_{X'}`: the structure map of `(X, i⁻¹𝒪_{X'}) ⟶ X' ⟶ T`. -/
def _root_.Stacks.AlgebraicGeometry.Scheme.liftTargetBaseMap : Stacks.AlgebraicGeometry.Scheme.liftBase i pX' ⟶ Stacks.AlgebraicGeometry.Scheme.liftTarget i :=
  ringedSpaceStructureMap (Stacks.AlgebraicGeometry.Scheme.liftTargetProjection i ≫ pX'.toLRSHom.toShHom)

/-- The `𝒪_T`-algebra structure of `f⁻¹𝒪_{Y'}`, through `i ≫ pX' = f ≫ j ≫ pY'`: the comparison
`(f ≫ j ≫ pY')⁻¹ ≅ (f ≫ j)⁻¹ ∘ pY'⁻¹` followed by the inverse image of the structure map of
`pY'`. -/
def _root_.Stacks.AlgebraicGeometry.Scheme.liftSourceBaseMap (hf : i ≫ pX' = f ≫ j ≫ pY') : Stacks.AlgebraicGeometry.Scheme.liftBase i pX' ⟶ Stacks.AlgebraicGeometry.Scheme.liftSource j f :=
  eqToHom (congrArg (fun t : X ⟶ T =>
      (TopCat.Sheaf.pullback CommRingCat.{u} t.toLRSHom.toShHom.hom.base).obj T.sheaf)
    (hf.trans (Category.assoc f j pY').symm)) ≫
    (Stacks.SheafOfModules.inverseImageCompIso (f ≫ j).toLRSHom.toShHom pY'.toLRSHom.toShHom).hom ≫
      (TopCat.Sheaf.pullback CommRingCat.{u} (f ≫ j).toLRSHom.toShHom.hom.base).map
        (ringedSpaceStructureMap pY'.toLRSHom.toShHom)

/-- Two morphisms of schemes with the same underlying morphism of sheafed spaces are equal. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.ext_of_toShHom {A B : Scheme.{u}} {a b : A ⟶ B}
    (h : a.toLRSHom.toShHom = b.toLRSHom.toShHom) : a = b :=
  Scheme.Hom.ext' (LocallyRingedSpace.Hom.ext' (congrArg (fun t => t.hom) h))

/-- `φ` lies over the structure map of `f ≫ j`, through the structure map of `i`, if and only if
the morphism of ringed spaces `(X, i⁻¹𝒪_{X'}) ⟶ Y'` it defines restricts along
`X ⟶ (X, i⁻¹𝒪_{X'})` to `f ≫ j`. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.liftCondOne_iff (φ : Stacks.AlgebraicGeometry.Scheme.liftSource j f ⟶ Stacks.AlgebraicGeometry.Scheme.liftTarget i) :
    φ ≫ ringedSpaceStructureMap i.toLRSHom.toShHom =
        ringedSpaceStructureMap (f ≫ j).toLRSHom.toShHom ↔
      Stacks.AlgebraicGeometry.Scheme.liftTargetInclusion i ≫ Stacks.AlgebraicGeometry.RingedSpace.homOver (Z := Stacks.AlgebraicGeometry.Scheme.liftTargetSpace i)
          (f ≫ j).toLRSHom.toShHom.hom.base φ = (f ≫ j).toLRSHom.toShHom := by
  have e := Stacks.AlgebraicGeometry.RingedSpace.inverseImageSourceInclusion_comp_homOver i.toLRSHom.toShHom
    (f ≫ j).toLRSHom.toShHom.hom.base φ
  exact ⟨fun h => e.trans ((congrArg (Stacks.AlgebraicGeometry.RingedSpace.homOver (Z := X.toSheafedSpace)
      (f ≫ j).toLRSHom.toShHom.hom.base) h).trans (Stacks.AlgebraicGeometry.RingedSpace.homOver_base_ringedSpaceStructureMap _)),
    fun h => Stacks.AlgebraicGeometry.RingedSpace.homOver_injective _
      (e.symm.trans (h.trans (Stacks.AlgebraicGeometry.RingedSpace.homOver_base_ringedSpaceStructureMap _).symm))⟩

/-- `φ` lies under `(i ≫ pX')⁻¹𝒪_T` if and only if the morphism of ringed spaces
`(X, i⁻¹𝒪_{X'}) ⟶ Y'` it defines, followed by `pY'`, is `(X, i⁻¹𝒪_{X'}) ⟶ X' ⟶ T`. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.liftCondTwo_iff (hf : i ≫ pX' = f ≫ j ≫ pY') (φ : Stacks.AlgebraicGeometry.Scheme.liftSource j f ⟶ Stacks.AlgebraicGeometry.Scheme.liftTarget i) :
    Stacks.AlgebraicGeometry.Scheme.liftSourceBaseMap i j pX' pY' f hf ≫ φ = Stacks.AlgebraicGeometry.Scheme.liftTargetBaseMap i pX' ↔
      Stacks.AlgebraicGeometry.RingedSpace.homOver (Z := Stacks.AlgebraicGeometry.Scheme.liftTargetSpace i) (f ≫ j).toLRSHom.toShHom.hom.base φ ≫
          pY'.toLRSHom.toShHom = Stacks.AlgebraicGeometry.Scheme.liftTargetProjection i ≫ pX'.toLRSHom.toShHom := by
  have hk : (Stacks.AlgebraicGeometry.RingedSpace.homOver (Z := Stacks.AlgebraicGeometry.Scheme.liftTargetSpace i) (f ≫ j).toLRSHom.toShHom.hom.base φ ≫
      pY'.toLRSHom.toShHom).hom.base = (i ≫ pX').toLRSHom.toShHom.hom.base :=
    (congrArg (fun t : X ⟶ T => t.toLRSHom.toShHom.hom.base)
      (hf.trans (Category.assoc f j pY').symm)).symm
  have e1 : Stacks.AlgebraicGeometry.RingedSpace.homOverEquiv (Z := Stacks.AlgebraicGeometry.Scheme.liftTargetSpace i) (W := T.toSheafedSpace)
      (i ≫ pX').toLRSHom.toShHom.hom.base ⟨_, hk⟩ =
      Stacks.AlgebraicGeometry.Scheme.liftSourceBaseMap i j pX' pY' f hf ≫ φ := by
    refine (congrArg (fun t => eqToHom _ ≫ t)
      (Stacks.AlgebraicGeometry.RingedSpace.ringedSpaceStructureMap_homOver_comp (Z := Stacks.AlgebraicGeometry.Scheme.liftTargetSpace i) _ φ
        pY'.toLRSHom.toShHom)).trans ?_
    simp only [Stacks.AlgebraicGeometry.Scheme.liftSourceBaseMap, Category.assoc]
    rfl
  have e2 : Stacks.AlgebraicGeometry.RingedSpace.homOverEquiv (Z := Stacks.AlgebraicGeometry.Scheme.liftTargetSpace i) (W := T.toSheafedSpace)
      (i ≫ pX').toLRSHom.toShHom.hom.base
      ⟨Stacks.AlgebraicGeometry.Scheme.liftTargetProjection i ≫ pX'.toLRSHom.toShHom, rfl⟩ = Stacks.AlgebraicGeometry.Scheme.liftTargetBaseMap i pX' := by
    simp only [Stacks.AlgebraicGeometry.RingedSpace.homOverEquiv]
    rfl
  exact ⟨fun h => congrArg Subtype.val ((Stacks.AlgebraicGeometry.RingedSpace.homOverEquiv _).injective (e1.trans (h.trans e2.symm))),
    fun h => e1.symm.trans ((congrArg (Stacks.AlgebraicGeometry.RingedSpace.homOverEquiv _) (Subtype.ext h)).trans e2)⟩

section Equiv

variable {i j pX' pY' f}

/-- The projection `(X, i⁻¹𝒪_{X'}) ⟶ X'` is an isomorphism when `i` is a homeomorphism. -/
private theorem _root_.Stacks.AlgebraicGeometry.Scheme.isIso_liftTargetProjection (hi : IsHomeomorph i.base) :
    IsIso (Stacks.AlgebraicGeometry.Scheme.liftTargetProjection i) :=
  Stacks.AlgebraicGeometry.RingedSpace.isIso_inverseImageProjection X'.toSheafedSpace i.toLRSHom.toShHom.hom.base hi

/-- The map of sheaves of rings `f⁻¹𝒪_{Y'} ⟶ i⁻¹𝒪_{X'}` of a morphism `b : X' ⟶ Y'` with
`i ≫ b = f ≫ j`: the structure map of `(X, i⁻¹𝒪_{X'}) ⟶ X' ⟶ Y'`. -/
def _root_.Stacks.AlgebraicGeometry.Scheme.liftToSheafHom (b : X' ⟶ Y') (hb : i ≫ b = f ≫ j) : Stacks.AlgebraicGeometry.Scheme.liftSource j f ⟶ Stacks.AlgebraicGeometry.Scheme.liftTarget i :=
  Stacks.AlgebraicGeometry.RingedSpace.homOverEquiv (Z := Stacks.AlgebraicGeometry.Scheme.liftTargetSpace i) (W := Y'.toSheafedSpace) _
    ⟨Stacks.AlgebraicGeometry.Scheme.liftTargetProjection i ≫ b.toLRSHom.toShHom,
      congrArg (fun t : X ⟶ Y' => t.toLRSHom.toShHom.hom.base) hb⟩

/-- The morphism of ringed spaces defined by `liftToSheafHom b hb` is the composite
`(X, i⁻¹𝒪_{X'}) ⟶ X' ⟶ Y'`. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.homOver_liftToSheafHom (b : X' ⟶ Y') (hb : i ≫ b = f ≫ j) :
    Stacks.AlgebraicGeometry.RingedSpace.homOver (Z := Stacks.AlgebraicGeometry.Scheme.liftTargetSpace i) (f ≫ j).toLRSHom.toShHom.hom.base (Stacks.AlgebraicGeometry.Scheme.liftToSheafHom b hb) =
      Stacks.AlgebraicGeometry.Scheme.liftTargetProjection i ≫ b.toLRSHom.toShHom :=
  congrArg Subtype.val ((Stacks.AlgebraicGeometry.RingedSpace.homOverEquiv _).symm_apply_apply _)

/-- The morphism of schemes `X' ⟶ Y'` of a map `φ : f⁻¹𝒪_{Y'} ⟶ i⁻¹𝒪_{X'}` lying over the
structure map of `f ≫ j`: the morphism of ringed spaces `X' ≅ (X, i⁻¹𝒪_{X'}) ⟶ Y'` defined by
`φ`. -/
def _root_.Stacks.AlgebraicGeometry.Scheme.liftOfSheafHom (hi : IsHomeomorph i.base) (φ : Stacks.AlgebraicGeometry.Scheme.liftSource j f ⟶ Stacks.AlgebraicGeometry.Scheme.liftTarget i)
    (hφ : φ ≫ ringedSpaceStructureMap i.toLRSHom.toShHom =
      ringedSpaceStructureMap (f ≫ j).toLRSHom.toShHom) : X' ⟶ Y' :=
  haveI : IsIso (Stacks.AlgebraicGeometry.Scheme.liftTargetProjection i) :=
    Stacks.AlgebraicGeometry.RingedSpace.isIso_inverseImageProjection X'.toSheafedSpace i.toLRSHom.toShHom.hom.base hi
  have h : i.toLRSHom.toShHom ≫ (inv (Stacks.AlgebraicGeometry.Scheme.liftTargetProjection i) ≫
      Stacks.AlgebraicGeometry.RingedSpace.homOver (Z := Stacks.AlgebraicGeometry.Scheme.liftTargetSpace i) (f ≫ j).toLRSHom.toShHom.hom.base φ) =
      (f ≫ j).toLRSHom.toShHom := by
    rw [← Stacks.AlgebraicGeometry.RingedSpace.inverseImageSourceInclusion_comp_projection i.toLRSHom.toShHom, Category.assoc,
      IsIso.hom_inv_id_assoc]
    exact (Stacks.AlgebraicGeometry.Scheme.liftCondOne_iff i j f φ).1 hφ
  Stacks.AlgebraicGeometry.Scheme.homOfCompEq i j f
    (inv (Stacks.AlgebraicGeometry.Scheme.liftTargetProjection i) ≫
      Stacks.AlgebraicGeometry.RingedSpace.homOver (Z := Stacks.AlgebraicGeometry.Scheme.liftTargetSpace i) (f ≫ j).toLRSHom.toShHom.hom.base φ)
    (congrArg (fun t : X.toSheafedSpace ⟶ Y'.toSheafedSpace => t.hom) h) hi.surjective

/-- The underlying morphism of `liftOfSheafHom hi φ hφ` is the inverse of the projection
`(X, i⁻¹𝒪_{X'}) ⟶ X'` followed by the morphism of ringed spaces defined by `φ`. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.liftOfSheafHom_toShHom (hi : IsHomeomorph i.base) (φ : Stacks.AlgebraicGeometry.Scheme.liftSource j f ⟶ Stacks.AlgebraicGeometry.Scheme.liftTarget i)
    (hφ : φ ≫ ringedSpaceStructureMap i.toLRSHom.toShHom =
      ringedSpaceStructureMap (f ≫ j).toLRSHom.toShHom) :
    haveI : IsIso (Stacks.AlgebraicGeometry.Scheme.liftTargetProjection i) :=
      Stacks.AlgebraicGeometry.RingedSpace.isIso_inverseImageProjection X'.toSheafedSpace i.toLRSHom.toShHom.hom.base hi
    (Stacks.AlgebraicGeometry.Scheme.liftOfSheafHom hi φ hφ).toLRSHom.toShHom =
      inv (Stacks.AlgebraicGeometry.Scheme.liftTargetProjection i) ≫
        Stacks.AlgebraicGeometry.RingedSpace.homOver (Z := Stacks.AlgebraicGeometry.Scheme.liftTargetSpace i) (f ≫ j).toLRSHom.toShHom.hom.base φ :=
  rfl

/-- The projection `(X, i⁻¹𝒪_{X'}) ⟶ X'` followed by `liftOfSheafHom hi φ hφ` is the morphism of
ringed spaces defined by `φ`. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.liftTargetProjection_comp_liftOfSheafHom (hi : IsHomeomorph i.base)
    (φ : Stacks.AlgebraicGeometry.Scheme.liftSource j f ⟶ Stacks.AlgebraicGeometry.Scheme.liftTarget i)
    (hφ : φ ≫ ringedSpaceStructureMap i.toLRSHom.toShHom =
      ringedSpaceStructureMap (f ≫ j).toLRSHom.toShHom) :
    Stacks.AlgebraicGeometry.Scheme.liftTargetProjection i ≫ (Stacks.AlgebraicGeometry.Scheme.liftOfSheafHom hi φ hφ).toLRSHom.toShHom =
      Stacks.AlgebraicGeometry.RingedSpace.homOver (Z := Stacks.AlgebraicGeometry.Scheme.liftTargetSpace i) (f ≫ j).toLRSHom.toShHom.hom.base φ := by
  have := Stacks.AlgebraicGeometry.Scheme.isIso_liftTargetProjection hi
  rw [Stacks.AlgebraicGeometry.Scheme.liftOfSheafHom_toShHom, IsIso.hom_inv_id_assoc]

/-- The map `liftToSheafHom b hb` lies over the structure map of `f ≫ j`: followed by the
structure map `i⁻¹𝒪_{X'} ⟶ 𝒪_X` of `i` it is the structure map of `f ≫ j`. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.liftToSheafHom_condOne (b : X' ⟶ Y') (hb : i ≫ b = f ≫ j) :
    Stacks.AlgebraicGeometry.Scheme.liftToSheafHom b hb ≫ ringedSpaceStructureMap i.toLRSHom.toShHom =
      ringedSpaceStructureMap (f ≫ j).toLRSHom.toShHom :=
  (Stacks.AlgebraicGeometry.Scheme.liftCondOne_iff i j f _).2 ((congrArg (Stacks.AlgebraicGeometry.Scheme.liftTargetInclusion i ≫ ·)
    (Stacks.AlgebraicGeometry.Scheme.homOver_liftToSheafHom b hb)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ b.toLRSHom.toShHom)
        (Stacks.AlgebraicGeometry.RingedSpace.inverseImageSourceInclusion_comp_projection i.toLRSHom.toShHom)).trans
        (congrArg (fun t : X ⟶ Y' => t.toLRSHom.toShHom) hb))))

/-- The morphism `liftOfSheafHom hi φ hφ` extends `f ≫ j` along `i`. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.comp_liftOfSheafHom (hi : IsHomeomorph i.base) (φ : Stacks.AlgebraicGeometry.Scheme.liftSource j f ⟶ Stacks.AlgebraicGeometry.Scheme.liftTarget i)
    (hφ : φ ≫ ringedSpaceStructureMap i.toLRSHom.toShHom =
      ringedSpaceStructureMap (f ≫ j).toLRSHom.toShHom) :
    i ≫ Stacks.AlgebraicGeometry.Scheme.liftOfSheafHom hi φ hφ = f ≫ j :=
  Stacks.AlgebraicGeometry.Scheme.ext_of_toShHom ((congrArg (fun t => t ≫ (Stacks.AlgebraicGeometry.Scheme.liftOfSheafHom hi φ hφ).toLRSHom.toShHom)
    (Stacks.AlgebraicGeometry.RingedSpace.inverseImageSourceInclusion_comp_projection i.toLRSHom.toShHom).symm).trans
    ((Category.assoc _ _ _).trans
      ((congrArg (Stacks.AlgebraicGeometry.Scheme.liftTargetInclusion i ≫ ·)
        (Stacks.AlgebraicGeometry.Scheme.liftTargetProjection_comp_liftOfSheafHom hi φ hφ)).trans
        ((Stacks.AlgebraicGeometry.Scheme.liftCondOne_iff i j f φ).1 hφ))))

/-- When `φ` lies under `(i ≫ pX')⁻¹𝒪_T`, the morphism `liftOfSheafHom hi φ hφ` is a morphism
over `T`. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.liftOfSheafHom_comp_base (hf : i ≫ pX' = f ≫ j ≫ pY') (hi : IsHomeomorph i.base)
    (φ : Stacks.AlgebraicGeometry.Scheme.liftSource j f ⟶ Stacks.AlgebraicGeometry.Scheme.liftTarget i)
    (hφ : φ ≫ ringedSpaceStructureMap i.toLRSHom.toShHom =
      ringedSpaceStructureMap (f ≫ j).toLRSHom.toShHom)
    (h2 : Stacks.AlgebraicGeometry.Scheme.liftSourceBaseMap i j pX' pY' f hf ≫ φ = Stacks.AlgebraicGeometry.Scheme.liftTargetBaseMap i pX') :
    Stacks.AlgebraicGeometry.Scheme.liftOfSheafHom hi φ hφ ≫ pY' = pX' := by
  have := Stacks.AlgebraicGeometry.Scheme.isIso_liftTargetProjection hi
  exact Stacks.AlgebraicGeometry.Scheme.ext_of_toShHom ((cancel_epi (Stacks.AlgebraicGeometry.Scheme.liftTargetProjection i)).1 ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ pY'.toLRSHom.toShHom)
      (Stacks.AlgebraicGeometry.Scheme.liftTargetProjection_comp_liftOfSheafHom hi φ hφ)).trans
      ((Stacks.AlgebraicGeometry.Scheme.liftCondTwo_iff i j pX' pY' f hf φ).1 h2))))

end Equiv

/-- Let `i : X ⟶ X'` be a morphism of schemes which is a homeomorphism on points (for instance a
thickening), let `j : Y ⟶ Y'`, `pX' : X' ⟶ T`, `pY' : Y' ⟶ T` and `f : X ⟶ Y` with
`i ≫ pX' = f ≫ j ≫ pY'`.  The morphisms of schemes `b : X' ⟶ Y'` over `T` with `i ≫ b = f ≫ j`
are the morphisms `φ : f⁻¹𝒪_{Y'} ⟶ i⁻¹𝒪_{X'}` of sheaves of rings on `|X|` which lie over the
structure map `(f ≫ j)⁻¹𝒪_{Y'} ⟶ 𝒪_X` (through the structure map `i⁻¹𝒪_{X'} ⟶ 𝒪_X` of `i`) and
under `(i ≫ pX')⁻¹𝒪_T`. -/
def _root_.Stacks.AlgebraicGeometry.Scheme.liftsEquivSheafHom (hi : IsHomeomorph i.base) (hf : i ≫ pX' = f ≫ j ≫ pY') :
    { b : X' ⟶ Y' // b ≫ pY' = pX' ∧ i ≫ b = f ≫ j } ≃
      { φ : Stacks.AlgebraicGeometry.Scheme.liftSource j f ⟶ Stacks.AlgebraicGeometry.Scheme.liftTarget i //
          φ ≫ ringedSpaceStructureMap i.toLRSHom.toShHom =
            ringedSpaceStructureMap (f ≫ j).toLRSHom.toShHom ∧
          Stacks.AlgebraicGeometry.Scheme.liftSourceBaseMap i j pX' pY' f hf ≫ φ = Stacks.AlgebraicGeometry.Scheme.liftTargetBaseMap i pX' } where
  toFun b :=
    ⟨Stacks.AlgebraicGeometry.Scheme.liftToSheafHom b.val b.property.2, Stacks.AlgebraicGeometry.Scheme.liftToSheafHom_condOne b.val b.property.2,
      (Stacks.AlgebraicGeometry.Scheme.liftCondTwo_iff i j pX' pY' f hf _).2 ((congrArg (· ≫ pY'.toLRSHom.toShHom)
        (Stacks.AlgebraicGeometry.Scheme.homOver_liftToSheafHom b.val b.property.2)).trans ((Category.assoc _ _ _).trans
          (congrArg (fun t : X' ⟶ T => Stacks.AlgebraicGeometry.Scheme.liftTargetProjection i ≫ t.toLRSHom.toShHom) b.property.1)))⟩
  invFun φ :=
    ⟨Stacks.AlgebraicGeometry.Scheme.liftOfSheafHom hi φ.val φ.property.1,
        Stacks.AlgebraicGeometry.Scheme.liftOfSheafHom_comp_base hf hi φ.val φ.property.1 φ.property.2,
      Stacks.AlgebraicGeometry.Scheme.comp_liftOfSheafHom hi φ.val φ.property.1⟩
  left_inv b := by
    have : IsIso (Stacks.AlgebraicGeometry.Scheme.liftTargetProjection i) :=
      Stacks.AlgebraicGeometry.RingedSpace.isIso_inverseImageProjection X'.toSheafedSpace i.toLRSHom.toShHom.hom.base hi
    exact Subtype.ext (Stacks.AlgebraicGeometry.Scheme.ext_of_toShHom ((cancel_epi (Stacks.AlgebraicGeometry.Scheme.liftTargetProjection i)).1
      ((Stacks.AlgebraicGeometry.Scheme.liftTargetProjection_comp_liftOfSheafHom hi (Stacks.AlgebraicGeometry.Scheme.liftToSheafHom b.val b.property.2)
        (Stacks.AlgebraicGeometry.Scheme.liftToSheafHom_condOne b.val b.property.2)).trans
            (Stacks.AlgebraicGeometry.Scheme.homOver_liftToSheafHom b.val b.property.2))))
  right_inv φ := Subtype.ext (Stacks.AlgebraicGeometry.RingedSpace.homOver_injective (Z := Stacks.AlgebraicGeometry.Scheme.liftTargetSpace i) (W := Y'.toSheafedSpace)
    (f ≫ j).toLRSHom.toShHom.hom.base
    ((Stacks.AlgebraicGeometry.Scheme.homOver_liftToSheafHom (Stacks.AlgebraicGeometry.Scheme.liftOfSheafHom hi φ.val φ.property.1)
        (Stacks.AlgebraicGeometry.Scheme.comp_liftOfSheafHom hi φ.val φ.property.1)).trans
      (Stacks.AlgebraicGeometry.Scheme.liftTargetProjection_comp_liftOfSheafHom hi φ.val φ.property.1)))

/-! ### The two reductions -/

/-- The reduction `f⁻¹𝒪_{Y'} ⟶ f⁻¹𝒪_Y` of the source: the inverse image along `f` of the
structure map `j⁻¹𝒪_{Y'} ⟶ 𝒪_Y` of `j`, read through `(f ≫ j)⁻¹ ≅ f⁻¹ ∘ j⁻¹`. -/
def _root_.Stacks.AlgebraicGeometry.Scheme.liftSourceReduction :
    Stacks.AlgebraicGeometry.Scheme.liftSource j f ⟶
      (TopCat.Sheaf.pullback CommRingCat.{u} f.toLRSHom.toShHom.hom.base).obj Y.sheaf :=
  (Stacks.SheafOfModules.inverseImageCompIso f.toLRSHom.toShHom j.toLRSHom.toShHom).hom ≫
    Stacks.SheafOfModules.inverseImageFirstRingMap f.toLRSHom.toShHom j.toLRSHom.toShHom

/-- The reduction of the source followed by `f♯ : f⁻¹𝒪_Y ⟶ 𝒪_X` is the structure map of
`f ≫ j`. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.liftSourceReduction_comp :
    Stacks.AlgebraicGeometry.Scheme.liftSourceReduction j f ≫ ringedSpaceStructureMap f.toLRSHom.toShHom =
      ringedSpaceStructureMap (f ≫ j).toLRSHom.toShHom :=
  (Category.assoc _ _ _).trans
    (Stacks.SheafOfModules.inverseImageCompIso_hom_comp f.toLRSHom.toShHom j.toLRSHom.toShHom)

/-- The structure map `i⁻¹𝒪_{X'} ⟶ 𝒪_X` of a morphism surjective on stalks (for instance a
closed immersion) is locally surjective. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.isLocallySurjective_liftTargetReduction [SurjectiveOnStalks i] :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology X.carrier)
      (ringedSpaceStructureMap i.toLRSHom.toShHom).hom :=
  Stacks.NaiveCotangentDegreeZero.isLocallySurjective_inverseImageStructureMap i

/-- The reduction `f⁻¹𝒪_{Y'} ⟶ f⁻¹𝒪_Y` of the source is locally surjective when `j` is surjective
on stalks (for instance a closed immersion). -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.isLocallySurjective_liftSourceReduction [SurjectiveOnStalks j] :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology X.carrier)
      (Stacks.AlgebraicGeometry.Scheme.liftSourceReduction j f).hom := by
  have hj := Stacks.AlgebraicGeometry.Scheme.isLocallySurjective_liftTargetReduction j
  have : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X.carrier)
      (Stacks.SheafOfModules.inverseImageFirstRingMap f.toLRSHom.toShHom
        j.toLRSHom.toShHom).hom :=
    Stacks.Topology.isLocallySurjective_pullback_map _ _ hj
  have : IsIso (Stacks.SheafOfModules.inverseImageCompIso f.toLRSHom.toShHom
      j.toLRSHom.toShHom).hom.hom :=
    ((sheafToPresheaf _ _).mapIso (Stacks.SheafOfModules.inverseImageCompIso
      f.toLRSHom.toShHom j.toLRSHom.toShHom)).isIso_hom
  exact Presheaf.isLocallySurjective_comp (J := Opens.grothendieckTopology X.carrier)
    (Stacks.SheafOfModules.inverseImageCompIso f.toLRSHom.toShHom j.toLRSHom.toShHom).hom.hom
    (Stacks.SheafOfModules.inverseImageFirstRingMap f.toLRSHom.toShHom j.toLRSHom.toShHom).hom

end AlgebraicGeometry.Scheme

end
