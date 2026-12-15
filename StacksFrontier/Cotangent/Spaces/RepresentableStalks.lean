module

public import StacksFrontier.AlgebraicGeometry.Spaces.ChartLocalRingGermsOnOpens
public import StacksFrontier.AlgebraicGeometry.Spaces.EtaleLocalRingFieldSpace
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleFlatTopos
public import StacksFrontier.AlgebraicGeometry.Spaces.TorIndependenceSchemeComparison
public import StacksFrontier.AlgebraicGeometry.Spaces.WeaklyAssociatedGeometricPointIndependence
public import StacksFrontier.CategoryTheory.Sites.Point.FiberIsoTransport
public import StacksFrontier.Cotangent.Spaces.RepresentableEpsilonSquare
public import StacksFrontier.Cotangent.Spaces.RepresentableEpsilon

/-!
# The stalks of `ε` at the geometric points of a represented algebraic space

Let `T` be an object of the big fppf site over `S`, `X = yoneda.obj T` the algebraic space it
represents and `X₀` the underlying scheme, and let
`ε = AlgebraicGeometry.Space.representedToZariskiRingedToposHom` be the comparison morphism of
ringed topoi `(X_étale, 𝒪_X) ⟶ (X₀,Zar, 𝒪_{X₀})` of Derived Categories of Spaces, Section 071P.
This file computes the stalks of `ε⁻¹` and of the inverse-image form `ε⁻¹𝒪_{X₀} ⟶ 𝒪_X` of `ε♯`
at the points of the small étale site attached to the geometric points of `X`, which form a
conservative family (`AlgebraicGeometry.Space.isConservativeFamilyOfPoints_uliftEtaleSitePoint`).

At the point attached to a geometric point `x̄` lying over `x ∈ X₀`, the stalk of `ε⁻¹N` is the
stalk `N_x` (Stacks 05V1: the image point of the point of `X_étale` on the Zariski site of `X₀`
is `x`), the stalk of `𝒪_X` is the étale local ring `𝒪_{X, x̄}`, and the stalk of `ε♯` is the
canonical map `𝒪_{X₀, x} → 𝒪_{X, x̄}` of Stacks 05VP, which is a strict henselization by
Stacks 04KF.

## Main definitions

* `AlgebraicGeometry.Space.representedImageRestrictionToInverseImage`: the comparison map from
  the restriction of a sheaf on `X₀` along the image-open functor to its inverse image `ε⁻¹`.
* `AlgebraicGeometry.Space.representedInverseImageStalkIso`: the stalk of `ε⁻¹N` at the point
  attached to `x̄` is the lift of `N_x`.
* `AlgebraicGeometry.Space.smallEtaleStructureSheafULiftStalkEquiv`: the stalk of the lifted
  structure sheaf of an algebraic space at a geometric point is the étale local ring.
* `AlgebraicGeometry.Space.smallEtaleInverseImageStructureSheafULiftStalkEquiv`: for a
  representable morphism `f : X ⟶ Y`, the stalk of the lifted `f⁻¹𝒪_Y` at `x̄` is the étale local
  ring of `Y` at `f(x̄)` (Stacks 04K2 (4)).
* `AlgebraicGeometry.Scheme.Hom.zariskiInverseImageStalkIso`: for a morphism of schemes `g`, the
  stalk of `g⁻¹N` at `x` is the stalk of `N` at `g x`.
* `Stacks.SitePointFiberIso.sheafFiberObjIsoOfLeftAdjoint`: the fibre of an inverse image, given
  as any left adjoint of restriction along a continuous functor, is the fibre at the image point,
  with values in any category.

## Main results

* `AlgebraicGeometry.Space.W_representedImageRestrictionToInverseImage`: the comparison map is
  inverted by sheafification, so it is an isomorphism on every stalk.
* `AlgebraicGeometry.Space.representedToZariskiRingedToposHom_stalk_isHenselization` and
  `AlgebraicGeometry.Space.representedToZariskiRingedToposHom_stalk_isHenselization_of_mem`: the
  stalk of `ε⁻¹𝒪_{X₀} ⟶ 𝒪_X` at each of these points is a strict henselization.
* `AlgebraicGeometry.Space.representedBaseMap_stalk_isHenselization` and
  `AlgebraicGeometry.Space.representedBaseMap_stalk_isHenselization_of_mem`: for `h : T₁ ⟶ T₂`,
  the stalk of the base map `ε⁻¹f₀⁻¹𝒪_{Y₀} ⟶ f_small⁻¹𝒪_Y` of the square of Remark 08GH at each of
  these points is the canonical map `𝒪_{Y₀, y} → 𝒪_{Y, ȳ}` of Stacks 05VP, a strict
  henselization.

## Implementation notes

The inverse image `ε⁻¹` of sheaves of commutative rings is the inverse image of sheaves of sets
with its ring structure transported (`Stacks.Sheaves.ToposPullback.pullbackCommRingSheaf`), so its
stalks are not computed by Mathlib's `CategoryTheory.GrothendieckTopology.Point.sheafFiberComapIso`
for sheaves of rings.  Instead the site functor of `ε` has a left adjoint, the image-open functor
(`AlgebraicGeometry.Space.representedImageOpenAdjunction`), and the transpose of the unit of
`ε⁻¹ ⊣ ε_*` under restriction along it is a map of presheaves of rings
`(image open)^* N ⟶ ε⁻¹N` which every sheaf sees as a bijection on morphisms: it is the
composite of the adjunction bijections.  It is therefore in `J.W`, and Mathlib's
`CategoryTheory.GrothendieckTopology.Point.W_isInvertedBy_presheafFiber` makes it an isomorphism
on stalks.  The stalk of the restriction along the image-open functor is the Zariski stalk at `x`
because the image opens of the lifts of `x̄` are cofinal among the open neighbourhoods of `x`
(`AlgebraicGeometry.Space.representedNeighborhoodFunctor` is initial).

For the base map of the square of Remark 08GH the same stalk computation of `ε⁻¹` applies to
`f₀⁻¹𝒪_{Y₀}`, whose Zariski stalk at `x` is `𝒪_{Y₀, y}`, and the stalk of `f_small⁻¹𝒪_Y` at `x̄`
is the stalk of `𝒪_Y` at `f(x̄)`.  Both fibre comparisons are instances of
`Stacks.SitePointFiberIso.sheafFiberObjIsoOfLeftAdjoint`, the conjugate of the identification of
skyscraper sheaves, for which the germ formula is read off the skyscraper adjunctions; the
direct image of `f_small` is taken as restriction along chart base change through
`AlgebraicGeometry.Space.chartComparisonCommRing`, the identification the base map itself is
built with.  A germ of a function `b` on `V ∋ y` is then followed through the base map to the
germ of `b` on the chart `V` of `yoneda.obj T₂` at `f(x̄)`, which is the image of the germ of `b`
under the canonical map of Stacks 05VP.

The étale local ring lives in `Type (u + 1)` and the local ring `𝒪_{X₀, x}` in `Type u`, so the
source of the henselization is `ULift 𝒪_{X₀, x}`, and the prescribed residue extension is the
residue field of the étale local ring; `IsLocalRing.IsHenselization.residueField_of_ringEquiv`
carries Stacks 04KF across.

## References

* [Stacks Project, Tag 05V1](https://stacks.math.columbia.edu/tag/05V1)
* [Stacks Project, Tag 05VP](https://stacks.math.columbia.edu/tag/05VP)
* [Stacks Project, Tag 04KF](https://stacks.math.columbia.edu/tag/04KF)
* [Stacks Project, Tag 04K2](https://stacks.math.columbia.edu/tag/04K2)
* [Stacks Project, Tag 08GH](https://stacks.math.columbia.edu/tag/08GH)
* [Stacks Project, Tag 08VF](https://stacks.math.columbia.edu/tag/08VF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Stacks.Sheaves.ToposPullback Stacks.Sheaves.ToposPushforward

universe u

namespace IsLocalRing.IsHenselization

open IsLocalRing

/-- **Changing the base of a henselization along a ring isomorphism.**  If `Rh` is a
henselization of `R` and `σ : R' ≃+* R` is compatible with the structure maps, then `Rh` is a
henselization of `R'`, with respect to its own residue field. -/
theorem _root_.Stacks.IsLocalRing.IsHenselization.residueField_of_ringEquiv {R : Type*} [CommRing R] [IsLocalRing R]
    {L : Type*} [Field L] [Algebra (ResidueField R) L]
    {Rh : Type*} [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh] [Stacks.IsLocalRing.IsHenselization R L Rh]
    {R' : Type*} [CommRing R'] [IsLocalRing R'] [Algebra R' Rh] (σ : R' ≃+* R)
    (hσ : ∀ r, algebraMap R' Rh r = algebraMap R Rh (σ r)) [IsLocalHom (algebraMap R' Rh)] :
    Stacks.IsLocalRing.IsHenselization R' (ResidueField Rh) Rh where
  henselian := Stacks.IsLocalRing.IsHenselization.henselian (R := R) (L := L)
  ind_etale := Stacks.StacksDraft.indEtale_of_equiv σ.symm (RingEquiv.refl Rh)
    (fun a => by rw [hσ, σ.apply_symm_apply]; rfl) (Stacks.IsLocalRing.IsHenselization.ind_etale (R := R) (L := L))
  exists_residueFieldEquiv := ⟨RingEquiv.refl _, fun r => ResidueField.algebraMap_residue r⟩

end IsLocalRing.IsHenselization

namespace Stacks.SitePointFiberIso

open _root_.CategoryTheory.GrothendieckTopology

universe w v₁ u₁ v₂ u₂ v₃ u₃

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {A : Type u₃} [Category.{v₃} A] [HasProducts.{w} A] [HasColimitsOfSize.{w, w} A]
  (Phi : Point.{w} K) (uf : C ⥤ D) [uf.IsContinuous J K]
  {L : Sheaf J A ⥤ Sheaf K A} (adj : L ⊣ uf.sheafPushforwardContinuous A J K)
  (Psi : Point.{w} J) (e : Psi.fiber ≅ uf ⋙ Phi.fiber)

/-- **The fibre of an inverse image at a point is the fibre at the image point**, for an
inverse image given as an arbitrary left adjoint `L` of the direct image along a continuous
functor `uf`, sheaves with values in any category `A`, and a point `Psi` whose fibre is
isomorphic to `uf ⋙ Phi.fiber`: the conjugate of the identification of the skyscraper of the
transported point with the direct image of the skyscraper of `Phi`. -/
noncomputable def sheafFiberConjugateIso :
    (pointOfFiberIso Psi e).sheafFiber (A := A) ≅ L ⋙ Phi.sheafFiber :=
  (conjugateIsoEquiv (adj.comp Phi.skyscraperSheafAdjunction)
    (pointOfFiberIso Psi e).skyscraperSheafAdjunction).symm (Iso.refl _)

/-- `Stacks.SitePointFiberIso.sheafFiberConjugateIso` on germs: the germ at a lift `q` of a
section is sent to the germ at the same lift of its image under the unit of `L ⊣ uf_*`. -/
theorem toPresheafFiber_sheafFiberConjugateIso_hom (P : Sheaf J A) (V : C)
    (q : (uf ⋙ Phi.fiber).obj V) :
    (pointOfFiberIso Psi e).toPresheafFiber V q P.obj ≫
        (sheafFiberConjugateIso Phi uf adj Psi e).hom.app P =
      (adj.homEquiv P (L.obj P) (𝟙 _)).hom.app (op V) ≫
        Phi.toPresheafFiber (uf.obj V) q (L.obj P).obj := by
  let Psi' := pointOfFiberIso Psi e
  let M := (Phi.sheafFiber (A := A)).obj (L.obj P)
  let X : P ⟶ Psi'.skyscraperSheafFunctor.obj M :=
    adj.homEquiv P (L.obj P) (𝟙 _) ≫ (uf.sheafPushforwardContinuous A J K).map
      (Phi.skyscraperSheafAdjunction.homEquiv (L.obj P) M (𝟙 _)) ≫
        (Iso.refl (Phi.skyscraperSheafFunctor ⋙ uf.sheafPushforwardContinuous A J K)).hom.app M
  let b := (Psi'.skyscraperSheafAdjunction.homEquiv P M).symm X
  have hb : (sheafFiberConjugateIso Phi uf adj Psi e).hom.app P = b := by
    have h := CategoryTheory.Adjunction.conjugate_comp adj Phi.skyscraperSheafAdjunction
      Psi'.skyscraperSheafAdjunction (Iso.refl _) (adj.homEquiv P (L.obj P) (𝟙 _)) (𝟙 M) b
      (Equiv.apply_symm_apply (Psi'.skyscraperSheafAdjunction.homEquiv P M) X).symm
    simp only [Equiv.symm_apply_apply, CategoryTheory.Functor.map_id] at h
    refine Eq.trans ?_ h
    exact (Category.comp_id _).symm.trans
      (congrArg (_ ≫ ·) (Category.comp_id (𝟙 M)).symm)
  rw [hb]
  refine (CategoryTheory.GrothendieckTopology.Point.toPresheafFiber_comp_skyscraperSheafAdjunction_homEquiv_symm Psi' P M X V q).trans
    ?_
  have hX : X.hom.app (op V) = (adj.homEquiv P (L.obj P) (𝟙 _)).hom.app (op V) ≫
      (Phi.skyscraperSheafAdjunction.homEquiv (L.obj P) M (𝟙 _)).hom.app (op (uf.obj V)) :=
    congrArg (_ ≫ ·) (Category.comp_id _)
  refine (congrArg (· ≫ _) hX).trans ((Category.assoc _ _ _).trans ?_)
  exact congrArg (_ ≫ ·) (CategoryTheory.GrothendieckTopology.Point.skyscraperSheafAdjunction_unit_π Phi (L.obj P) (uf.obj V) q)

/-- **The fibre of an inverse image at a point is the fibre at the image point, on one sheaf**:
the fibre at `Psi` of a sheaf `P` is the fibre at `Phi` of `L P`.  It is the transport of the
fibre along `e` followed by `Stacks.SitePointFiberIso.sheafFiberConjugateIso`. -/
noncomputable def sheafFiberObjIsoOfLeftAdjoint (P : Sheaf J A) :
    (Psi.presheafFiber (A := A)).obj P.obj ≅ (Phi.presheafFiber (A := A)).obj (L.obj P).obj :=
  Stacks.presheafFiberIsoAlong Psi (pointOfFiberIso Psi e) e P.obj ≪≫
    (sheafFiberConjugateIso Phi uf adj Psi e).app P

/-- `Stacks.SitePointFiberIso.sheafFiberObjIsoOfLeftAdjoint` on germs: the germ at a lift `q`
of a section of `P` is sent to the germ at the transported lift `e q` of its image under the
unit of `L ⊣ uf_*`. -/
theorem toPresheafFiber_sheafFiberObjIsoOfLeftAdjoint_hom (P : Sheaf J A) (V : C)
    (q : Psi.fiber.obj V) :
    Psi.toPresheafFiber V q P.obj ≫ (sheafFiberObjIsoOfLeftAdjoint Phi uf adj Psi e P).hom =
      (adj.homEquiv P (L.obj P) (𝟙 _)).hom.app (op V) ≫
        Phi.toPresheafFiber (uf.obj V) (e.hom.app V q) (L.obj P).obj := by
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (Stacks.toPresheafFiber_presheafFiberMapAlong Psi
    (pointOfFiberIso Psi e) e.hom P.obj V q)).trans ?_
  exact toPresheafFiber_sheafFiberConjugateIso_hom Phi uf adj Psi e P V (e.hom.app V q)

end Stacks.SitePointFiberIso

namespace AlgebraicGeometry.Scheme.Hom

open Stacks.SitePointFiberIso

variable {X Y : Scheme.{u}} (g : X ⟶ Y)

/-- The adjunction between the inverse image of sheaves of commutative rings along the Zariski
morphism of topoi of a morphism of schemes and restriction along the inverse image of opens. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.Scheme.Hom.zariskiInverseImageAdjunction :=
  (commRingImageAdjunction (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom g).toToposHom).ofNatIsoRight
    (restrictionCommRingNatIso (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)
      (Opens.map g.base))

/-- **The stalk of the Zariski inverse image of a sheaf of rings is the stalk at the image
point.**  For a morphism of schemes `g : X ⟶ Y`, a point `x` of `X` and a sheaf `N` of
commutative rings on `Y`, the stalk of `g⁻¹N` at `x` is the stalk of `N` at `g x`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Scheme.Hom.zariskiInverseImageStalkIso
    (N : Sheaf (Opens.grothendieckTopology Y) CommRingCat.{u}) (x : X) :
    TopCat.Presheaf.stalk (X := X.toTopCat)
        ((inverseImageCommRingFunctor (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom g).toToposHom).obj N).obj x ≅
      TopCat.Presheaf.stalk (X := Y.toTopCat) N.obj (g x) :=
  (Stacks.Opens.pointFiberStalkIso x _).symm ≪≫
    (sheafFiberObjIsoOfLeftAdjoint (J := Opens.grothendieckTopology Y)
      (K := Opens.grothendieckTopology X) (Opens.pointGrothendieckTopology x) (Opens.map g.base)
      (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiInverseImageAdjunction g) (Opens.pointGrothendieckTopology (g x)) (Iso.refl _)
        N).symm ≪≫
    Stacks.Opens.pointFiberStalkIso (g x) N.obj

/-- `AlgebraicGeometry.Scheme.Hom.zariskiInverseImageStalkIso` on germs: the germ at `g x` of a
section of `N` over `V` corresponds to the germ at `x` of its image in `(g⁻¹N)(g⁻¹V)` under the
unit of `g⁻¹ ⊣ g_*`. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.germ_zariskiInverseImageStalkIso_inv
    (N : Sheaf (Opens.grothendieckTopology Y) CommRingCat.{u}) (x : X) (V : Y.Opens)
    (hx : g x ∈ V) :
    TopCat.Presheaf.germ (X := Y.toTopCat) N.obj V (g x) hx ≫
        (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiInverseImageStalkIso g N x).inv =
      ((Stacks.AlgebraicGeometry.Scheme.Hom.zariskiInverseImageAdjunction g).homEquiv N _ (𝟙 _)).hom.app (op V) ≫
        TopCat.Presheaf.germ (X := X.toTopCat)
          ((inverseImageCommRingFunctor (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom g).toToposHom).obj N).obj
          (g ⁻¹ᵁ V) x hx := by
  have h1 := Stacks.Opens.germ_pointFiberStalkInv (g x) N.obj V hx
  have h2 := toPresheafFiber_sheafFiberObjIsoOfLeftAdjoint_hom (J := Opens.grothendieckTopology Y)
    (K := Opens.grothendieckTopology X) (Opens.pointGrothendieckTopology x) (Opens.map g.base)
    (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiInverseImageAdjunction g) (Opens.pointGrothendieckTopology (g x)) (Iso.refl _) N V
    ⟨⟨hx⟩⟩
  have h3 := Stacks.Opens.toPresheafFiber_pointFiberStalkHom x
    ((inverseImageCommRingFunctor (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom g).toToposHom).obj N).obj (g ⁻¹ᵁ V)
    ⟨⟨hx⟩⟩
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h1))).trans ?_
  refine (congrArg (· ≫ _) h2).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h3)

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Space

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (T : Stacks.AlgebraicGeometry.BigFppfOver B S hS)

/-- The adjunction between restriction along the image-open functor and restriction along the
site functor of `ε`, on presheaves of commutative rings. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.Space.representedRestrictionAdjunction :=
  (Stacks.AlgebraicGeometry.Space.representedImageOpenAdjunction B S hS T).op.whiskerLeft CommRingCat.{u + 1}

/-- The comparison map from the restriction along the image-open functor to `ε⁻¹`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.representedImageRestrictionToInverseImage
    (M : Sheaf (Opens.grothendieckTopology ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T))
      CommRingCat.{u + 1}) :
    (Stacks.AlgebraicGeometry.Space.representedImageOpenFunctor B S hS T).op ⋙ M.obj ⟶
      ((inverseImageCommRingFunctor (Stacks.AlgebraicGeometry.Space.representedToZariskiMorphismOfTopoi B S hS T)).obj M).obj :=
  ((Stacks.AlgebraicGeometry.Space.representedRestrictionAdjunction B S hS T).homEquiv _ _).symm
    ((commRingImageAdjunction (Stacks.AlgebraicGeometry.Space.representedToZariskiMorphismOfTopoi B S hS T)).unit.app M ≫
      (restrictionCommRingIso (Opens.grothendieckTopology ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T))
        (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T)) (Stacks.AlgebraicGeometry.Space.representedOpensToSmallEtale B S hS T)
        ((inverseImageCommRingFunctor (Stacks.AlgebraicGeometry.Space.representedToZariskiMorphismOfTopoi B S hS T)).obj
          M)).hom).hom

/-- The comparison map followed by a morphism `h : ε⁻¹M ⟶ Q` of sheaves is the transpose, under
restriction along the image-open functor, of the transpose of `h` under `ε⁻¹ ⊣ ε_*`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedImageRestrictionToInverseImage_comp
    (M : Sheaf (Opens.grothendieckTopology ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T))
      CommRingCat.{u + 1})
    (Q : Sheaf (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T)) CommRingCat.{u + 1})
    (h : (inverseImageCommRingFunctor (Stacks.AlgebraicGeometry.Space.representedToZariskiMorphismOfTopoi B S hS T)).obj M ⟶ Q) :
    Stacks.AlgebraicGeometry.Space.representedImageRestrictionToInverseImage B S hS T M ≫ h.hom =
      ((Stacks.AlgebraicGeometry.Space.representedRestrictionAdjunction B S hS T).homEquiv _ _).symm
        (((commRingImageAdjunction (Stacks.AlgebraicGeometry.Space.representedToZariskiMorphismOfTopoi B S hS T)).homEquiv M Q h ≫
          (restrictionCommRingIso (Opens.grothendieckTopology ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T))
            (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T)) (Stacks.AlgebraicGeometry.Space.representedOpensToSmallEtale B S hS T)
            Q).hom).hom) := by
  let ε := Stacks.AlgebraicGeometry.Space.representedToZariskiMorphismOfTopoi B S hS T
  let JZ := Opens.grothendieckTopology ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)
  let JE := Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T)
  let F := Stacks.AlgebraicGeometry.Space.representedOpensToSmallEtale B S hS T
  let R₀ := (inverseImageCommRingFunctor ε).obj M
  have hn := restrictionCommRingIso_naturality JZ JE F h
  rw [Adjunction.homEquiv_unit]
  refine ((Stacks.AlgebraicGeometry.Space.representedRestrictionAdjunction B S hS T).homEquiv_naturality_right_symm _
    h.hom).symm.trans (congrArg _ ?_)
  exact Eq.trans (rfl : _ = ((commRingImageAdjunction ε).unit.app M ≫
      (restrictionCommRingIso JZ JE F R₀).hom ≫
        (F.sheafPushforwardContinuous CommRingCat.{u + 1} JZ JE).map h).hom)
    ((congrArg (fun k => ((commRingImageAdjunction ε).unit.app M ≫ k).hom) hn.symm).trans
      (congrArg InducedCategory.Hom.hom
        (Category.assoc ((commRingImageAdjunction ε).unit.app M)
          ((pushforwardCommRingFunctor ε).map h) (restrictionCommRingIso JZ JE F Q).hom).symm))

/-- **The comparison map is a local isomorphism.**  Every sheaf `Q` sees it as a bijection
`(ε⁻¹M ⟶ Q) ≃ ((image open)^* M ⟶ Q)`: it is the composite of the adjunction `ε⁻¹ ⊣ ε_*`, the
identification of `ε_*` with restriction along the site functor, and the adjunction between the
restrictions along the image-open functor and the site functor. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.W_representedImageRestrictionToInverseImage
    (M : Sheaf (Opens.grothendieckTopology ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T))
      CommRingCat.{u + 1}) :
    (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T)).W
      (Stacks.AlgebraicGeometry.Space.representedImageRestrictionToInverseImage B S hS T M) := by
  intro Q hQ
  let ε := Stacks.AlgebraicGeometry.Space.representedToZariskiMorphismOfTopoi B S hS T
  let JZ := Opens.grothendieckTopology ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)
  let JE := Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T)
  let F := Stacks.AlgebraicGeometry.Space.representedOpensToSmallEtale B S hS T
  let Q' : Sheaf JE CommRingCat.{u + 1} := ⟨Q, hQ⟩
  let e := Sheaf.homEquiv.symm.trans <| ((commRingImageAdjunction ε).homEquiv M Q').trans <|
    (restrictionCommRingIso JZ JE F Q').homToEquiv.trans <|
      Sheaf.homEquiv.trans ((Stacks.AlgebraicGeometry.Space.representedRestrictionAdjunction B S hS T).homEquiv _ _).symm
  have he : (fun h : ((inverseImageCommRingFunctor ε).obj M).obj ⟶ Q =>
      Stacks.AlgebraicGeometry.Space.representedImageRestrictionToInverseImage B S hS T M ≫ h) = e := by
    funext h
    exact Stacks.AlgebraicGeometry.Space.representedImageRestrictionToInverseImage_comp B S hS T M Q' (Sheaf.homEquiv.symm h)
  rw [he]
  exact e.bijective

/-- The comparison map is an isomorphism on the fibres at every point of the small étale site. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.W_isInvertedBy_representedImageRestrictionToInverseImage
    (M : Sheaf (Opens.grothendieckTopology ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T))
      CommRingCat.{u + 1})
    (Φ : (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T)).Point.{u + 1}) :
    IsIso ((Φ.presheafFiber (A := CommRingCat.{u + 1})).map
      (Stacks.AlgebraicGeometry.Space.representedImageRestrictionToInverseImage B S hS T M)) :=
  Φ.W_isInvertedBy_presheafFiber _ (Stacks.AlgebraicGeometry.Space.W_representedImageRestrictionToInverseImage B S hS T M)

/-- The point `x` of `X₀` under a geometric point `x̄` lies in the image open of every étale
chart into which `x̄` lifts. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartPoint_yonedaIdentityNeighborhood_mem (xb : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS (yoneda.obj T))
    (U : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T)) (s : Stacks.AlgebraicGeometry.Space.GeometricFiber B S hS (yoneda.obj T) xb U) :
    Stacks.AlgebraicGeometry.Space.chartPoint B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.Space.yonedaIdentityNeighborhood T xb) ∈
      (Stacks.AlgebraicGeometry.Space.representedImageOpenFunctor B S hS T).obj U := by
  refine ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map s.val (IsLocalRing.closedPoint xb.val.carrier), ?_⟩
  have key : ∀ {A Z : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (α : yoneda.obj A ⟶ yoneda.obj T) (f : Z ⟶ A),
      α.app (op Z) f = f ≫ yonedaEquiv α := by
    intro A Z α f
    conv_lhs => rw [← yonedaEquiv.symm_apply_apply α]
    rfl
  have h : s.val ≫ yonedaEquiv U.obj.hom = xb.val.value := (key U.obj.hom
      s.val).symm.trans s.property
  change ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map s.val ≫
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (yonedaEquiv U.obj.hom)) _ = _
  rw [← Functor.map_comp, h]
  rfl

/-- **The stalk of the lifted structure sheaf at a geometric point is the étale local ring.**
For an algebraic space `X` and a geometric point `x̄`, the fibre of
`AlgebraicGeometry.Space.smallEtaleStructureSheafULift` at the universe lift of the point of the
small étale site attached to `x̄` is `𝒪_{X, x̄}`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.smallEtaleStructureSheafULiftStalkEquiv (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS X.obj) :
    (((Stacks.CategoryTheory.GrothendieckTopology.Point.ulift.{u + 1} (Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS X.obj x X.property))).presheafFiber
        (A := CommRingCat.{u + 1})).obj (Stacks.AlgebraicGeometry.Space.smallEtaleStructureSheafULift B S hS X).obj ≃+*
      Stacks.AlgebraicGeometry.Space.etaleLocalRing B S hS X.obj x :=
  (Stacks.uliftRingFiberIso' (Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS X.obj x X.property)
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS X).O.obj).commRingCatIsoToRingEquiv.trans
    (ULift.ringEquiv.trans (Stacks.AlgebraicGeometry.Space.pointStalkRingEquiv B S hS X x))

/-- `AlgebraicGeometry.Space.smallEtaleStructureSheafULiftStalkEquiv` sends the germ at a lift
of `x̄` of a lifted regular function to its germ in the étale local ring. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.smallEtaleStructureSheafULiftStalkEquiv_germ (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS X.obj) (U : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)
    (p : Stacks.AlgebraicGeometry.Space.GeometricFiber B S hS X.obj x U)
    (a : (Stacks.AlgebraicGeometry.Space.structurePresheaf B S hS X.obj).obj (op U)) :
    Stacks.AlgebraicGeometry.Space.smallEtaleStructureSheafULiftStalkEquiv B S hS X x
        (((Stacks.CategoryTheory.GrothendieckTopology.Point.ulift.{u + 1} (Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS X.obj x X.property))).toPresheafFiber U (ULift.up p)
          (Stacks.AlgebraicGeometry.Space.smallEtaleStructureSheafULift B S hS X).obj (ULift.up a)) =
      Stacks.AlgebraicGeometry.Space.etaleLocalRingGerm B S hS X.obj x (op ⟨U, p.val, p.property⟩) a := by
  have h := ConcreteCategory.congr_hom (Stacks.uliftRingFiberIso'_germ
    (Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS X.obj x X.property) (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS X).O.obj U
        p) (ULift.up a)
  refine Eq.trans ?_ (Stacks.AlgebraicGeometry.Space.pointStalkRingEquiv_germ B S hS X x U p a)
  exact congrArg (fun z => Stacks.AlgebraicGeometry.Space.pointStalkRingEquiv B S hS X x (ULift.ringEquiv z)) h

attribute [local instance] Stacks.AlgebraicGeometry.Space.isContinuous_smallBaseChange

/-- The adjunction between the inverse image of sheaves of commutative rings along the small
étale morphism of a representable morphism `f` and restriction along chart base change, the
direct image being identified with that restriction by
`AlgebraicGeometry.Space.chartComparisonCommRing`. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.Space.smallBaseChangeInverseImageAdjunction {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (hf : yoneda.relativelyRepresentable f.hom) :=
  (commRingImageAdjunction.{u, u, u, u + 1, u, u + 1}
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).toToposHom).ofNatIsoRight
      (Stacks.AlgebraicGeometry.Space.chartComparisonCommRing B S hS f hf)

/-- **The stalk of `sheafULift (f⁻¹𝒪_Y)` at a geometric point `x̄` of `X` is the étale local
ring of `Y` at `f(x̄)`**, for a representable morphism `f : X ⟶ Y` of algebraic spaces: the
stalk of `f⁻¹𝒪_Y` at `x̄` is the stalk of `𝒪_Y` at `f(x̄)` (Stacks 04K2 (4)). -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.smallEtaleInverseImageStructureSheafULiftStalkEquiv {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (hf : yoneda.relativelyRepresentable f.hom) (x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS X.obj) :
    (((Stacks.CategoryTheory.GrothendieckTopology.Point.ulift.{u + 1} (Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS X.obj x X.property))).presheafFiber
        (A := CommRingCat.{u + 1})).obj
        ((Stacks.AlgebraicGeometry.SheafOfModules.sheafULift.{u, u + 1, u} (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)).obj
          ((inverseImageCommRingFunctor (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).toToposHom).obj
            (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y).O)).obj ≃+*
      Stacks.AlgebraicGeometry.Space.etaleLocalRing B S hS Y.obj (Stacks.AlgebraicGeometry.Space.geometricPointMap f.hom x) :=
  (Stacks.uliftRingFiberIso' (Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS X.obj x X.property)
      ((inverseImageCommRingFunctor (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).toToposHom).obj
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y).O).obj).commRingCatIsoToRingEquiv.trans
    (ULift.ringEquiv.trans
      ((Stacks.SitePointFiberIso.sheafFiberObjIsoOfLeftAdjoint
          (Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS X.obj x X.property)
        (Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf) (Stacks.AlgebraicGeometry.Space.smallBaseChangeInverseImageAdjunction B S hS f hf)
        (Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS Y.obj (Stacks.AlgebraicGeometry.Space.geometricPointMap f.hom x) Y.property)
        (Stacks.AlgebraicGeometry.Space.smallBaseChangeFiberIso B S hS f hf x).symm
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y).O).symm.commRingCatIsoToRingEquiv.trans
      (Stacks.AlgebraicGeometry.Space.pointStalkRingEquiv B S hS Y (Stacks.AlgebraicGeometry.Space.geometricPointMap f.hom x))))

/-- `AlgebraicGeometry.Space.smallEtaleInverseImageStructureSheafULiftStalkEquiv` on germs, at the
lift of `x̄` determined by a lift `q` of `f(x̄)`. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.smallEtaleInverseImageStructureSheafULiftStalkEquiv_germ_aux
    {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (hf : yoneda.relativelyRepresentable f.hom) (x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS X.obj)
    (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj)
    (q : Stacks.AlgebraicGeometry.Space.GeometricFiber B S hS Y.obj (Stacks.AlgebraicGeometry.Space.geometricPointMap f.hom x) V)
    (t : (Stacks.AlgebraicGeometry.Space.structurePresheaf B S hS Y.obj).obj (op V)) :
    Stacks.AlgebraicGeometry.Space.smallEtaleInverseImageStructureSheafULiftStalkEquiv B S hS f hf x
        (((Stacks.CategoryTheory.GrothendieckTopology.Point.ulift.{u + 1} (Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS X.obj x X.property))).toPresheafFiber
          ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V)
          (ULift.up ((Stacks.AlgebraicGeometry.Space.smallBaseChangeFiberIso B S hS f hf x).inv.app V q))
          ((Stacks.AlgebraicGeometry.SheafOfModules.sheafULift.{u, u + 1, u} (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)).obj
            ((inverseImageCommRingFunctor (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).toToposHom).obj
              (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y).O)).obj
          (ULift.up ((((Stacks.AlgebraicGeometry.Space.smallBaseChangeInverseImageAdjunction B S hS f hf).homEquiv _ _
            (𝟙 _)).hom.app (op V)) t))) =
      Stacks.AlgebraicGeometry.Space.etaleLocalRingGerm B S hS Y.obj (Stacks.AlgebraicGeometry.Space.geometricPointMap f.hom x) (op
          ⟨V, q.val, q.property⟩) t := by
  let Φ := Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS X.obj x X.property
  let Ψ := Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS Y.obj (Stacks.AlgebraicGeometry.Space.geometricPointMap f.hom x) Y.property
  let N := (inverseImageCommRingFunctor (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).toToposHom).obj
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y).O
  let I := Stacks.SitePointFiberIso.sheafFiberObjIsoOfLeftAdjoint Φ
    (Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf) (Stacks.AlgebraicGeometry.Space.smallBaseChangeInverseImageAdjunction B S hS f hf) Ψ
    (Stacks.AlgebraicGeometry.Space.smallBaseChangeFiberIso B S hS f hf x).symm (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y).O
  have h1 := ConcreteCategory.congr_hom (Stacks.uliftRingFiberIso'_germ Φ N.obj
    ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V) ((Stacks.AlgebraicGeometry.Space.smallBaseChangeFiberIso B S hS f hf x).inv.app V q))
    (ULift.up ((((Stacks.AlgebraicGeometry.Space.smallBaseChangeInverseImageAdjunction B S hS f hf).homEquiv _ _
      (𝟙 _)).hom.app (op V)) t))
  have h2 := ConcreteCategory.congr_hom
    (Stacks.SitePointFiberIso.toPresheafFiber_sheafFiberObjIsoOfLeftAdjoint_hom Φ
      (Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf) (Stacks.AlgebraicGeometry.Space.smallBaseChangeInverseImageAdjunction B S hS f hf) Ψ
      (Stacks.AlgebraicGeometry.Space.smallBaseChangeFiberIso B S hS f hf x).symm (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y).O V q) t
  have h3 : I.inv (Φ.toPresheafFiber ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V)
      ((Stacks.AlgebraicGeometry.Space.smallBaseChangeFiberIso B S hS f hf x).inv.app V q) N.obj
      ((((Stacks.AlgebraicGeometry.Space.smallBaseChangeInverseImageAdjunction B S hS f hf).homEquiv _ _
        (𝟙 _)).hom.app (op V)) t)) =
        Ψ.toPresheafFiber V q (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y).O.obj t :=
    (congrArg I.inv h2.symm).trans (ConcreteCategory.congr_hom I.hom_inv_id _)
  refine Eq.trans ?_ (Stacks.AlgebraicGeometry.Space.pointStalkRingEquiv_germ B S hS Y (Stacks.AlgebraicGeometry.Space.geometricPointMap f.hom x) V q t)
  exact congrArg (fun z => Stacks.AlgebraicGeometry.Space.pointStalkRingEquiv B S hS Y (Stacks.AlgebraicGeometry.Space.geometricPointMap f.hom x)
    (I.inv (ULift.ringEquiv z))) h1 |>.trans (congrArg _ h3)

/-- `AlgebraicGeometry.Space.smallEtaleInverseImageStructureSheafULiftStalkEquiv` on germs: the
germ at a lift `p` of `x̄` into `X ×_Y V` of the image of a function `t` on `V` under the unit of
`f⁻¹ ⊣ f_*` is the germ of `t` at `V` with the lift of `f(x̄)` obtained by projecting `p`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.smallEtaleInverseImageStructureSheafULiftStalkEquiv_germ {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (hf : yoneda.relativelyRepresentable f.hom) (x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS X.obj)
    (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj)
    (p : Stacks.AlgebraicGeometry.Space.GeometricFiber B S hS X.obj x ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V))
    (t : (Stacks.AlgebraicGeometry.Space.structurePresheaf B S hS Y.obj).obj (op V)) :
    Stacks.AlgebraicGeometry.Space.smallEtaleInverseImageStructureSheafULiftStalkEquiv B S hS f hf x
        (((Stacks.CategoryTheory.GrothendieckTopology.Point.ulift.{u + 1} (Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS X.obj x X.property))).toPresheafFiber
          ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V) (ULift.up p)
          ((Stacks.AlgebraicGeometry.SheafOfModules.sheafULift.{u, u + 1, u} (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)).obj
            ((inverseImageCommRingFunctor (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).toToposHom).obj
              (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y).O)).obj
          (ULift.up ((((Stacks.AlgebraicGeometry.Space.smallBaseChangeInverseImageAdjunction B S hS f hf).homEquiv _ _
            (𝟙 _)).hom.app (op V)) t))) =
      Stacks.AlgebraicGeometry.Space.etaleLocalRingGerm B S hS Y.obj (Stacks.AlgebraicGeometry.Space.geometricPointMap f.hom x)
        (op ⟨V, ((Stacks.AlgebraicGeometry.Space.smallBaseChangeFiberMap B S hS f hf x).app V p).val,
          ((Stacks.AlgebraicGeometry.Space.smallBaseChangeFiberMap B S hS f hf x).app V p).property⟩) t := by
  have hp : (Stacks.AlgebraicGeometry.Space.smallBaseChangeFiberIso B S hS f hf x).inv.app V
      ((Stacks.AlgebraicGeometry.Space.smallBaseChangeFiberMap B S hS f hf x).app V p) = p :=
    ConcreteCategory.congr_hom ((Stacks.AlgebraicGeometry.Space.smallBaseChangeFiberIso B S hS f hf x).hom_inv_id_app V) p
  refine Eq.trans ?_ (Stacks.AlgebraicGeometry.Space.smallEtaleInverseImageStructureSheafULiftStalkEquiv_germ_aux B S hS f hf x V
    ((Stacks.AlgebraicGeometry.Space.smallBaseChangeFiberMap B S hS f hf x).app V p) t)
  exact congrArg (fun p' => Stacks.AlgebraicGeometry.Space.smallEtaleInverseImageStructureSheafULiftStalkEquiv B S hS f hf x
    (((Stacks.CategoryTheory.GrothendieckTopology.Point.ulift.{u + 1} (Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS X.obj x X.property))).toPresheafFiber
      ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V) (ULift.up p')
      ((Stacks.AlgebraicGeometry.SheafOfModules.sheafULift.{u, u + 1, u} (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)).obj
        ((inverseImageCommRingFunctor (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).toToposHom).obj
          (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y).O)).obj
      (ULift.up ((((Stacks.AlgebraicGeometry.Space.smallBaseChangeInverseImageAdjunction B S hS f hf).homEquiv _ _
        (𝟙 _)).hom.app (op V)) t)))) hp.symm

variable (xb : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS (yoneda.obj T))

/-- The image open of a lift of `x̄` into an étale chart of `yoneda.obj T`, as an open
neighbourhood of the point `x` of `X₀` under `x̄`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.representedNeighborhoodFunctor :
    (Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS (yoneda.obj T) xb (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)).fiber.Elements ⥤
      OpenNhds (Stacks.AlgebraicGeometry.Space.chartPoint B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.Space.yonedaIdentityNeighborhood T xb)) where
  obj e := ⟨(Stacks.AlgebraicGeometry.Space.representedImageOpenFunctor B S hS T).obj e.obj,
    Stacks.AlgebraicGeometry.Space.chartPoint_yonedaIdentityNeighborhood_mem B S hS T xb e.obj e.val⟩
  map f := homOfLE (leOfHom ((Stacks.AlgebraicGeometry.Space.representedImageOpenFunctor B S hS T).map f.hom))

/-- The image opens of the lifts of `x̄` are cofinal among the open neighbourhoods of `x`: every
open `W ∋ x` contains the image of the lift of `x̄` into `W` itself. -/
instance _root_.Stacks.AlgebraicGeometry.Space.instInitialElementsSmallEtaleObjBigFppfOverFunctorOppositeTypeYonedaFiberEtaleSitePointOpenNhdsChartPointYonedaIdentityNeighborhoodRepresentedNeighborhoodFunctor : (Stacks.AlgebraicGeometry.Space.representedNeighborhoodFunctor B S hS T xb).Initial := by
  apply Functor.initial_of_exists_of_isCofiltered
  · intro W
    let N := Stacks.AlgebraicGeometry.Space.chartOpenNeighborhood B S hS (Stacks.AlgebraicGeometry.Space.yonedaIdentityNeighborhood T xb) W.val W.property
    refine ⟨Functor.elementsMk _ N.chart ⟨N.point, N.point_comp⟩, ⟨homOfLE ?_⟩⟩
    exact leOfHom ((Stacks.AlgebraicGeometry.Space.representedImageOpenAdjunction B S hS T).counit.app W.val)
  · intro W e s s'
    exact ⟨e, 𝟙 e, Subsingleton.elim _ _⟩

/-- The fibre at the point of the small étale site attached to `x̄` of the restriction of a
presheaf on `X₀` along the image-open functor is the stalk of that presheaf at the point `x` of
`X₀` under `x̄`: the image opens of the lifts of `x̄` are cofinal among the neighbourhoods of
`x`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.representedImagePresheafFiberIso
    (P : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T).Opensᵒᵖ ⥤ CommRingCat.{u}) :
    ((Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS (yoneda.obj T) xb (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)).presheafFiber
        (A := CommRingCat.{u})).obj ((Stacks.AlgebraicGeometry.Space.representedImageOpenFunctor B S hS T).op ⋙ P) ≅
      TopCat.Presheaf.stalk (X := ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T).toTopCat) P
        (Stacks.AlgebraicGeometry.Space.chartPoint B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.Space.yonedaIdentityNeighborhood T xb)) :=
  Functor.Final.colimitIso (Stacks.AlgebraicGeometry.Space.representedNeighborhoodFunctor B S hS T xb).op
    ((OpenNhds.inclusion _).op ⋙ P)

/-- `AlgebraicGeometry.Space.representedImagePresheafFiberIso` sends the germ at a lift of `x̄`
to the ordinary germ at `x` over the image open. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.toPresheafFiber_representedImagePresheafFiberIso_hom
    (P : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T).Opensᵒᵖ ⥤ CommRingCat.{u})
    (U : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T))
    (s : (Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS (yoneda.obj T) xb (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)).fiber.obj U) :
    (Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS (yoneda.obj T) xb (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)).toPresheafFiber
        U s ((Stacks.AlgebraicGeometry.Space.representedImageOpenFunctor B S hS T).op ⋙ P) ≫
      (Stacks.AlgebraicGeometry.Space.representedImagePresheafFiberIso B S hS T xb P).hom =
      TopCat.Presheaf.germ (X := ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T).toTopCat) P
        ((Stacks.AlgebraicGeometry.Space.representedImageOpenFunctor B S hS T).obj U) _
        (Stacks.AlgebraicGeometry.Space.chartPoint_yonedaIdentityNeighborhood_mem B S hS T xb U s) :=
  Functor.Final.ι_colimitIso_hom (Stacks.AlgebraicGeometry.Space.representedNeighborhoodFunctor B S hS T xb).op
    ((OpenNhds.inclusion _).op ⋙ P) (op (Functor.elementsMk _ U s))

/-- **The stalk of `ε⁻¹` at a geometric point (Stacks 05V1).**  For a sheaf of commutative
rings `N` on `X₀`, lifted to the universe of the étale site, the stalk of `ε⁻¹N` at the universe
lift of the point attached to `x̄` is the lift of the stalk `N_x` at the point `x` of `X₀` under
`x̄`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.representedInverseImageStalkIso
    (N : Sheaf (Opens.grothendieckTopology ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T))
      CommRingCat.{u}) :
    (((Stacks.CategoryTheory.GrothendieckTopology.Point.ulift.{u + 1} (Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS (yoneda.obj T) xb
        (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)))).presheafFiber
          (A := CommRingCat.{u + 1})).obj
        ((inverseImageCommRingFunctor (Stacks.AlgebraicGeometry.Space.representedToZariskiMorphismOfTopoi B S hS T)).obj
          ((sheafCompose _ Stacks.AlgebraicGeometry.SheafOfModules.commRingCatULift.{u, u + 1}).obj N)).obj ≅
      Stacks.AlgebraicGeometry.SheafOfModules.commRingCatULift.{u, u + 1}.obj
        (TopCat.Presheaf.stalk (X := ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T).toTopCat) N.obj
          (Stacks.AlgebraicGeometry.Space.chartPoint B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.Space.yonedaIdentityNeighborhood T xb))) :=
  haveI := Stacks.AlgebraicGeometry.Space.W_isInvertedBy_representedImageRestrictionToInverseImage B S hS T
    ((sheafCompose _ Stacks.AlgebraicGeometry.SheafOfModules.commRingCatULift.{u, u + 1}).obj N)
    ((Stacks.CategoryTheory.GrothendieckTopology.Point.ulift.{u + 1} (Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS (yoneda.obj T) xb (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T))))
  (asIso ((((Stacks.CategoryTheory.GrothendieckTopology.Point.ulift.{u + 1} (Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS (yoneda.obj T) xb
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)))).presheafFiber
        (A := CommRingCat.{u + 1})).map (Stacks.AlgebraicGeometry.Space.representedImageRestrictionToInverseImage B S hS T
          ((sheafCompose _ Stacks.AlgebraicGeometry.SheafOfModules.commRingCatULift.{u, u + 1}).obj N)))).symm ≪≫
    Stacks.uliftRingFiberIso' _ ((Stacks.AlgebraicGeometry.Space.representedImageOpenFunctor B S hS T).op ⋙ N.obj) ≪≫
    Stacks.AlgebraicGeometry.SheafOfModules.commRingCatULift.{u, u + 1}.mapIso
      (Stacks.AlgebraicGeometry.Space.representedImagePresheafFiberIso B S hS T xb N.obj)

/-- `AlgebraicGeometry.Space.representedInverseImageStalkIso` on germs: the germ of `ε⁻¹N` at
a lift of `x̄` of the image of a section of `N` over the image open is the lift of the ordinary
germ of that section at `x`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedInverseImageStalkIso_germ
    (N : Sheaf (Opens.grothendieckTopology ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T))
      CommRingCat.{u})
    (U : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T))
    (s : (Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS (yoneda.obj T) xb (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)).fiber.obj U) :
    ((Stacks.CategoryTheory.GrothendieckTopology.Point.ulift.{u + 1} (Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS (yoneda.obj T) xb
        (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)))).toPresheafFiber U (ULift.up s) _ ≫
      ((((Stacks.CategoryTheory.GrothendieckTopology.Point.ulift.{u + 1} (Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS (yoneda.obj T) xb
        (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)))).presheafFiber
          (A := CommRingCat.{u + 1})).map (Stacks.AlgebraicGeometry.Space.representedImageRestrictionToInverseImage B S hS T
          ((sheafCompose _ Stacks.AlgebraicGeometry.SheafOfModules.commRingCatULift.{u, u + 1}).obj N))) ≫
      (Stacks.AlgebraicGeometry.Space.representedInverseImageStalkIso B S hS T xb N).hom =
      Stacks.AlgebraicGeometry.SheafOfModules.commRingCatULift.{u, u + 1}.map
        (TopCat.Presheaf.germ (X := ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T).toTopCat) N.obj
          ((Stacks.AlgebraicGeometry.Space.representedImageOpenFunctor B S hS T).obj U) _
          (Stacks.AlgebraicGeometry.Space.chartPoint_yonedaIdentityNeighborhood_mem B S hS T xb U s)) := by
  have := Stacks.AlgebraicGeometry.Space.W_isInvertedBy_representedImageRestrictionToInverseImage B S hS T
    ((sheafCompose _ Stacks.AlgebraicGeometry.SheafOfModules.commRingCatULift.{u, u + 1}).obj N)
    ((Stacks.CategoryTheory.GrothendieckTopology.Point.ulift.{u + 1} (Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS (yoneda.obj T) xb (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T))))
  simp only [Stacks.AlgebraicGeometry.Space.representedInverseImageStalkIso, Iso.trans_hom, Iso.symm_hom, asIso_inv,
    IsIso.hom_inv_id_assoc]
  have h1 := Stacks.uliftRingFiberIso'_germ
    (Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS (yoneda.obj T) xb (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T))
    ((Stacks.AlgebraicGeometry.Space.representedImageOpenFunctor B S hS T).op ⋙ N.obj) U s
  have h2 := Stacks.AlgebraicGeometry.Space.toPresheafFiber_representedImagePresheafFiberIso_hom B S hS T xb N.obj U s
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans
    ((Functor.map_comp _ _ _).symm.trans (congrArg _ h2)))

/-- The transpose under `AlgebraicGeometry.Space.representedRestrictionAdjunction`, over an
étale chart `U`: evaluate at the image open of `U`, then restrict along the unit
`U ⟶ ε(image of U)`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedRestrictionAdjunction_homEquiv_symm_app
    (P : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T).Opensᵒᵖ ⥤ CommRingCat.{u + 1})
    (Q : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T))ᵒᵖ ⥤ CommRingCat.{u + 1})
    (β : P ⟶ (Stacks.AlgebraicGeometry.Space.representedOpensToSmallEtale B S hS T).op ⋙ Q)
    (U : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T)) :
    (((Stacks.AlgebraicGeometry.Space.representedRestrictionAdjunction B S hS T).homEquiv P Q).symm β).app (op U) =
      β.app (op ((Stacks.AlgebraicGeometry.Space.representedImageOpenFunctor B S hS T).obj U)) ≫
        Q.map ((Stacks.AlgebraicGeometry.Space.representedImageOpenAdjunction B S hS T).unit.app U).op := by
  rw [Adjunction.homEquiv_counit]
  simp [Adjunction.whiskerLeft_counit_app_app]

/-- The comparison map followed by the inverse-image form of `ε♯` is the transpose of the
restriction form `AlgebraicGeometry.Space.representedZariskiSharp` of `ε♯`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedImageRestrictionToInverseImage_comp_fSharpInverseImage :
    Stacks.AlgebraicGeometry.Space.representedImageRestrictionToInverseImage B S hS T (Stacks.AlgebraicGeometry.Space.representedZariskiRingedTopos B S hS T).O ≫
        (Stacks.AlgebraicGeometry.Space.representedToZariskiRingedToposHom B S hS T).fSharpInverseImage.hom =
      ((Stacks.AlgebraicGeometry.Space.representedRestrictionAdjunction B S hS T).homEquiv _ _).symm
        (Stacks.AlgebraicGeometry.Space.representedZariskiSharp B S hS T).hom := by
  refine (Stacks.AlgebraicGeometry.Space.representedImageRestrictionToInverseImage_comp B S hS T _ _ _).trans
    (congrArg _ (congrArg InducedCategory.Hom.hom ?_))
  refine Eq.trans ?_ (Stacks.AlgebraicGeometry.Space.representedToZariskiRingedToposHom_fSharp_comp B S hS T)
  exact congrArg (· ≫ _) (Equiv.apply_symm_apply _ _)

/-- Over an étale chart `U`, the comparison map followed by the inverse-image form of `ε♯` sends
a lifted function on the image open of `U` to its restriction along the unit
`U ⟶ ε(image of U)`, read through `𝒪_{X₀}(W) = Γ(W, 𝒪_W)`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedImageRestrictionToInverseImage_comp_fSharpInverseImage_app
    (U : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T)) :
    (Stacks.AlgebraicGeometry.Space.representedImageRestrictionToInverseImage B S hS T (Stacks.AlgebraicGeometry.Space.representedZariskiRingedTopos B S hS T).O ≫
        (Stacks.AlgebraicGeometry.Space.representedToZariskiRingedToposHom B S hS T).fSharpInverseImage.hom).app (op U) =
      Stacks.AlgebraicGeometry.SheafOfModules.commRingCatULift.{u, u + 1}.map
          (Scheme.Opens.topIso ((Stacks.AlgebraicGeometry.Space.representedImageOpenFunctor B S hS T).obj U)).inv ≫
        (Stacks.AlgebraicGeometry.Space.smallEtaleStructureSheafULift B S hS
          ⟨yoneda.obj T, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T⟩).obj.map
          ((Stacks.AlgebraicGeometry.Space.representedImageOpenAdjunction B S hS T).unit.app U).op := by
  rw [Stacks.AlgebraicGeometry.Space.representedImageRestrictionToInverseImage_comp_fSharpInverseImage,
    ← Stacks.AlgebraicGeometry.Space.representedZariskiSharp_hom_app]
  exact Stacks.AlgebraicGeometry.Space.representedRestrictionAdjunction_homEquiv_symm_app B S hS T _ _ _ U

/-- The comparison map followed by the inverse-image form of `ε♯`, on a lifted section over the
image open of an étale chart. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedImageRestrictionToInverseImage_comp_fSharpInverseImage_app_apply
    (U : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T))
    (a : Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T, (Stacks.AlgebraicGeometry.Space.representedImageOpenFunctor B S hS T).obj U)) :
    (Stacks.AlgebraicGeometry.Space.representedImageRestrictionToInverseImage B S hS T (Stacks.AlgebraicGeometry.Space.representedZariskiRingedTopos B S hS T).O ≫
        (Stacks.AlgebraicGeometry.Space.representedToZariskiRingedToposHom B S hS T).fSharpInverseImage.hom).app (op U)
        (ULift.up a) =
      (Stacks.AlgebraicGeometry.Space.smallEtaleStructureSheafULift B S hS
          ⟨yoneda.obj T, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T⟩).obj.map
          ((Stacks.AlgebraicGeometry.Space.representedImageOpenAdjunction B S hS T).unit.app U).op
        (ULift.up
          ((Scheme.Opens.topIso ((Stacks.AlgebraicGeometry.Space.representedImageOpenFunctor B S hS T).obj U)).inv a)) := by
  rw [Stacks.AlgebraicGeometry.Space.representedImageRestrictionToInverseImage_comp_fSharpInverseImage_app]
  rfl

/-- Every lift of `x̄` into the étale chart given by an open `W ∋ x` is the lift used by
`AlgebraicGeometry.Space.chartOpenNeighborhood`. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.geometricFiber_representedOpensToSmallEtale_eq_aux
    (W : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T).Opens)
    (hw : Stacks.AlgebraicGeometry.Space.chartPoint B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.Space.yonedaIdentityNeighborhood T xb) ∈ W)
    (q : Stacks.AlgebraicGeometry.Space.GeometricFiber B S hS (yoneda.obj T) xb ((Stacks.AlgebraicGeometry.Space.representedOpensToSmallEtale B S hS T).obj W)) :
    q.val = (Stacks.AlgebraicGeometry.Space.chartOpenNeighborhood B S hS (Stacks.AlgebraicGeometry.Space.yonedaIdentityNeighborhood T xb) W hw).point := by
  let V₀ := Stacks.AlgebraicGeometry.Space.yonedaIdentityNeighborhood T xb
  have hmono : ∀ p p' : xb.val.siteObject ⟶ Stacks.AlgebraicGeometry.Space.chartOpenOver B S hS V₀.chart W,
      p ≫ Stacks.AlgebraicGeometry.Space.chartOpenOverι B S hS V₀.chart W = p' ≫ Stacks.AlgebraicGeometry.Space.chartOpenOverι B S hS V₀.chart W → p = p' := by
    intro p p' h
    apply Over.OverMorphism.ext
    apply ObjectProperty.hom_ext
    exact (cancel_mono W.ι).1 (congrArg (fun k => k.left.hom) h)
  exact hmono _ _ (q.property.trans (Stacks.AlgebraicGeometry.Space.chartOpenNeighborhood_point_comp B S hS V₀ W hw).symm)

/-- Transporting a lift of `x̄` into an étale chart `U` along the unit `U ⟶ ε(image of U)`
gives the lift of `x̄` into the Zariski open `image of U ⊆ X₀` used by
`AlgebraicGeometry.Space.chartOpenNeighborhood`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.geometricFiber_map_representedImageOpenAdjunction_unit
    (U : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T)) (s : Stacks.AlgebraicGeometry.Space.GeometricFiber B S hS (yoneda.obj T) xb U) :
    ((Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS (yoneda.obj T) xb (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)).fiber.map
        ((Stacks.AlgebraicGeometry.Space.representedImageOpenAdjunction B S hS T).unit.app U) s).val =
      (Stacks.AlgebraicGeometry.Space.chartOpenNeighborhood B S hS (Stacks.AlgebraicGeometry.Space.yonedaIdentityNeighborhood T xb)
        ((Stacks.AlgebraicGeometry.Space.representedImageOpenFunctor B S hS T).obj U)
        (Stacks.AlgebraicGeometry.Space.chartPoint_yonedaIdentityNeighborhood_mem B S hS T xb U s)).point :=
  Stacks.AlgebraicGeometry.Space.geometricFiber_representedOpensToSmallEtale_eq_aux B S hS T xb _ _ _

/-- **Lifts of `x̄` into a Zariski open of `X₀` are unique**: every lift of `x̄` into the étale
chart given by an open `W ∋ x` is the lift used by
`AlgebraicGeometry.Space.chartOpenNeighborhood`, the open immersion `W ⟶ X₀` being a
monomorphism. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.geometricFiber_representedOpensToSmallEtale_eq
    (W : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T).Opens)
    (hw : Stacks.AlgebraicGeometry.Space.chartPoint B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.Space.yonedaIdentityNeighborhood T xb) ∈ W)
    (q : Stacks.AlgebraicGeometry.Space.GeometricFiber B S hS (yoneda.obj T) xb ((Stacks.AlgebraicGeometry.Space.representedOpensToSmallEtale B S hS T).obj W)) :
    q.val = (Stacks.AlgebraicGeometry.Space.chartOpenNeighborhood B S hS (Stacks.AlgebraicGeometry.Space.yonedaIdentityNeighborhood T xb) W hw).point :=
  Stacks.AlgebraicGeometry.Space.geometricFiber_representedOpensToSmallEtale_eq_aux B S hS T xb W hw q

/-- The germ in the étale local ring at a lift of `x̄` into the chart given by an open `W ∋ x`
is the germ at `AlgebraicGeometry.Space.chartOpenNeighborhood`: that lift is unique. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.etaleLocalRingGerm_representedOpensToSmallEtale
    (W : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T).Opens)
    (hw : Stacks.AlgebraicGeometry.Space.chartPoint B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.Space.yonedaIdentityNeighborhood T xb) ∈ W)
    (q : Stacks.AlgebraicGeometry.Space.GeometricFiber B S hS (yoneda.obj T) xb ((Stacks.AlgebraicGeometry.Space.representedOpensToSmallEtale B S hS T).obj W))
    (a : (Stacks.AlgebraicGeometry.Space.structurePresheaf B S hS (yoneda.obj T)).obj
      (op ((Stacks.AlgebraicGeometry.Space.representedOpensToSmallEtale B S hS T).obj W))) :
    Stacks.AlgebraicGeometry.Space.etaleLocalRingGerm B S hS (yoneda.obj T) xb (op ⟨_, q.val, q.property⟩) a =
      Stacks.AlgebraicGeometry.Space.etaleLocalRingGerm B S hS (yoneda.obj T) xb
        (op (Stacks.AlgebraicGeometry.Space.chartOpenNeighborhood B S hS (Stacks.AlgebraicGeometry.Space.yonedaIdentityNeighborhood T xb) W hw)) a := by
  have hq := Stacks.AlgebraicGeometry.Space.geometricFiber_representedOpensToSmallEtale_eq B S hS T xb W hw q
  obtain ⟨q, hq'⟩ := q
  simp only at hq
  subst hq
  rfl

/-- The canonical map `𝒪_{X₀, x} → 𝒪_{X, x̄}` of Stacks 05VP on the germ of a function `b` on an
open `W ∋ x` is the germ of `b` at any lift of `x̄` into the chart `W`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartLocalRingToEtaleLocalRing_germ_representedOpens
    (W : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T).Opens)
    (hw : Stacks.AlgebraicGeometry.Space.chartPoint B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.Space.yonedaIdentityNeighborhood T xb) ∈ W)
    (b : Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T, W))
    (q : Stacks.AlgebraicGeometry.Space.GeometricFiber B S hS (yoneda.obj T) xb ((Stacks.AlgebraicGeometry.Space.representedOpensToSmallEtale B S hS T).obj W)) :
    Stacks.AlgebraicGeometry.Space.etaleLocalRingGerm B S hS (yoneda.obj T) xb (op
        ⟨_, q.val, q.property⟩) ((Scheme.Opens.topIso W).inv b) =
      Stacks.AlgebraicGeometry.Space.chartLocalRingToEtaleLocalRing B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)
        (Stacks.AlgebraicGeometry.Space.yonedaIdentityNeighborhood T xb)
        (TopCat.Presheaf.germ (X := ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T).toTopCat)
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T).presheaf W _ hw b) :=
  (Stacks.AlgebraicGeometry.Space.etaleLocalRingGerm_representedOpensToSmallEtale B S hS T xb W hw q _).trans
    (Stacks.AlgebraicGeometry.Space.chartLocalRingToEtaleLocalRing_germ_open B S hS (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)
      (Stacks.AlgebraicGeometry.Space.yonedaIdentityNeighborhood T xb) W hw b).symm

/-- A ring homomorphism whose source and target are identified, through ring isomorphisms `e₀` and
`e`, with the lift of `𝒪_{X₀, x}` and with `𝒪_{X, x̄}`, and which becomes the canonical map of
Stacks 05VP, is a strict henselization up to ring isomorphisms of source and target. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.exists_isHenselization_of_chartLocalRingToEtaleLocalRing
    (xb : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS (yoneda.obj T)) {P₀ P : Type (u + 1)} [CommRing P₀] [CommRing P]
    (e₀ : P₀ ≃+* ULift.{u + 1}
      (Stacks.AlgebraicGeometry.Space.chartLocalRing B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.Space.yonedaIdentityNeighborhood T xb)))
    (e : P ≃+* Stacks.AlgebraicGeometry.Space.etaleLocalRing B S hS (yoneda.obj T) xb) (φ : P₀ →+* P)
    (hφ : ∀ y, e (φ y) = Stacks.AlgebraicGeometry.Space.chartLocalRingToEtaleLocalRing B S hS (yoneda.obj T)
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T) (Stacks.AlgebraicGeometry.Space.yonedaIdentityNeighborhood T xb) (e₀ y).down) :
    ∃ (A₀ A : Type (u + 1)) (_ : CommRing A₀) (_ : CommRing A) (_ : IsLocalRing A₀)
      (_ : IsLocalRing A) (_ : Algebra A₀ A) (L : Type (u + 1)) (_ : Field L)
      (_ : Algebra (IsLocalRing.ResidueField A₀) L) (_ : Stacks.IsLocalRing.IsHenselization A₀ L A)
      (e₀ : P₀ ≃+* A₀) (e : P ≃+* A), ∀ y, e (φ y) = algebraMap A₀ A (e₀ y) := by
  let hX := Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T
  let V₀ := Stacks.AlgebraicGeometry.Space.yonedaIdentityNeighborhood T xb
  let R₀ := Stacks.AlgebraicGeometry.Space.chartLocalRing B S hS (yoneda.obj T) V₀
  let E := Stacks.AlgebraicGeometry.Space.etaleLocalRing B S hS (yoneda.obj T) xb
  let c := Stacks.AlgebraicGeometry.Space.chartLocalRingToEtaleLocalRing B S hS (yoneda.obj T) hX V₀
  let hE : IsLocalRing E := Stacks.AlgebraicGeometry.Space.isLocalRing_etaleLocalRing B S hS _ hX xb
  let : Algebra R₀ E := c.toAlgebra
  have : Stacks.IsLocalRing.IsHenselization R₀
      (separableClosure (IsLocalRing.ResidueField R₀) (Stacks.AlgebraicGeometry.Space.chartGeometricPoint V₀).residueField) E :=
    Stacks.AlgebraicGeometry.Space.isHenselization_etaleLocalRing_chart B S hS hX V₀
  let σ : ULift.{u + 1} R₀ ≃+* R₀ := ULift.ringEquiv
  let hA₀ : IsLocalRing (ULift.{u + 1} R₀) := σ.symm.isLocalRing
  let alg : Algebra (ULift.{u + 1} R₀) E := (c.comp σ.toRingHom).toAlgebra
  have : IsLocalHom c := Stacks.AlgebraicGeometry.Space.isLocalHom_chartLocalRingToEtaleLocalRing B S hS _ hX V₀
  have : IsLocalHom σ.toRingHom := ⟨fun _ h => (isLocalHom_equiv σ).map_nonunit _ h⟩
  have : IsLocalHom (algebraMap (ULift.{u + 1} R₀) E) :=
    RingHom.isLocalHom_comp c σ.toRingHom
  have hH := Stacks.IsLocalRing.IsHenselization.residueField_of_ringEquiv
    (L := separableClosure (IsLocalRing.ResidueField R₀) (Stacks.AlgebraicGeometry.Space.chartGeometricPoint V₀).residueField)
    (Rh := E) σ (fun _ => rfl)
  exact ⟨ULift.{u + 1} R₀, E, inferInstance, inferInstance, hA₀, hE, alg,
    IsLocalRing.ResidueField E, inferInstance, inferInstance, hH, e₀, e, hφ⟩

/-- **The stalk of `ε♯` at a geometric point is a strict henselization (Stacks 05V1, 04KF).**
At the universe lift of the point of the small étale site attached to a geometric point `x̄` of
`yoneda.obj T`, lying over the point `x` of `X₀`, the stalk of the inverse-image form
`ε⁻¹𝒪_{X₀} ⟶ 𝒪_X` of the structure map of `ε` is, up to ring isomorphisms of source and target,
the canonical map `𝒪_{X₀, x} → 𝒪_{X, x̄}` of Stacks 05VP (lifted to the universe `u + 1`), which
is a strict henselization by Stacks 04KF. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedToZariskiRingedToposHom_stalk_isHenselization :
    ∃ (A₀ A : Type (u + 1)) (_ : CommRing A₀) (_ : CommRing A) (_ : IsLocalRing A₀)
      (_ : IsLocalRing A) (_ : Algebra A₀ A) (L : Type (u + 1)) (_ : Field L)
      (_ : Algebra (IsLocalRing.ResidueField A₀) L) (_ : Stacks.IsLocalRing.IsHenselization A₀ L A)
      (e₀ : (((Stacks.CategoryTheory.GrothendieckTopology.Point.ulift.{u + 1} (Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS (yoneda.obj T) xb
          (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)))).presheafFiber
            (A := CommRingCat.{u + 1})).obj
          ((inverseImageCommRingFunctor
            (Stacks.AlgebraicGeometry.Space.representedToZariskiRingedToposHom B S hS T).toToposHom).obj
              (Stacks.AlgebraicGeometry.Space.representedZariskiRingedTopos B S hS T).O).obj ≃+* A₀)
      (e : (((Stacks.CategoryTheory.GrothendieckTopology.Point.ulift.{u + 1} (Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS (yoneda.obj T) xb
          (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)))).presheafFiber
            (A := CommRingCat.{u + 1})).obj
          (Stacks.AlgebraicGeometry.Space.smallEtaleStructureSheafULift B S hS
            ⟨yoneda.obj T, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T⟩).obj ≃+* A),
      ∀ y, e ((((Stacks.CategoryTheory.GrothendieckTopology.Point.ulift.{u + 1} (Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS (yoneda.obj T) xb
          (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)))).presheafFiber
            (A := CommRingCat.{u + 1})).map
          (Stacks.AlgebraicGeometry.Space.representedToZariskiRingedToposHom B S hS T).fSharpInverseImage.hom y) =
        algebraMap A₀ A (e₀ y) := by
  let hX := Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T
  let Φ₀ := Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS (yoneda.obj T) xb hX
  let Φ := (Stacks.CategoryTheory.GrothendieckTopology.Point.ulift.{u + 1} Φ₀)
  let V₀ := Stacks.AlgebraicGeometry.Space.yonedaIdentityNeighborhood T xb
  let c := Stacks.AlgebraicGeometry.Space.chartLocalRingToEtaleLocalRing B S hS (yoneda.obj T) hX V₀
  let ρ := Stacks.AlgebraicGeometry.Space.representedImageRestrictionToInverseImage B S hS T
    (Stacks.AlgebraicGeometry.Space.representedZariskiRingedTopos B S hS T).O
  have : IsIso ((Φ.presheafFiber (A := CommRingCat.{u + 1})).map ρ) :=
    Stacks.AlgebraicGeometry.Space.W_isInvertedBy_representedImageRestrictionToInverseImage B S hS T _ Φ
  let e₀ := (Stacks.AlgebraicGeometry.Space.representedInverseImageStalkIso B S hS T xb
    ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T).sheaf).commRingCatIsoToRingEquiv
  let e := Stacks.AlgebraicGeometry.Space.smallEtaleStructureSheafULiftStalkEquiv B S hS ⟨yoneda.obj T, hX⟩ xb
  have key : ∀ y, e ((Φ.presheafFiber (A := CommRingCat.{u + 1})).map
      (Stacks.AlgebraicGeometry.Space.representedToZariskiRingedToposHom B S hS T).fSharpInverseImage.hom y) = c (e₀ y).down := by
    intro y
    obtain ⟨z, rfl⟩ := (ConcreteCategory.bijective_of_isIso
      ((Φ.presheafFiber (A := CommRingCat.{u + 1})).map ρ)).2 y
    obtain ⟨U, ⟨s⟩, ⟨a⟩, rfl⟩ := Φ.toPresheafFiber_jointly_surjective z
    let g := (Stacks.AlgebraicGeometry.Space.representedToZariskiRingedToposHom B S hS T).fSharpInverseImage
    let Rx := Stacks.AlgebraicGeometry.Space.smallEtaleStructureSheafULift B S hS ⟨yoneda.obj T, hX⟩
    let G := Stacks.AlgebraicGeometry.Space.representedImageOpenFunctor B S hS T
    let η := (Stacks.AlgebraicGeometry.Space.representedImageOpenAdjunction B S hS T).unit.app U
    let hw := Stacks.AlgebraicGeometry.Space.chartPoint_yonedaIdentityNeighborhood_mem B S hS T xb U s
    -- the left-hand side: the germ of the image section
    have h1 : (Φ.presheafFiber (A := CommRingCat.{u + 1})).map g.hom
        ((Φ.presheafFiber (A := CommRingCat.{u + 1})).map ρ
          (Φ.toPresheafFiber U (ULift.up s)
            ((Stacks.AlgebraicGeometry.Space.representedImageOpenFunctor B S hS T).op ⋙
              (Stacks.AlgebraicGeometry.Space.representedZariskiRingedTopos B S hS T).O.obj) (ULift.up a))) =
        Φ.toPresheafFiber U (ULift.up s) Rx.obj ((ρ ≫ g.hom).app (op U) (ULift.up a)) :=
      (ConcreteCategory.congr_hom
        ((Φ.presheafFiber (A := CommRingCat.{u + 1})).map_comp ρ g.hom).symm _).trans
        (Φ.toPresheafFiber_naturality_apply (ρ ≫ g.hom) U (ULift.up s) (ULift.up a))
    have h2 : (ρ ≫ g.hom).app (op U) (ULift.up a) = Rx.obj.map η.op
        (ULift.up ((Scheme.Opens.topIso (G.obj U)).inv a)) :=
      Stacks.AlgebraicGeometry.Space.representedImageRestrictionToInverseImage_comp_fSharpInverseImage_app_apply B S hS T U a
    have h3 := ConcreteCategory.congr_hom (Φ.toPresheafFiber_w η (ULift.up s) Rx.obj)
      (ULift.up ((Scheme.Opens.topIso (G.obj U)).inv a))
    have h4 := Stacks.AlgebraicGeometry.Space.smallEtaleStructureSheafULiftStalkEquiv_germ B S hS ⟨yoneda.obj T, hX⟩ xb
      ((Stacks.AlgebraicGeometry.Space.representedOpensToSmallEtale B S hS T).obj (G.obj U)) (Φ₀.fiber.map η s)
      ((Scheme.Opens.topIso (G.obj U)).inv a)
    -- the right-hand side: the canonical map on the ordinary germ
    have h5 := ConcreteCategory.congr_hom (Stacks.AlgebraicGeometry.Space.representedInverseImageStalkIso_germ B S hS T xb
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T).sheaf U s) (ULift.up a)
    have h6 := Stacks.AlgebraicGeometry.Space.chartLocalRingToEtaleLocalRing_germ_open B S hS hX V₀ (G.obj U) hw a
    refine Eq.trans (congrArg (Stacks.AlgebraicGeometry.Space.smallEtaleStructureSheafULiftStalkEquiv B S hS ⟨yoneda.obj T, hX⟩ xb)
      (h1.trans (congrArg _ h2))) ?_
    refine Eq.trans (congrArg (Stacks.AlgebraicGeometry.Space.smallEtaleStructureSheafULiftStalkEquiv B S hS ⟨yoneda.obj T, hX⟩ xb)
      h3) ?_
    refine Eq.trans h4 ?_
    refine Eq.trans ?_ (congrArg (fun z => c z.down) h5.symm)
    refine Eq.trans ?_ h6.symm
    exact Stacks.AlgebraicGeometry.Space.etaleLocalRingGerm_representedOpensToSmallEtale B S hS T xb (G.obj U) hw _ _
  exact Stacks.AlgebraicGeometry.Space.exists_isHenselization_of_chartLocalRingToEtaleLocalRing B S hS T xb e₀ e _ key

omit xb in
/-- **The stalks of `ε♯` along the geometric points are strict henselizations.**  At every
point of the conservative family of universe lifts of the points of the small étale site
attached to the geometric points of `yoneda.obj T`
(`AlgebraicGeometry.Space.isConservativeFamilyOfPoints_uliftEtaleSitePoint`), the stalk of the
inverse-image form `ε⁻¹𝒪_{X₀} ⟶ 𝒪_X` of the structure map of `ε` is a henselization of the local
ring of its source, up to ring isomorphisms of source and target: this is
`AlgebraicGeometry.Space.representedToZariskiRingedToposHom_stalk_isHenselization` at each
geometric point. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedToZariskiRingedToposHom_stalk_isHenselization_of_mem
    (Φ : (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T)).Point.{u + 1})
    (hΦ : ObjectProperty.ofObj (fun x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS (yoneda.obj T) =>
      (Stacks.CategoryTheory.GrothendieckTopology.Point.ulift.{u + 1} (Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS (yoneda.obj T) x
        (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)))) Φ) :
    ∃ (A₀ A : Type (u + 1)) (_ : CommRing A₀) (_ : CommRing A) (_ : IsLocalRing A₀)
      (_ : IsLocalRing A) (_ : Algebra A₀ A) (L : Type (u + 1)) (_ : Field L)
      (_ : Algebra (IsLocalRing.ResidueField A₀) L) (_ : Stacks.IsLocalRing.IsHenselization A₀ L A)
      (e₀ : (Φ.presheafFiber (A := CommRingCat.{u + 1})).obj
          ((inverseImageCommRingFunctor
            (Stacks.AlgebraicGeometry.Space.representedToZariskiRingedToposHom B S hS T).toToposHom).obj
              (Stacks.AlgebraicGeometry.Space.representedZariskiRingedTopos B S hS T).O).obj ≃+* A₀)
      (e : (Φ.presheafFiber (A := CommRingCat.{u + 1})).obj
          (Stacks.AlgebraicGeometry.Space.smallEtaleStructureSheafULift B S hS
            ⟨yoneda.obj T, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T⟩).obj ≃+* A),
      ∀ y, e ((Φ.presheafFiber (A := CommRingCat.{u + 1})).map
          (Stacks.AlgebraicGeometry.Space.representedToZariskiRingedToposHom B S hS T).fSharpInverseImage.hom y) =
        algebraMap A₀ A (e₀ y) := by
  obtain ⟨xb⟩ := hΦ
  exact Stacks.AlgebraicGeometry.Space.representedToZariskiRingedToposHom_stalk_isHenselization B S hS T xb

/-! ### The stalks of the base map of the square of Remark 08GH -/

section Square

variable {T₁ T₂ : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (h : T₁ ⟶ T₂)

/-- A lifted morphism of sheaves of commutative rings, followed by any map, on a lifted section:
the lift is computed sectionwise. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.sheafCompose_commRingCatULift_map_comp_apply {C : Type*} [Category C]
    {J : GrothendieckTopology C}
    [J.HasSheafCompose Stacks.AlgebraicGeometry.SheafOfModules.commRingCatULift.{u, u + 1}]
    {P P' : Sheaf J CommRingCat.{u}} (φ : P ⟶ P') (W : Cᵒᵖ) {Z : CommRingCat.{u + 1}}
    (m : Stacks.AlgebraicGeometry.SheafOfModules.commRingCatULift.{u, u + 1}.obj (P'.obj.obj W) ⟶ Z)
    (c : P.obj.obj W) :
    (((sheafCompose J Stacks.AlgebraicGeometry.SheafOfModules.commRingCatULift.{u, u + 1}).map φ).hom.app W ≫ m)
        (ULift.up c) = m (ULift.up (φ.hom.app W c)) :=
  rfl

/-- Sections of a composite of three morphisms of sheaves of commutative rings. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.sheafHom_comp_comp_app_apply {C : Type*} [Category C]
    {J : GrothendieckTopology C} {P Q R W : Sheaf J CommRingCat.{u}} (a : P ⟶ Q) (m : Q ⟶ R)
    (r : R ⟶ W) (V : Cᵒᵖ) (b : P.obj.obj V) :
    (a ≫ m ≫ r).hom.app V b = r.hom.app V (m.hom.app V (a.hom.app V b)) :=
  rfl

/-- Restriction along the geometric half of the square of Remark 08GH is, over an open `V` of
`Y₀`, restriction along the comparison `f₀⁻¹V ⟶ X ×_Y V` of étale charts. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedBaseChangeRestriction_app_hom_app
    (G : Sheaf (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T₁)) CommRingCat.{u})
    (V : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₂).Opens) :
    ((Stacks.AlgebraicGeometry.Space.representedBaseChangeRestriction B S hS h).app G).hom.app (op V) =
      G.obj.map ((Stacks.AlgebraicGeometry.Space.representedOpensBaseChangeIso B S hS h).hom.app V).op := by
  rfl

/-- `AlgebraicGeometry.Space.representedBaseSharp` on a section `b` of `𝒪_{Y₀}` over `V`: view
`b` as a function on the chart `V` of `yoneda.obj T₂`, take its image under the unit of
`f⁻¹ ⊣ f_*` on the base change `X ×_Y V`, and restrict it to the chart `f₀⁻¹V` of
`yoneda.obj T₁` along the geometric half of the square. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedBaseSharp_hom_app_apply (V : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₂).Opens)
    (b : Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₂, V)) :
    (Stacks.AlgebraicGeometry.Space.representedBaseSharp B S hS h).hom.app (op V) b =
      ((inverseImageCommRingFunctor (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS
          (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h)).toToposHom).obj
          (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS
            ⟨yoneda.obj T₂, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T₂⟩).O).obj.map
        ((Stacks.AlgebraicGeometry.Space.representedOpensBaseChangeIso B S hS h).hom.app V).op
        (((((commRingImageAdjunction.{u, u, u, u + 1, u, u + 1}
          (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h)).toToposHom).homEquiv
            _ _ (𝟙 _)) ≫ (Stacks.AlgebraicGeometry.Space.chartComparisonCommRing B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h)
              (Stacks.AlgebraicGeometry.Space.relativelyRepresentable_yoneda_map B S hS h)).hom.app _).hom.app
          (op ((Stacks.AlgebraicGeometry.Space.representedOpensToSmallEtale B S hS T₂).obj V)))
          ((Scheme.Opens.topIso V).inv b)) := by
  refine (Stacks.AlgebraicGeometry.Space.sheafHom_comp_comp_app_apply _ _ _ _ _).trans ?_
  refine (ConcreteCategory.congr_hom
    (Stacks.AlgebraicGeometry.Space.representedBaseChangeRestriction_app_hom_app B S hS h _ V) _).trans ?_
  rfl

/-- The comparison map followed by the base map of the square of Remark 08GH, over an étale
chart `U` of `yoneda.obj T₁`: the lift of `AlgebraicGeometry.Space.representedBaseMapU` over the
image open of `U`, followed by restriction along the unit `U ⟶ ε(image of U)`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedImageRestrictionToInverseImage_comp_baseMap_app
    (U : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T₁)) :
    (Stacks.AlgebraicGeometry.Space.representedImageRestrictionToInverseImage B S hS T₁
        ((sheafCompose (Opens.grothendieckTopology ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₁))
          Stacks.AlgebraicGeometry.SheafOfModules.commRingCatULift.{u, u + 1}).obj
          ((inverseImageCommRingFunctor
            (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h)).toToposHom).obj
            (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₂)).O)) ≫
        (Stacks.AlgebraicGeometry.Space.representedBaseMap B S hS h).hom).app (op U) =
      ((sheafCompose (Opens.grothendieckTopology ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₁))
          Stacks.AlgebraicGeometry.SheafOfModules.commRingCatULift.{u, u + 1}).map (Stacks.AlgebraicGeometry.Space.representedBaseMapU B S hS h)).hom.app
            (op ((Stacks.AlgebraicGeometry.Space.representedImageOpenFunctor B S hS T₁).obj U)) ≫
        ((Stacks.AlgebraicGeometry.SheafOfModules.sheafULift.{u, u + 1, u}
            (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T₁))).obj
          ((inverseImageCommRingFunctor (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS
            (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h)).toToposHom).obj
            (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS
              ⟨yoneda.obj T₂, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T₂⟩).O)).obj.map
          ((Stacks.AlgebraicGeometry.Space.representedImageOpenAdjunction B S hS T₁).unit.app U).op := by
  let JZ := Opens.grothendieckTopology ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₁)
  let JE := Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T₁)
  let M := (sheafCompose JZ Stacks.AlgebraicGeometry.SheafOfModules.commRingCatULift.{u, u + 1}).obj
    ((inverseImageCommRingFunctor
      (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h)).toToposHom).obj
      (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₂)).O)
  let Q := (Stacks.AlgebraicGeometry.SheafOfModules.sheafULift.{u, u + 1, u} JE).obj
    ((inverseImageCommRingFunctor (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS
      (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h)).toToposHom).obj
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS ⟨yoneda.obj T₂, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T₂⟩).O)
  let rI := restrictionCommRingIso JZ JE (Stacks.AlgebraicGeometry.Space.representedOpensToSmallEtale B S hS T₁) Q
  let X := (sheafCompose JZ Stacks.AlgebraicGeometry.SheafOfModules.commRingCatULift.{u, u + 1}).map
    (Stacks.AlgebraicGeometry.Space.representedBaseMapU B S hS h)
  have h1 := Stacks.AlgebraicGeometry.Space.representedImageRestrictionToInverseImage_comp B S hS T₁ M Q
    (Stacks.AlgebraicGeometry.Space.representedBaseMap B S hS h)
  have h2 : (commRingImageAdjunction (Stacks.AlgebraicGeometry.Space.representedToZariskiMorphismOfTopoi B S hS T₁)).homEquiv M Q
      (Stacks.AlgebraicGeometry.Space.representedBaseMap B S hS h) ≫ rI.hom = X :=
    (congrArg (· ≫ rI.hom) (Equiv.apply_symm_apply _ _)).trans ((Category.assoc _ _ _).trans
      ((congrArg (X ≫ ·) rI.inv_hom_id).trans (Category.comp_id _)))
  refine (NatTrans.congr_app h1 (op U)).trans ?_
  refine (NatTrans.congr_app (congrArg (fun k : M ⟶ (Stacks.AlgebraicGeometry.Space.representedOpensToSmallEtale B S hS
    T₁).sheafPushforwardContinuous CommRingCat.{u + 1} JZ JE |>.obj Q =>
      ((Stacks.AlgebraicGeometry.Space.representedRestrictionAdjunction B S hS T₁).homEquiv M.obj
        ((sheafToPresheaf JE CommRingCat.{u + 1}).obj Q)).symm k.hom) h2) (op U)).trans ?_
  exact Stacks.AlgebraicGeometry.Space.representedRestrictionAdjunction_homEquiv_symm_app B S hS T₁ _ _ _ U

/-- `AlgebraicGeometry.Space.representedImageRestrictionToInverseImage_comp_baseMap_app` on a
lifted section over the image open. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedImageRestrictionToInverseImage_comp_baseMap_app_apply
    (U : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T₁))
    (c : ((inverseImageCommRingFunctor
      (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h)).toToposHom).obj
        (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₂)).O).obj.obj
          (op ((Stacks.AlgebraicGeometry.Space.representedImageOpenFunctor B S hS T₁).obj U))) :
    (Stacks.AlgebraicGeometry.Space.representedImageRestrictionToInverseImage B S hS T₁
        ((sheafCompose (Opens.grothendieckTopology ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₁))
          Stacks.AlgebraicGeometry.SheafOfModules.commRingCatULift.{u, u + 1}).obj
          ((inverseImageCommRingFunctor
            (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h)).toToposHom).obj
            (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₂)).O)) ≫
        (Stacks.AlgebraicGeometry.Space.representedBaseMap B S hS h).hom).app (op U) (ULift.up c) =
      ((Stacks.AlgebraicGeometry.SheafOfModules.sheafULift.{u, u + 1, u}
            (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T₁))).obj
          ((inverseImageCommRingFunctor (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS
            (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h)).toToposHom).obj
            (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS
              ⟨yoneda.obj T₂, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T₂⟩).O)).obj.map
          ((Stacks.AlgebraicGeometry.Space.representedImageOpenAdjunction B S hS T₁).unit.app U).op
        (ULift.up ((Stacks.AlgebraicGeometry.Space.representedBaseMapU B S hS h).hom.app
          (op ((Stacks.AlgebraicGeometry.Space.representedImageOpenFunctor B S hS T₁).obj U)) c)) := by
  refine (ConcreteCategory.congr_hom
    (Stacks.AlgebraicGeometry.Space.representedImageRestrictionToInverseImage_comp_baseMap_app B S hS h U) (ULift.up c)).trans ?_
  exact Stacks.AlgebraicGeometry.Space.sheafCompose_commRingCatULift_map_comp_apply (Stacks.AlgebraicGeometry.Space.representedBaseMapU B S hS h)
    (op ((Stacks.AlgebraicGeometry.Space.representedImageOpenFunctor B S hS T₁).obj U))
    (((Stacks.AlgebraicGeometry.SheafOfModules.sheafULift.{u, u + 1, u}
            (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T₁))).obj
          ((inverseImageCommRingFunctor (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS
            (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h)).toToposHom).obj
            (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS
              ⟨yoneda.obj T₂, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T₂⟩).O)).obj.map
          ((Stacks.AlgebraicGeometry.Space.representedImageOpenAdjunction B S hS T₁).unit.app U).op) c

/-- `AlgebraicGeometry.Space.representedBaseMapU` on the image of a section `b` of `𝒪_{Y₀}` over
`V` under the unit of `f₀⁻¹ ⊣ f₀,*` is `AlgebraicGeometry.Space.representedBaseSharp` on `b`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedBaseMapU_hom_app_unit (V : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₂).Opens)
    (b : Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₂, V)) :
    (Stacks.AlgebraicGeometry.Space.representedBaseMapU B S hS h).hom.app (op (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h) ⁻¹ᵁ V))
        ((((Stacks.AlgebraicGeometry.Scheme.Hom.zariskiInverseImageAdjunction ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h)).homEquiv
          _ _ (𝟙 _)).hom.app (op V)) b) =
      (Stacks.AlgebraicGeometry.Space.representedBaseSharp B S hS h).hom.app (op V) b := by
  let f₀ := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h
  let JY := Opens.grothendieckTopology ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₂)
  let JX := Opens.grothendieckTopology ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₁)
  let adj := commRingImageAdjunction (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom f₀).toToposHom
  let rN := restrictionCommRingNatIso JY JX (Opens.map f₀.base)
  let O := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₂)).O
  let G := ((Stacks.AlgebraicGeometry.Space.representedOpensToSmallEtale B S hS T₁).sheafPushforwardContinuous CommRingCat.{u}
    JX (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T₁))).obj
    ((inverseImageCommRingFunctor (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS
      (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h)).toToposHom).obj
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS ⟨yoneda.obj T₂, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T₂⟩).O)
  have key : (adj.ofNatIsoRight rN).homEquiv O _ (𝟙 _) ≫
      ((Opens.map f₀.base).sheafPushforwardContinuous CommRingCat.{u} JY JX).map
        (Stacks.AlgebraicGeometry.Space.representedBaseMapU B S hS h) = Stacks.AlgebraicGeometry.Space.representedBaseSharp B S hS h := by
    refine ((adj.ofNatIsoRight rN).homEquiv_naturality_right (𝟙 _)
      (Stacks.AlgebraicGeometry.Space.representedBaseMapU B S hS h)).symm.trans ?_
    refine (congrArg _ (Category.id_comp _)).trans ?_
    refine (Adjunction.homEquiv_ofNatIsoRight_apply adj rN _).trans ?_
    refine (congrArg (· ≫ rN.hom.app G) (Equiv.apply_symm_apply _ _)).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (restrictionCommRingIso JY JX (Opens.map f₀.base) G).inv_hom_id).trans (Category.comp_id _))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg InducedCategory.Hom.hom key)
    (op V)) b

variable (xb : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS (yoneda.obj T₁))

/-- The source of the stalk of `AlgebraicGeometry.Space.representedBaseMap` at the point attached
to `x̄`: the stalk of `ε⁻¹f₀⁻¹𝒪_{Y₀}` is the lift of `𝒪_{Y₀, y}`, `y` the image in `Y₀` of the
point `x` of `X₀` under `x̄` (Stacks 05V1, twice). -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.representedBaseMapSourceStalkEquiv :
    (((Stacks.CategoryTheory.GrothendieckTopology.Point.ulift.{u + 1} (Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS (yoneda.obj T₁) xb
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T₁)))).presheafFiber
        (A := CommRingCat.{u + 1})).obj
      ((Stacks.AlgebraicGeometry.Space.representedToZariskiRingedToposHom B S hS T₁).toToposHom.inverseImageRing.obj
        ((sheafCompose (Opens.grothendieckTopology ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₁))
          Stacks.AlgebraicGeometry.SheafOfModules.commRingCatULift.{u, u + 1}).obj
          ((inverseImageCommRingFunctor (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h)).toToposHom).obj
            (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₂)).O))).obj ≃+*
      ULift.{u + 1} (Stacks.AlgebraicGeometry.Space.chartLocalRing B S hS (yoneda.obj T₂)
        (Stacks.AlgebraicGeometry.Space.yonedaIdentityNeighborhood T₂
          (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h).hom xb))) :=
  ((Stacks.AlgebraicGeometry.Space.representedInverseImageStalkIso B S hS T₁ xb
      ((inverseImageCommRingFunctor (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h)).toToposHom).obj
        (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₂)).O)) ≪≫
    Stacks.AlgebraicGeometry.SheafOfModules.commRingCatULift.{u, u + 1}.mapIso
      (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiInverseImageStalkIso ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h)
        (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₂)).O
        (Stacks.AlgebraicGeometry.Space.chartPoint B S hS (yoneda.obj T₁)
          (Stacks.AlgebraicGeometry.Space.yonedaIdentityNeighborhood T₁ xb)))).commRingCatIsoToRingEquiv

/-- The germ in the stalk of `ε⁻¹f₀⁻¹𝒪_{Y₀}` at the point attached to `x̄` of a function `b` on
an open `V ∋ y` of `Y₀`: the image of `b` in `f₀⁻¹𝒪_{Y₀}(f₀⁻¹V)`, restricted to the image open of
the chart `f₀⁻¹V` and carried into `ε⁻¹` by the comparison map. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.representedBaseMapSourceGerm (V : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₂).Opens)
    (hy : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h
      (Stacks.AlgebraicGeometry.Space.chartPoint B S hS (yoneda.obj T₁) (Stacks.AlgebraicGeometry.Space.yonedaIdentityNeighborhood T₁ xb)) ∈ V)
    (b : Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₂, V)) :
    (((Stacks.CategoryTheory.GrothendieckTopology.Point.ulift.{u + 1} (Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS (yoneda.obj T₁) xb
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T₁)))).presheafFiber
        (A := CommRingCat.{u + 1})).obj
      ((Stacks.AlgebraicGeometry.Space.representedToZariskiRingedToposHom B S hS T₁).toToposHom.inverseImageRing.obj
        ((sheafCompose (Opens.grothendieckTopology ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₁))
          Stacks.AlgebraicGeometry.SheafOfModules.commRingCatULift.{u, u + 1}).obj
          ((inverseImageCommRingFunctor (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h)).toToposHom).obj
            (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₂)).O))).obj :=
  let hX₁ := Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T₁
  let f₀ := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h
  let Φ₀ := Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS (yoneda.obj T₁) xb hX₁
  let Φ := (Stacks.CategoryTheory.GrothendieckTopology.Point.ulift.{u + 1} Φ₀)
  let F₁ := Stacks.AlgebraicGeometry.Space.representedOpensToSmallEtale B S hS T₁
  let G₁ := Stacks.AlgebraicGeometry.Space.representedImageOpenFunctor B S hS T₁
  let x := Stacks.AlgebraicGeometry.Space.chartPoint B S hS (yoneda.obj T₁) (Stacks.AlgebraicGeometry.Space.yonedaIdentityNeighborhood T₁ xb)
  let N := (inverseImageCommRingFunctor (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom f₀).toToposHom).obj
    (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₂)).O
  let M := (sheafCompose (Opens.grothendieckTopology ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₁))
    Stacks.AlgebraicGeometry.SheafOfModules.commRingCatULift.{u, u + 1}).obj N
  let ρ := Stacks.AlgebraicGeometry.Space.representedImageRestrictionToInverseImage B S hS T₁ M
  let unitZ := (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiInverseImageAdjunction f₀).homEquiv
    (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₂)).O N (𝟙 N)
  let W := f₀ ⁻¹ᵁ V
  have hx : x ∈ W := hy
  let Nx := Stacks.AlgebraicGeometry.Space.chartOpenNeighborhood B S hS (Stacks.AlgebraicGeometry.Space.yonedaIdentityNeighborhood T₁ xb) W hx
  let U := F₁.obj W
  let s : Φ₀.fiber.obj U := ⟨Nx.point, Nx.point_comp⟩
  let res : G₁.obj U ⟶ W := (Stacks.AlgebraicGeometry.Space.representedImageOpenAdjunction B S hS T₁).counit.app W
  let c' := N.obj.map res.op (unitZ.hom.app (op V) b)
  (Φ.presheafFiber (A := CommRingCat.{u + 1})).map ρ
    (Φ.toPresheafFiber U (ULift.up s) (G₁.op ⋙ M.obj) (ULift.up c'))

/-- `AlgebraicGeometry.Space.representedBaseMapSourceStalkEquiv` sends the germ of `b` to the
germ of `b` at `y`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedBaseMapSourceStalkEquiv_germ (V : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₂).Opens)
    (hy : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h
      (Stacks.AlgebraicGeometry.Space.chartPoint B S hS (yoneda.obj T₁) (Stacks.AlgebraicGeometry.Space.yonedaIdentityNeighborhood T₁ xb)) ∈ V)
    (b : Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₂, V)) :
    Stacks.AlgebraicGeometry.Space.representedBaseMapSourceStalkEquiv B S hS h xb
        (Stacks.AlgebraicGeometry.Space.representedBaseMapSourceGerm B S hS h xb V hy b) =
      ULift.up (TopCat.Presheaf.germ (X := ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₂).toTopCat)
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₂).presheaf V
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h
          (Stacks.AlgebraicGeometry.Space.chartPoint B S hS (yoneda.obj T₁) (Stacks.AlgebraicGeometry.Space.yonedaIdentityNeighborhood T₁ xb))) hy b) := by
  let hX₁ := Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T₁
  let f₀ := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h
  let Φ₀ := Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS (yoneda.obj T₁) xb hX₁
  let F₁ := Stacks.AlgebraicGeometry.Space.representedOpensToSmallEtale B S hS T₁
  let G₁ := Stacks.AlgebraicGeometry.Space.representedImageOpenFunctor B S hS T₁
  let x := Stacks.AlgebraicGeometry.Space.chartPoint B S hS (yoneda.obj T₁) (Stacks.AlgebraicGeometry.Space.yonedaIdentityNeighborhood T₁ xb)
  let N := (inverseImageCommRingFunctor (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom f₀).toToposHom).obj
    (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₂)).O
  let unitZ := (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiInverseImageAdjunction f₀).homEquiv
    (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₂)).O N (𝟙 N)
  let W := f₀ ⁻¹ᵁ V
  have hx : x ∈ W := hy
  let Nx := Stacks.AlgebraicGeometry.Space.chartOpenNeighborhood B S hS (Stacks.AlgebraicGeometry.Space.yonedaIdentityNeighborhood T₁ xb) W hx
  let U := F₁.obj W
  let s : Φ₀.fiber.obj U := ⟨Nx.point, Nx.point_comp⟩
  let res : G₁.obj U ⟶ W := (Stacks.AlgebraicGeometry.Space.representedImageOpenAdjunction B S hS T₁).counit.app W
  let c' := N.obj.map res.op (unitZ.hom.app (op V) b)
  let I₂ := Stacks.AlgebraicGeometry.Scheme.Hom.zariskiInverseImageStalkIso f₀
    (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₂)).O x
  have hmem := Stacks.AlgebraicGeometry.Space.chartPoint_yonedaIdentityNeighborhood_mem B S hS T₁ xb U s
  have h1 := ConcreteCategory.congr_hom
    (Stacks.AlgebraicGeometry.Space.representedInverseImageStalkIso_germ B S hS T₁ xb N U s) (ULift.up c')
  have h2 : TopCat.Presheaf.germ (X := ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₁).toTopCat) N.obj
      (G₁.obj U) x hmem c' =
      TopCat.Presheaf.germ (X := ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₁).toTopCat) N.obj W x hx
        (unitZ.hom.app (op V) b) :=
    TopCat.Presheaf.germ_res_apply _ res x hmem _
  have h3 := ConcreteCategory.congr_hom (Stacks.AlgebraicGeometry.Scheme.Hom.germ_zariskiInverseImageStalkIso_inv f₀
    (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₂)).O x V hy) b
  refine (congrArg (fun w => Stacks.AlgebraicGeometry.SheafOfModules.commRingCatULift.{u, u + 1}.map I₂.hom w) h1).trans ?_
  refine congrArg ULift.up ((congrArg I₂.hom h2).trans ?_)
  exact (congrArg I₂.hom h3.symm).trans (ConcreteCategory.congr_hom I₂.inv_hom_id _)

/-- **The stalk of the base map on germs.**  The stalk of
`AlgebraicGeometry.Space.representedBaseMap` at the point attached to `x̄`, read in the étale local
ring of `Y` at `f(x̄)` (Stacks 04K2 (4)), sends the germ of a function `b` on an open `V ∋ y` of
`Y₀` to the image of the germ of `b` at `y` under the canonical map of Stacks 05VP. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedBaseMap_stalk_germ (V : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₂).Opens)
    (hy : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h
      (Stacks.AlgebraicGeometry.Space.chartPoint B S hS (yoneda.obj T₁) (Stacks.AlgebraicGeometry.Space.yonedaIdentityNeighborhood T₁ xb)) ∈ V)
    (b : Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₂, V)) :
    Stacks.AlgebraicGeometry.Space.smallEtaleInverseImageStructureSheafULiftStalkEquiv B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h)
        (Stacks.AlgebraicGeometry.Space.relativelyRepresentable_yoneda_map B S hS h) xb
        ((((Stacks.CategoryTheory.GrothendieckTopology.Point.ulift.{u + 1} (Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS (yoneda.obj T₁) xb
          (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T₁)))).presheafFiber
            (A := CommRingCat.{u + 1})).map (Stacks.AlgebraicGeometry.Space.representedBaseMap B S hS h).hom
          (Stacks.AlgebraicGeometry.Space.representedBaseMapSourceGerm B S hS h xb V hy b)) =
      Stacks.AlgebraicGeometry.Space.chartLocalRingToEtaleLocalRing B S hS (yoneda.obj T₂) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T₂)
        (Stacks.AlgebraicGeometry.Space.yonedaIdentityNeighborhood T₂ (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h).hom xb))
        (TopCat.Presheaf.germ (X := ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₂).toTopCat)
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₂).presheaf V
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h
          (Stacks.AlgebraicGeometry.Space.chartPoint B S hS (yoneda.obj T₁) (Stacks.AlgebraicGeometry.Space.yonedaIdentityNeighborhood T₁ xb))) hy b) := by
  let f := Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h
  let hf := Stacks.AlgebraicGeometry.Space.relativelyRepresentable_yoneda_map B S hS h
  let f₀ := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h
  let yb := Stacks.AlgebraicGeometry.Space.geometricPointMap f.hom xb
  let Φ₀ := Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS (yoneda.obj T₁) xb (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T₁)
  let Φ := (Stacks.CategoryTheory.GrothendieckTopology.Point.ulift.{u + 1} Φ₀)
  let F₁ := Stacks.AlgebraicGeometry.Space.representedOpensToSmallEtale B S hS T₁
  let G₁ := Stacks.AlgebraicGeometry.Space.representedImageOpenFunctor B S hS T₁
  let N := (inverseImageCommRingFunctor (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom f₀).toToposHom).obj
    (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₂)).O
  let M := (sheafCompose (Opens.grothendieckTopology ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₁))
    Stacks.AlgebraicGeometry.SheafOfModules.commRingCatULift.{u, u + 1}).obj N
  let ρ := Stacks.AlgebraicGeometry.Space.representedImageRestrictionToInverseImage B S hS T₁ M
  let OY := (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS ⟨yoneda.obj T₂, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T₂⟩).O
  let Pf := (inverseImageCommRingFunctor (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).toToposHom).obj OY
  let Rt := (Stacks.AlgebraicGeometry.SheafOfModules.sheafULift.{u, u + 1, u}
    (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T₁))).obj Pf
  let unitZ := (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiInverseImageAdjunction f₀).homEquiv
    (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₂)).O N (𝟙 N)
  let W := f₀ ⁻¹ᵁ V
  let Nx := Stacks.AlgebraicGeometry.Space.chartOpenNeighborhood B S hS (Stacks.AlgebraicGeometry.Space.yonedaIdentityNeighborhood T₁ xb) W hy
  let U := F₁.obj W
  let s : Φ₀.fiber.obj U := ⟨Nx.point, Nx.point_comp⟩
  let res : G₁.obj U ⟶ W := (Stacks.AlgebraicGeometry.Space.representedImageOpenAdjunction B S hS T₁).counit.app W
  let c' := N.obj.map res.op (unitZ.hom.app (op V) b)
  let z₀ := Stacks.AlgebraicGeometry.Space.representedBaseMapSourceGerm B S hS h xb V hy b
  let e := Stacks.AlgebraicGeometry.Space.smallEtaleInverseImageStructureSheafULiftStalkEquiv B S hS f hf xb
  -- the image of the germ
  let g := Stacks.AlgebraicGeometry.Space.representedBaseMap B S hS h
  let η := (Stacks.AlgebraicGeometry.Space.representedImageOpenAdjunction B S hS T₁).unit.app U
  let FY := Stacks.AlgebraicGeometry.Space.representedOpensToSmallEtale B S hS T₂
  let k := (Stacks.AlgebraicGeometry.Space.representedOpensBaseChangeIso B S hS h).hom.app V
  let t := (Scheme.Opens.topIso V).inv b
  let adjF := Stacks.AlgebraicGeometry.Space.smallBaseChangeInverseImageAdjunction B S hS f hf
  let w := (adjF.homEquiv OY Pf (𝟙 _)).hom.app (op (FY.obj V)) t
  have l1 : (Φ.presheafFiber (A := CommRingCat.{u + 1})).map g.hom z₀ =
      Φ.toPresheafFiber U (ULift.up s) Rt.obj ((ρ ≫ g.hom).app (op U) (ULift.up c')) :=
    (ConcreteCategory.congr_hom
      ((Φ.presheafFiber (A := CommRingCat.{u + 1})).map_comp ρ g.hom).symm _).trans
      (Φ.toPresheafFiber_naturality_apply (ρ ≫ g.hom) U (ULift.up s) (ULift.up c'))
  have l12 := l1.trans (congrArg (Φ.toPresheafFiber U (ULift.up s) Rt.obj)
    (Stacks.AlgebraicGeometry.Space.representedImageRestrictionToInverseImage_comp_baseMap_app_apply B S hS h U c'))
  have l3 : (Stacks.AlgebraicGeometry.Space.representedBaseMapU B S hS h).hom.app (op (G₁.obj U)) c' =
      Pf.obj.map (F₁.map res).op
        ((Stacks.AlgebraicGeometry.Space.representedBaseMapU B S hS h).hom.app (op W) (unitZ.hom.app (op V) b)) :=
    NatTrans.naturality_apply (Stacks.AlgebraicGeometry.Space.representedBaseMapU B S hS h).hom res.op _
  have l4 := Stacks.AlgebraicGeometry.Space.representedBaseMapU_hom_app_unit B S hS h V b
  have l5 := Stacks.AlgebraicGeometry.Space.representedBaseSharp_hom_app_apply B S hS h V b
  have l5' : ((((commRingImageAdjunction.{u, u, u, u + 1, u, u + 1}
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).toToposHom).homEquiv OY Pf (𝟙 _)) ≫
          (Stacks.AlgebraicGeometry.Space.chartComparisonCommRing B S hS f hf).hom.app Pf).hom.app (op (FY.obj V))) t = w :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg InducedCategory.Hom.hom
      (Adjunction.homEquiv_ofNatIsoRight_apply (commRingImageAdjunction.{u, u, u, u + 1, u, u + 1}
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).toToposHom) (Stacks.AlgebraicGeometry.Space.chartComparisonCommRing B S hS f hf)
        (𝟙 ((inverseImageCommRingFunctor (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).toToposHom).obj
          OY))).symm) (op (FY.obj V))) t
  let t₁ := Φ.fiber.map η (ULift.up s)
  let t₂ := Φ.fiber.map (F₁.map res) t₁
  let pX : Stacks.AlgebraicGeometry.Space.GeometricFiber B S hS (yoneda.obj T₁) xb
      ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj (FY.obj V)) := (Φ.fiber.map k t₂).down
  have hv : ULift.up ((Stacks.AlgebraicGeometry.Space.representedBaseMapU B S hS h).hom.app (op (G₁.obj U)) c') =
      Rt.obj.map (F₁.map res).op (Rt.obj.map k.op (ULift.up.{u + 1} w)) :=
    (congrArg ULift.up (l3.trans (congrArg _ (l4.trans (l5.trans (congrArg _ l5')))))).trans rfl
  refine (congrArg e l12).trans ?_
  refine (congrArg e (Φ.toPresheafFiber_w_apply η (ULift.up s) Rt.obj _)).trans ?_
  refine (congrArg (fun v => e (Φ.toPresheafFiber _ t₁ Rt.obj v)) hv).trans ?_
  refine (congrArg e (Φ.toPresheafFiber_w_apply (F₁.map res) t₁ Rt.obj _)).trans ?_
  refine (congrArg e (Φ.toPresheafFiber_w_apply k t₂ Rt.obj _)).trans ?_
  refine (Stacks.AlgebraicGeometry.Space.smallEtaleInverseImageStructureSheafULiftStalkEquiv_germ B S hS f hf xb (FY.obj V) pX
    t).trans ?_
  exact Stacks.AlgebraicGeometry.Space.chartLocalRingToEtaleLocalRing_germ_representedOpens B S hS T₂ yb V hy b
    ((Stacks.AlgebraicGeometry.Space.smallBaseChangeFiberMap B S hS f hf xb).app (FY.obj V) pX)

/-- **The stalk of the base map of the square of Remark 08GH at a geometric point is a strict
henselization (Stacks 05V1, 04K2, 04KF).**  At the universe lift of the point of the small étale
site attached to a geometric point `x̄` of `X = yoneda.obj T₁`, with image `ȳ = f(x̄)` lying
over the point `y = f₀(x)` of `Y₀`, the stalk of the canonical map
`AlgebraicGeometry.Space.representedBaseMap : ε⁻¹f₀⁻¹𝒪_{Y₀} ⟶ f_small⁻¹𝒪_Y` is, up to ring
isomorphisms of source and target, the canonical map `𝒪_{Y₀, y} → 𝒪_{Y, ȳ}` of Stacks 05VP
(lifted to the universe `u + 1`), which is a strict henselization by Stacks 04KF. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedBaseMap_stalk_isHenselization :
    ∃ (A₀ A : Type (u + 1)) (_ : CommRing A₀) (_ : CommRing A) (_ : IsLocalRing A₀)
      (_ : IsLocalRing A) (_ : Algebra A₀ A) (L : Type (u + 1)) (_ : Field L)
      (_ : Algebra (IsLocalRing.ResidueField A₀) L) (_ : Stacks.IsLocalRing.IsHenselization A₀ L A)
      (e₀ : (((Stacks.CategoryTheory.GrothendieckTopology.Point.ulift.{u + 1} (Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS (yoneda.obj T₁) xb
          (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T₁)))).presheafFiber
            (A := CommRingCat.{u + 1})).obj
          ((Stacks.AlgebraicGeometry.Space.representedToZariskiRingedToposHom B S hS T₁).toToposHom.inverseImageRing.obj
            ((sheafCompose (Opens.grothendieckTopology ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₁))
              Stacks.AlgebraicGeometry.SheafOfModules.commRingCatULift.{u, u + 1}).obj
              ((inverseImageCommRingFunctor (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom
                ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h)).toToposHom).obj
                (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₂)).O))).obj ≃+* A₀)
      (e : (((Stacks.CategoryTheory.GrothendieckTopology.Point.ulift.{u + 1} (Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS (yoneda.obj T₁) xb
          (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T₁)))).presheafFiber
            (A := CommRingCat.{u + 1})).obj
          ((Stacks.AlgebraicGeometry.SheafOfModules.sheafULift.{u, u + 1, u}
            (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T₁))).obj
            ((Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS
              (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h)).toToposHom.inverseImageRing.obj
              (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS
                ⟨yoneda.obj T₂, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T₂⟩).O)).obj ≃+* A),
      ∀ y, e ((((Stacks.CategoryTheory.GrothendieckTopology.Point.ulift.{u + 1} (Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS (yoneda.obj T₁) xb
          (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T₁)))).presheafFiber
            (A := CommRingCat.{u + 1})).map (Stacks.AlgebraicGeometry.Space.representedBaseMap B S hS h).hom y) =
        algebraMap A₀ A (e₀ y) := by
  let f := Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h
  let hf := Stacks.AlgebraicGeometry.Space.relativelyRepresentable_yoneda_map B S hS h
  let yb := Stacks.AlgebraicGeometry.Space.geometricPointMap f.hom xb
  let e₀ := Stacks.AlgebraicGeometry.Space.representedBaseMapSourceStalkEquiv B S hS h xb
  let e := Stacks.AlgebraicGeometry.Space.smallEtaleInverseImageStructureSheafULiftStalkEquiv B S hS f hf xb
  have key : ∀ z, e ((((Stacks.CategoryTheory.GrothendieckTopology.Point.ulift.{u + 1} (Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS (yoneda.obj T₁) xb
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T₁)))).presheafFiber
        (A := CommRingCat.{u + 1})).map (Stacks.AlgebraicGeometry.Space.representedBaseMap B S hS h).hom z) =
      Stacks.AlgebraicGeometry.Space.chartLocalRingToEtaleLocalRing B S hS (yoneda.obj T₂) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T₂)
        (Stacks.AlgebraicGeometry.Space.yonedaIdentityNeighborhood T₂ yb) (e₀ z).down := by
    intro z
    choose V hy b hb using TopCat.Presheaf.exists_germ_eq
      (X := ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₂).toTopCat)
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₂).presheaf (e₀ z).down
    have hz : e₀ z = ULift.up (TopCat.Presheaf.germ
        (X := ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₂).toTopCat)
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₂).presheaf V _ hy b) := ULift.ext hb.symm
    have hz' : z = Stacks.AlgebraicGeometry.Space.representedBaseMapSourceGerm B S hS h xb V hy b :=
      (e₀.symm_apply_apply z).symm.trans (e₀.symm_apply_eq.mpr
        (hz.trans (Stacks.AlgebraicGeometry.Space.representedBaseMapSourceStalkEquiv_germ B S hS h xb V hy b).symm))
    refine (congrArg (fun z' => e ((((Stacks.CategoryTheory.GrothendieckTopology.Point.ulift.{u + 1} (Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS (yoneda.obj T₁) xb
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T₁)))).presheafFiber
        (A := CommRingCat.{u + 1})).map (Stacks.AlgebraicGeometry.Space.representedBaseMap B S hS h).hom z')) hz').trans ?_
    exact (Stacks.AlgebraicGeometry.Space.representedBaseMap_stalk_germ B S hS h xb V hy b).trans
      (congrArg (fun w => Stacks.AlgebraicGeometry.Space.chartLocalRingToEtaleLocalRing B S hS (yoneda.obj T₂)
        (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T₂) (Stacks.AlgebraicGeometry.Space.yonedaIdentityNeighborhood T₂ yb) (ULift.down w))
        hz.symm)
  exact Stacks.AlgebraicGeometry.Space.exists_isHenselization_of_chartLocalRingToEtaleLocalRing B S hS T₂ yb e₀ e _ key

omit xb in
/-- **The stalks of the base map along the geometric points are strict henselizations.**  At
every point of the conservative family of universe lifts of the points of the small étale site
attached to the geometric points of `yoneda.obj T₁`, the stalk of
`AlgebraicGeometry.Space.representedBaseMap` is a henselization of the local ring of its source,
up to ring isomorphisms of source and target: this is
`AlgebraicGeometry.Space.representedBaseMap_stalk_isHenselization` at each geometric point. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedBaseMap_stalk_isHenselization_of_mem
    (Φ : (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T₁)).Point.{u + 1})
    (hΦ : ObjectProperty.ofObj (fun x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS (yoneda.obj T₁) =>
      (Stacks.CategoryTheory.GrothendieckTopology.Point.ulift.{u + 1} (Stacks.AlgebraicGeometry.Space.etaleSitePoint B S hS (yoneda.obj T₁) x
        (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T₁)))) Φ) :
    ∃ (A₀ A : Type (u + 1)) (_ : CommRing A₀) (_ : CommRing A) (_ : IsLocalRing A₀)
      (_ : IsLocalRing A) (_ : Algebra A₀ A) (L : Type (u + 1)) (_ : Field L)
      (_ : Algebra (IsLocalRing.ResidueField A₀) L) (_ : Stacks.IsLocalRing.IsHenselization A₀ L A)
      (e₀ : (Φ.presheafFiber (A := CommRingCat.{u + 1})).obj
          ((Stacks.AlgebraicGeometry.Space.representedToZariskiRingedToposHom B S hS T₁).toToposHom.inverseImageRing.obj
            ((sheafCompose (Opens.grothendieckTopology ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₁))
              Stacks.AlgebraicGeometry.SheafOfModules.commRingCatULift.{u, u + 1}).obj
              ((inverseImageCommRingFunctor (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom
                ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h)).toToposHom).obj
                (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₂)).O))).obj ≃+* A₀)
      (e : (Φ.presheafFiber (A := CommRingCat.{u + 1})).obj
          ((Stacks.AlgebraicGeometry.SheafOfModules.sheafULift.{u, u + 1, u}
            (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T₁))).obj
            ((Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS
              (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h)).toToposHom.inverseImageRing.obj
              (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS
                ⟨yoneda.obj T₂, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T₂⟩).O)).obj ≃+* A),
      ∀ y, e ((Φ.presheafFiber (A := CommRingCat.{u + 1})).map
          (Stacks.AlgebraicGeometry.Space.representedBaseMap B S hS h).hom y) = algebraMap A₀ A (e₀ y) := by
  obtain ⟨xb⟩ := hΦ
  exact Stacks.AlgebraicGeometry.Space.representedBaseMap_stalk_isHenselization B S hS h xb

end Square

end AlgebraicGeometry.Space
