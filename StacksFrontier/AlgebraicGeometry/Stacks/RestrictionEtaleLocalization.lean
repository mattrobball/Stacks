module

public import StacksFrontier.AlgebraicGeometry.Spaces.EtaleModulePullbackRestriction
public import StacksFrontier.AlgebraicGeometry.Stacks.RestrictionRingedSquareCommutes
public import StacksFrontier.AlgebraicGeometry.Stacks.RestrictionToAlgebraicSpaceEtale
public import StacksFrontier.CategoryTheory.Sites.Modules.Localization.InverseImageComparison
public import StacksFrontier.CategoryTheory.Sites.Modules.Localization.RingedToposRelocalizedMorphism

/-!
# The constructions of Stacks 073M are compatible with étale localization

Let `S` be a scheme and let `f : 𝒳 ⥤ 𝒴` be a morphism of categories fibred in groupoids over
`(Sch/S)_{fppf}`, with `𝒳` and `𝒴` representable by algebraic spaces `F` and `G`, such that the
induced morphism of algebraic spaces `f : F ⟶ G` is étale. Write `f_small` for the corresponding
morphism of small étale ringed topoi. Stacks 0GQA asserts that the diagram

```
(Sh(F_étale), 𝒪_F) --f_small--> (Sh(G_étale), 𝒪_G)
       |                              |
      i_F                            i_G
       v                              v
(Sh(𝒳_étale), 𝒪_𝒳) -----f-----> (Sh(𝒴_étale), 𝒪_𝒴)
       |                              |
      π_F                            π_G
       v                              v
(Sh(F_étale), 𝒪_F) --f_small--> (Sh(G_étale), 𝒪_G)
```

of ringed topoi commutes, where `i_F`, `π_F`, `i_G`, `π_G` are the morphisms of ringed topoi of
Stacks 073M and the middle arrow is the morphism of ringed topoi of Stacks 06TW. Both squares
commute, in the sense of Stacks 04IC: their two composites are 2-isomorphic morphisms of ringed
topoi.

## Main definitions

* `AlgebraicGeometry.Space.etaleSquareFibredLeg` and
  `AlgebraicGeometry.Space.etaleSquareSpaceLeg`: the two composites `f ∘ i_F` and
  `i_G ∘ f_small` around the upper square.
* `AlgebraicGeometry.Space.etaleSquareUpperTwoIso`: the upper square commutes as a diagram of
  ringed topoi.
* `AlgebraicGeometry.Space.etaleLocalizationRingedSquares`: **Stacks 0GQA**, both squares of the
  diagram commute as diagrams of ringed topoi.

## Implementation notes

The upper square is proved on inverse images. The inverse image of `i_G ∘ f_small` is
restriction along the functor `G_étale ⥤ 𝒴` of Stacks 073M followed by `f_small⁻¹`, which for an
étale `f` is restriction along postcomposition `F_étale ⥤ G_étale` (Stacks 03LQ, as
`AlgebraicGeometry.Space.smallToposMorphismTypeU_inverseImageIso`); the inverse image of
`f ∘ i_F` is restriction along `F_étale ⥤ 𝒳 ⥤ 𝒴`. The two composite functors of sites are
isomorphic by `AlgebraicGeometry.Space.restrictionFunctorPostcompIso`, so the two inverse images
are isomorphic. The structure maps are matched by
`AlgebraicGeometry.RingedToposHom.TwoIso.ofSquareInverseImage`: every structure map in sight is,
on underlying sheaves of sets, a transport along an equality of sheaves, except the structure map
of `f_small`, which is the comparison of Stacks 03LQ at the structure sheaf (Stacks 03LV); and the
structure sheaf of `𝒴` carries the components of the comparison isomorphism to the identity,
because they are vertical
(`AlgebraicGeometry.Space.isHomLift_restrictionFunctorPostcompIso_hom_app`).

The lower square is Stacks 073N at the induced morphism, which holds without the étaleness
hypothesis: `AlgebraicGeometry.Space.restrictionRingedSquareTwoIso`.

## References

* [Stacks Project, Tag 0GQA](https://stacks.math.columbia.edu/tag/0GQA)
* [Stacks Project, Tag 073M](https://stacks.math.columbia.edu/tag/073M)
* [Stacks Project, Tag 073N](https://stacks.math.columbia.edu/tag/073N)
* [Stacks Project, Tag 03LQ](https://stacks.math.columbia.edu/tag/03LQ)
* [Stacks Project, Tag 04IC](https://stacks.math.columbia.edu/tag/04IC)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace Stacks.Sheaves.ToposPullback

universe ww vv uu vv' uu'

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [J.HasSheafCompose (forget₂ CommRingCat.{ww} RingCat.{ww})]
  [J.HasSheafCompose (forget RingCat.{ww})]
  [K.HasSheafCompose (forget RingCat.{ww})]
  [K.HasSheafCompose (forget₂ CommRingCat.{ww} RingCat.{ww})]
  [J.HasSheafCompose (forget CommRingCat.{ww})] [K.HasSheafCompose (forget CommRingCat.{ww})]
  (G : C ⥤ D) [G.IsContinuous J K] (O : Sheaf K CommRingCat.{ww})

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat)] [J.HasSheafCompose (forget RingCat)]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat)] in
/-- The comparison of the inverse image of a sheaf of commutative rings with its restriction,
followed by a transport along an equality of the restriction with another sheaf, is on
underlying sheaves of sets the transport alone. -/
theorem forget_map_restrictionCommRingIso_hom_comp_eqToHom {O' : Sheaf J CommRingCat.{ww}}
    (h : (G.sheafPushforwardContinuous CommRingCat.{ww} J K).obj O = O') :
    (sheafCompose J (forget CommRingCat.{ww})).map
        ((restrictionCommRingIso J K G O).hom ≫ eqToHom h) =
      eqToHom (congrArg (sheafCompose J (forget CommRingCat.{ww})).obj h) := by
  rw [Functor.map_comp, restrictionCommRingIso_hom_forget, eqToHom_map]
  exact Category.id_comp _

end Stacks.Sheaves.ToposPullback

namespace CategoryTheory.Functor

universe w₁ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {C : Type u₁} [Category.{v₁} C] {C' : Type u₂} [Category.{v₂} C']
  {D : Type u₃} [Category.{v₃} D] {E : Type u₄} [Category.{v₄} E]
  {J : GrothendieckTopology C} {J' : GrothendieckTopology C'} {K : GrothendieckTopology D}
  {L : GrothendieckTopology E}

/-- **A square of restriction functors at sheaves identified by transports.** Let
`ψ : u ⋙ f ≅ v ⋙ u'` be an isomorphism of continuous functors of sites, and let a sheaf of sets
`Q` on `E` and sheaves on `D`, `C` and `C'` be identified with its restrictions by equalities.
If `Q` carries each component of `ψ` to the identity on sections, then the comparison of the two
iterated restrictions of `Q` induced by `ψ` is the composite of the transports. -/
theorem _root_.Stacks.CategoryTheory.Functor.sheafPushforwardContinuousComp'_hom_app_comp_eqToHom
    (u : C ⥤ D) (f : D ⥤ E) (v : C ⥤ C') (u' : C' ⥤ E) [u.IsContinuous J K]
    [f.IsContinuous K L] [v.IsContinuous J J'] [u'.IsContinuous J' L] [(u ⋙ f).IsContinuous J L]
    (ψ : u ⋙ f ≅ v ⋙ u') (Q : Sheaf L (Type w₁)) {P : Sheaf K (Type w₁)}
    {O : Sheaf J (Type w₁)} {O' : Sheaf J' (Type w₁)}
    (e₁ : (f.sheafPushforwardContinuous (Type w₁) K L).obj Q = P)
    (e₂ : (u.sheafPushforwardContinuous (Type w₁) J K).obj P = O)
    (e₃ : (u'.sheafPushforwardContinuous (Type w₁) J' L).obj Q = O')
    (e₄ : (v.sheafPushforwardContinuous (Type w₁) J J').obj O' = O)
    (hψ : ∀ (U : C) (z : Q.obj.obj (Opposite.op (u'.obj (v.obj U)))),
      HEq (Q.obj.map (ψ.hom.app U).op z) z) :
    (sheafPushforwardContinuousComp' ψ.symm (Type w₁) J J' L ≪≫
        (sheafPushforwardContinuousComp u f (Type w₁) J K L).symm).hom.app Q ≫
      (u.sheafPushforwardContinuous (Type w₁) J K).map (eqToHom e₁) ≫ eqToHom e₂ =
    (v.sheafPushforwardContinuous (Type w₁) J J').map (eqToHom e₃) ≫ eqToHom e₄ := by
  subst e₁ e₂ e₃
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  apply TypeCat.homEquiv.injective
  funext z
  refine eq_of_heq ((hψ U.unop z).trans ?_)
  have key : ∀ {P' Q' : Sheaf J (Type w₁)} (h : P' = Q') (x : P'.obj.obj U),
      HEq x ((eqToHom h).hom.app U x) := by
    intro P' Q' h x
    cases h
    rfl
  exact key e₄ z

end CategoryTheory.Functor

namespace AlgebraicGeometry.RingedToposHom

universe v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄ w₀

variable {A : Stacks.AlgebraicGeometry.RingedSite.{u₁, v₁, w₀}} {B : Stacks.AlgebraicGeometry.RingedSite.{u₂, v₂, w₀}}
  {C : Stacks.AlgebraicGeometry.RingedSite.{u₃, v₃, w₀}} {D : Stacks.AlgebraicGeometry.RingedSite.{u₄, v₄, w₀}}
  [A.J.HasSheafCompose (forget RingCat.{w₀})] [B.J.HasSheafCompose (forget RingCat.{w₀})]
  [C.J.HasSheafCompose (forget RingCat.{w₀})] [D.J.HasSheafCompose (forget RingCat.{w₀})]
  [A.J.HasSheafCompose (forget₂ CommRingCat.{w₀} RingCat.{w₀})]
  [B.J.HasSheafCompose (forget₂ CommRingCat.{w₀} RingCat.{w₀})]
  [C.J.HasSheafCompose (forget₂ CommRingCat.{w₀} RingCat.{w₀})]
  [D.J.HasSheafCompose (forget₂ CommRingCat.{w₀} RingCat.{w₀})]

/-- **A square of ringed topoi commutes when its inverse images do, compatibly with the
structure maps.** Consider a square of morphisms of ringed topoi `f ∘ iF` and `iG ∘ fs` from `A`
to `D`, and suppose the inverse image of `fs` is identified, by `ι`, with a functor `R` carrying
the underlying sheaf of `𝒪_B` to that of `𝒪_A`, in such a way that the structure map of `fs`
becomes the identity. Then an isomorphism `γ : iG⁻¹ ∘ R ≅ f⁻¹ ∘ iF⁻¹` which carries the composite
of the structure maps of `iG` (read through `R`) to the composite of those of `f` and `iF` gives a
2-isomorphism of ringed topoi `f ∘ iF ≅ iG ∘ fs`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.RingedToposHom.TwoIso.ofSquareInverseImage (iF : Stacks.AlgebraicGeometry.RingedToposHom A C) (f : Stacks.AlgebraicGeometry.RingedToposHom C D)
    (fs : Stacks.AlgebraicGeometry.RingedToposHom A B) (iG : Stacks.AlgebraicGeometry.RingedToposHom B D) {R : B.Topos ⥤ A.Topos}
    (ι : fs.toToposHom.inverseImage ≅ R) (hR : R.obj (B.forgetRing.obj B.O) = A.forgetRing.obj A.O)
    (hι : A.forgetRing.map fs.fSharpInverseImage =
      ι.hom.app (B.forgetRing.obj B.O) ≫ eqToHom hR)
    (γ : iG.toToposHom.inverseImage ⋙ R ≅ f.toToposHom.inverseImage ⋙ iF.toToposHom.inverseImage)
    (h : γ.hom.app (D.forgetRing.obj D.O) ≫
        iF.toToposHom.inverseImage.map (C.forgetRing.map f.fSharpInverseImage) ≫
          A.forgetRing.map iF.fSharpInverseImage =
      R.map (B.forgetRing.map iG.fSharpInverseImage) ≫ eqToHom hR) :
    Stacks.AlgebraicGeometry.RingedToposHom.TwoIso (f.comp iF) (iG.comp fs) :=
  Stacks.AlgebraicGeometry.RingedToposHom.TwoIso.ofInverseImageIso (Functor.isoWhiskerLeft iG.toToposHom.inverseImage ι ≪≫ γ) <|
    ((congrArg (CategoryStruct.comp _) (Stacks.AlgebraicGeometry.RingedToposHom.comp_fSharpInverseImage_forget f iF)).trans
      (Category.assoc _ _ _)).trans <|
    (congrArg (CategoryStruct.comp (ι.hom.app _)) h).trans <|
    (ι.hom.naturality_assoc (B.forgetRing.map iG.fSharpInverseImage) _).symm.trans <|
    (congrArg (CategoryStruct.comp _) hι.symm).trans (Stacks.AlgebraicGeometry.RingedToposHom.comp_fSharpInverseImage_forget iG fs).symm

end AlgebraicGeometry.RingedToposHom

namespace AlgebraicGeometry.Space

universe u v w v' w'

open Stacks.Sheaves.ToposPullback Stacks.Sheaves.ToposPushforward

attribute [local instance] Stacks.AlgebraicGeometry.hasSheafCompose_forget_ringCat
  Stacks.hasSheafCompose_forget₂_commRingCat

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (F G : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
  {𝒳 : Type v} [Category.{w} 𝒳] {𝒴 : Type v'} [Category.{w'} 𝒴]
  (p : 𝒳 ⥤ Stacks.AlgebraicGeometry.BigFppfOver B S hS) (q : 𝒴 ⥤ Stacks.AlgebraicGeometry.BigFppfOver B S hS)
  (hp : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids p)) (hq : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids q))
  (hF : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S hS F) (hG : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S hS G)
  (eF : Stacks.StacksRepresentableCFG.EquivalenceOver p
    (Stacks.CategoryTheory.presheafOfCategories (F ⋙ typeToCat)).p)
  (eG : Stacks.StacksRepresentableCFG.EquivalenceOver q
    (Stacks.CategoryTheory.presheafOfCategories (G ⋙ typeToCat)).p)
  (f : 𝒳 ⥤ 𝒴) (hf : (Stacks.CategoryTheory.Functor.IsFibredOneMorphism p q f))

section UpperSquare

variable [∀ P : 𝒳ᵒᵖ ⥤ Type u, f.op.HasPointwiseRightKanExtension P]

/-- The composite `f ∘ i_F` around the upper square of Stacks 0GQA: the morphism of ringed topoi
`i_F` of Stacks 073M followed by the morphism of ringed topoi of Stacks 06TW induced by `f`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.etaleSquareFibredLeg :
    Stacks.AlgebraicGeometry.RingedToposHom (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS ⟨F, hF⟩)
      (Stacks.AlgebraicGeometry.FibredSite.associatedRingedTopos B S hS q hq .etale) :=
  Stacks.AlgebraicGeometry.RingedToposHom.comp (X := Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS ⟨F, hF⟩)
    (Y := Stacks.AlgebraicGeometry.FibredSite.associatedRingedTopos B S hS p hp .etale)
    (Z := Stacks.AlgebraicGeometry.FibredSite.associatedRingedTopos B S hS q hq .etale)
    (Stacks.AlgebraicGeometry.FibredSite.ringedToposMorphism B S hS p q hp hq f hf .etale)
    (Stacks.AlgebraicGeometry.Space.restrictionRingedToposHom B S hS F p hp eF hF)

/-- The composite `i_G ∘ f_small` around the upper square of Stacks 0GQA: the morphism of small
étale ringed topoi of the induced morphism of algebraic spaces followed by the morphism of ringed
topoi `i_G` of Stacks 073M. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.etaleSquareSpaceLeg :
    Stacks.AlgebraicGeometry.RingedToposHom (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS ⟨F, hF⟩)
      (Stacks.AlgebraicGeometry.FibredSite.associatedRingedTopos B S hS q hq .etale) :=
  Stacks.AlgebraicGeometry.RingedToposHom.comp (X := Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS ⟨F, hF⟩)
    (Y := Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS ⟨G, hG⟩)
    (Z := Stacks.AlgebraicGeometry.FibredSite.associatedRingedTopos B S hS q hq .etale)
    (Stacks.AlgebraicGeometry.Space.restrictionRingedToposHom B S hS G q hq eG hG)
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS
      (Stacks.AlgebraicGeometry.Space.inducedSpacesHom B S hS (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩) p q eF eG f hf.comp_eq))

/-- The comparison of the inverse images of the upper square of Stacks 0GQA, with the inverse
image of `f_small` replaced by restriction along postcomposition: restriction along
`G_étale ⥤ 𝒴` and then along postcomposition `F_étale ⥤ G_étale` is restriction along
`F_étale ⥤ 𝒳` and then along `f`, through the isomorphism of composite functors
`AlgebraicGeometry.Space.restrictionFunctorPostcompIso`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.etaleSquareInverseImageIso
    (hg : Stacks.AlgebraicGeometry.Space.IsEtale B S hS
      (Stacks.AlgebraicGeometry.Space.inducedSpacesHom B S hS (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩) p q eF eG f hf.comp_eq).hom) :
    (Stacks.AlgebraicGeometry.Space.restrictionRingedToposHom B S hS G q hq eG hG).toToposHom.inverseImage ⋙
        Stacks.AlgebraicGeometry.Space.smallEtaleSetRestriction B S hS
          (Stacks.AlgebraicGeometry.Space.inducedSpacesHom B S hS (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩) p q eF eG f hf.comp_eq) hg ≅
      (Stacks.AlgebraicGeometry.FibredSite.ringedToposMorphism B S hS p q hp hq f hf .etale).toToposHom.inverseImage ⋙
        (Stacks.AlgebraicGeometry.Space.restrictionRingedToposHom B S hS F p hp eF hF).toToposHom.inverseImage := by
  letI := hp.isFibered
  letI := hq.isFibered
  letI := (hf.isContinuous_and_isCocontinuous_inheritedTopology
    ((B.baseTopology .etale).over (B.obj hS))).1
  letI := Stacks.AlgebraicGeometry.Space.restrictionFunctor_isContinuous B S hS F p hp eF
  letI := Stacks.AlgebraicGeometry.Space.restrictionFunctor_isContinuous B S hS G q hq eG
  letI := Functor.isContinuous_comp (Stacks.AlgebraicGeometry.Space.restrictionFunctor B S hS F p eF) f
    (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS F) (Stacks.AlgebraicGeometry.BigFppfOver.associatedTopology B S hS p .etale)
    (Stacks.AlgebraicGeometry.BigFppfOver.associatedTopology B S hS q .etale)
  letI : (Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS _ hg).IsContinuous (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS F)
      (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS G) := Stacks.AlgebraicGeometry.Space.smallEtalePostcomp_isContinuous B S hS _ hg
  exact Functor.sheafPushforwardContinuousComp' (Stacks.AlgebraicGeometry.Space.restrictionFunctorPostcompIso B S hS
        (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩) p q eF eG f hf.comp_eq hg).symm (Type u)
      (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS F) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS G)
      (Stacks.AlgebraicGeometry.BigFppfOver.associatedTopology B S hS q .etale) ≪≫
    (Functor.sheafPushforwardContinuousComp (Stacks.AlgebraicGeometry.Space.restrictionFunctor B S hS F p eF) f (Type u)
      (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS F) (Stacks.AlgebraicGeometry.BigFppfOver.associatedTopology B S hS p .etale)
      (Stacks.AlgebraicGeometry.BigFppfOver.associatedTopology B S hS q .etale)).symm

/-- The inverse-image form of the structure map of `i_F` is the comparison of the inverse image
of the structure sheaf with its restriction, followed by the identification of the restricted
structure sheaf of `𝒳` with that of `F`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.restrictionRingedToposHom_fSharpInverseImage :
    letI := Stacks.AlgebraicGeometry.Space.restrictionFunctor_isContinuous B S hS F p hp eF
    (Stacks.AlgebraicGeometry.Space.restrictionRingedToposHom B S hS F p hp eF hF).fSharpInverseImage =
      (restrictionCommRingIso (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS F)
        (Stacks.AlgebraicGeometry.BigFppfOver.associatedTopology B S hS p .etale)
        (Stacks.AlgebraicGeometry.Space.restrictionFunctor B S hS F p eF)
        (Stacks.AlgebraicGeometry.FibredSite.structureSheaf B S hS p hp .etale)).hom ≫
      eqToHom (Stacks.AlgebraicGeometry.Space.inverseImage_structureSheaf_eq B S hS F p hp eF hF) :=
  Equiv.symm_apply_apply _ _

/-- The inverse-image structure map of `i_F`, on underlying sheaves of sets, is a transport. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.forgetRing_map_restrictionRingedToposHom_fSharpInverseImage :
    letI := Stacks.AlgebraicGeometry.Space.restrictionFunctor_isContinuous B S hS F p hp eF
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS ⟨F, hF⟩).forgetRing.map
        (Stacks.AlgebraicGeometry.Space.restrictionRingedToposHom B S hS F p hp eF hF).fSharpInverseImage =
      eqToHom (congrArg (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS ⟨F, hF⟩).forgetRing.obj
        (Stacks.AlgebraicGeometry.Space.inverseImage_structureSheaf_eq B S hS F p hp eF hF)) :=
  let := Stacks.AlgebraicGeometry.Space.restrictionFunctor_isContinuous B S hS F p hp eF
  (congrArg (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS ⟨F, hF⟩).forgetRing.map
    (Stacks.AlgebraicGeometry.Space.restrictionRingedToposHom_fSharpInverseImage B S hS F p hp hF eF)).trans
    (Stacks.Sheaves.ToposPullback.forget_map_restrictionCommRingIso_hom_comp_eqToHom
      (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS F) (Stacks.AlgebraicGeometry.BigFppfOver.associatedTopology B S hS p .etale)
      (Stacks.AlgebraicGeometry.Space.restrictionFunctor B S hS F p eF) (Stacks.AlgebraicGeometry.FibredSite.structureSheaf B S hS p hp .etale)
      (Stacks.AlgebraicGeometry.Space.inverseImage_structureSheaf_eq B S hS F p hp eF hF))

/-- The inverse-image structure map of the morphism of ringed topoi of a 1-morphism, on
underlying sheaves of sets, is a transport. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.forgetRing_map_ringedToposMorphism_fSharpInverseImage :
    letI := hp.isFibered
    letI := hq.isFibered
    letI := (hf.isContinuous_and_isCocontinuous_inheritedTopology
      ((B.baseTopology .etale).over (B.obj hS))).1
    (Stacks.AlgebraicGeometry.FibredSite.associatedRingedTopos B S hS p hp .etale).forgetRing.map
        (Stacks.AlgebraicGeometry.FibredSite.ringedToposMorphism B S hS p q hp hq f hf .etale).fSharpInverseImage =
      eqToHom (congrArg (Stacks.AlgebraicGeometry.FibredSite.associatedRingedTopos B S hS p hp .etale).forgetRing.obj
        (Stacks.AlgebraicGeometry.FibredSite.inverseImageStructureSheaf_eq B S hS p q hp hq f hf .etale)) :=
  let := hp.isFibered
  let := hq.isFibered
  let := (hf.isContinuous_and_isCocontinuous_inheritedTopology
    ((B.baseTopology .etale).over (B.obj hS))).1
  (congrArg (Stacks.AlgebraicGeometry.FibredSite.associatedRingedTopos B S hS p hp .etale).forgetRing.map
    (Stacks.AlgebraicGeometry.FibredSite.ringedToposMorphism_fSharpInverseImage B S hS p q hp hq f hf .etale)).trans
    (Stacks.Sheaves.ToposPullback.forget_map_restrictionCommRingIso_hom_comp_eqToHom
      (Stacks.AlgebraicGeometry.BigFppfOver.associatedTopology B S hS p .etale)
      (Stacks.AlgebraicGeometry.BigFppfOver.associatedTopology B S hS q .etale) f
      (Stacks.AlgebraicGeometry.FibredSite.structureSheaf B S hS q hq .etale)
      (Stacks.AlgebraicGeometry.FibredSite.inverseImageStructureSheaf_eq B S hS p q hp hq f hf .etale))

omit [∀ (P : 𝒳ᵒᵖ ⥤ Type u), f.op.HasPointwiseRightKanExtension P] in
/-- The structure sheaf of `𝒴` carries each component of the comparison isomorphism of the
étale square to the identity on sections. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.forgetRing_structureSheaf_map_restrictionFunctorPostcompIso_hom_app_heq
    (hg : Stacks.AlgebraicGeometry.Space.IsEtale B S hS
      (Stacks.AlgebraicGeometry.Space.inducedSpacesHom B S hS (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩) p q eF eG f hf.comp_eq).hom)
    (U : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS F)
    (z : ((sheafCompose (Stacks.AlgebraicGeometry.BigFppfOver.associatedTopology B S hS q .etale)
      (forget CommRingCat.{u})).obj (Stacks.AlgebraicGeometry.FibredSite.structureSheaf B S hS q hq .etale)).obj.obj
        (Opposite.op ((Stacks.AlgebraicGeometry.Space.restrictionFunctor B S hS G q eG).obj ((Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS
          (Stacks.AlgebraicGeometry.Space.inducedSpacesHom B S hS (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩) p q eF eG f hf.comp_eq)
            hg).obj U)))) :
    HEq (((sheafCompose (Stacks.AlgebraicGeometry.BigFppfOver.associatedTopology B S hS q .etale)
      (forget CommRingCat.{u})).obj (Stacks.AlgebraicGeometry.FibredSite.structureSheaf B S hS q hq .etale)).obj.map
        ((Stacks.AlgebraicGeometry.Space.restrictionFunctorPostcompIso B S hS (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩) p q eF eG f
          hf.comp_eq hg).hom.app U).op z) z := by
  have := Stacks.AlgebraicGeometry.Space.isHomLift_restrictionFunctorPostcompIso_hom_app B S hS (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩)
    p q eF eG f hf.comp_eq hg U
  have hφ := IsHomLift.fac' q
    (𝟙 (q.obj ((Stacks.AlgebraicGeometry.Space.restrictionFunctor B S hS F p eF ⋙ f).obj U)))
    ((Stacks.AlgebraicGeometry.Space.restrictionFunctorPostcompIso B S hS (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩) p q eF eG f
        hf.comp_eq hg).hom.app U)
  change HEq ((forget CommRingCat).map (Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map
    (q.map ((Stacks.AlgebraicGeometry.Space.restrictionFunctorPostcompIso B S hS (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩) p q eF eG f
        hf.comp_eq hg).hom.app U))).op) z) z
  rw [hφ, Category.id_comp, eqToHom_trans, eqToHom_map, eqToHom_op, eqToHom_map, eqToHom_map]
  have key : ∀ {T T' : Type u} (h : T = T') (x : T),
      HEq (ConcreteCategory.hom (eqToHom h : T ⟶ T') x) x := by
    intro T T' h x
    cases h
    rfl
  exact key _ z

omit [∀ (P : 𝒳ᵒᵖ ⥤ Type u), f.op.HasPointwiseRightKanExtension P] in
/-- Restricting the underlying sheaf of `𝒪_G` along postcomposition gives the underlying sheaf of
`𝒪_F`, on the nose. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.etaleSquare_hR
    (hg : Stacks.AlgebraicGeometry.Space.IsEtale B S hS
      (Stacks.AlgebraicGeometry.Space.inducedSpacesHom B S hS (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩) p q eF eG f hf.comp_eq).hom) :
    (Stacks.AlgebraicGeometry.Space.smallEtaleSetRestriction B S hS
          (Stacks.AlgebraicGeometry.Space.inducedSpacesHom B S hS (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩) p q eF eG f hf.comp_eq) hg).obj
        ((Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS ⟨G, hG⟩).forgetRing.obj
          (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS ⟨G, hG⟩).O) =
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS ⟨F, hF⟩).forgetRing.obj
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS ⟨F, hF⟩).O :=
  rfl

/-- The structure maps of the upper square of Stacks 0GQA, on underlying sheaves of sets, are
matched by the comparison of inverse images. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.etaleSquare_h
    (hg : Stacks.AlgebraicGeometry.Space.IsEtale B S hS
      (Stacks.AlgebraicGeometry.Space.inducedSpacesHom B S hS (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩) p q eF eG f hf.comp_eq).hom) :
    (Stacks.AlgebraicGeometry.Space.etaleSquareInverseImageIso B S hS F G p q hp hq hF hG eF eG f hf hg).hom.app
        ((Stacks.AlgebraicGeometry.FibredSite.associatedRingedTopos B S hS q hq .etale).forgetRing.obj
          (Stacks.AlgebraicGeometry.FibredSite.associatedRingedTopos B S hS q hq .etale).O) ≫
      (Stacks.AlgebraicGeometry.Space.restrictionRingedToposHom B S hS F p hp eF hF).toToposHom.inverseImage.map
        ((Stacks.AlgebraicGeometry.FibredSite.associatedRingedTopos B S hS p hp .etale).forgetRing.map
          (Stacks.AlgebraicGeometry.FibredSite.ringedToposMorphism B S hS p q hp hq f hf .etale).fSharpInverseImage) ≫
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS ⟨F, hF⟩).forgetRing.map
        (Stacks.AlgebraicGeometry.Space.restrictionRingedToposHom B S hS F p hp eF hF).fSharpInverseImage =
    (Stacks.AlgebraicGeometry.Space.smallEtaleSetRestriction B S hS
          (Stacks.AlgebraicGeometry.Space.inducedSpacesHom B S hS (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩) p q eF eG f hf.comp_eq) hg).map
        ((Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS ⟨G, hG⟩).forgetRing.map
          (Stacks.AlgebraicGeometry.Space.restrictionRingedToposHom B S hS G q hq eG hG).fSharpInverseImage) ≫
      eqToHom (Stacks.AlgebraicGeometry.Space.etaleSquare_hR B S hS F G p q hF hG eF eG f hf hg) := by
  rw [Stacks.AlgebraicGeometry.Space.forgetRing_map_restrictionRingedToposHom_fSharpInverseImage,
    Stacks.AlgebraicGeometry.Space.forgetRing_map_restrictionRingedToposHom_fSharpInverseImage,
    Stacks.AlgebraicGeometry.Space.forgetRing_map_ringedToposMorphism_fSharpInverseImage]
  let := hp.isFibered
  let := hq.isFibered
  let := (hf.isContinuous_and_isCocontinuous_inheritedTopology
    ((B.baseTopology .etale).over (B.obj hS))).1
  let := Stacks.AlgebraicGeometry.Space.restrictionFunctor_isContinuous B S hS F p hp eF
  let := Stacks.AlgebraicGeometry.Space.restrictionFunctor_isContinuous B S hS G q hq eG
  let := Functor.isContinuous_comp (Stacks.AlgebraicGeometry.Space.restrictionFunctor B S hS F p eF) f
    (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS F) (Stacks.AlgebraicGeometry.BigFppfOver.associatedTopology B S hS p .etale)
    (Stacks.AlgebraicGeometry.BigFppfOver.associatedTopology B S hS q .etale)
  let : (Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS _ hg).IsContinuous (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS F)
      (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS G) := Stacks.AlgebraicGeometry.Space.smallEtalePostcomp_isContinuous B S hS _ hg
  refine Stacks.CategoryTheory.Functor.sheafPushforwardContinuousComp'_hom_app_comp_eqToHom
    (J := Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS F) (J' := Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS G)
    (K := Stacks.AlgebraicGeometry.BigFppfOver.associatedTopology B S hS p .etale)
    (L := Stacks.AlgebraicGeometry.BigFppfOver.associatedTopology B S hS q .etale)
    (Stacks.AlgebraicGeometry.Space.restrictionFunctor B S hS F p eF) f (Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS _ hg)
    (Stacks.AlgebraicGeometry.Space.restrictionFunctor B S hS G q eG)
    (Stacks.AlgebraicGeometry.Space.restrictionFunctorPostcompIso B S hS (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩) p q eF eG f
      hf.comp_eq hg)
    ((sheafCompose (Stacks.AlgebraicGeometry.BigFppfOver.associatedTopology B S hS q .etale) (forget CommRingCat.{u})).obj
      (Stacks.AlgebraicGeometry.FibredSite.structureSheaf B S hS q hq .etale)) _ _ _ _ ?_
  intro U z
  exact Stacks.AlgebraicGeometry.Space.forgetRing_structureSheaf_map_restrictionFunctorPostcompIso_hom_app_heq B S hS F G p q hq hF
      hG eF eG f hf hg U z

omit [∀ (P : 𝒳ᵒᵖ ⥤ Type u), f.op.HasPointwiseRightKanExtension P] in
/-- The structure map of `f_small`, for an étale `f`, through the identification of its inverse
image with restriction along postcomposition. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.forgetRing_map_smallEtaleRingedToposHom_fSharpInverseImage_eq
    (hg : Stacks.AlgebraicGeometry.Space.IsEtale B S hS
      (Stacks.AlgebraicGeometry.Space.inducedSpacesHom B S hS (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩) p q eF eG f hf.comp_eq).hom) :
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS ⟨F, hF⟩).forgetRing.map
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS (Stacks.AlgebraicGeometry.Space.inducedSpacesHom B S hS (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩)
          p q eF eG f hf.comp_eq)).fSharpInverseImage =
      (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU_inverseImageIso B S hS _ hg).hom.app
          ((Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS ⟨G, hG⟩).forgetRing.obj
            (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS ⟨G, hG⟩).O) ≫
        eqToHom (Stacks.AlgebraicGeometry.Space.etaleSquare_hR B S hS F G p q hF hG eF eG f hf hg) :=
  (Stacks.AlgebraicGeometry.Space.forgetRing_fSharpInverseImage_eq_inverseImageIso B S hS _ hg).trans (Category.comp_id _).symm

/-- **The upper square of Stacks 0GQA commutes.** For an étale induced morphism of algebraic
spaces, the two composites `f ∘ i_F` and `i_G ∘ f_small` are 2-isomorphic morphisms of ringed
topoi. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.etaleSquareUpperTwoIso
    (hg : Stacks.AlgebraicGeometry.Space.IsEtale B S hS
      (Stacks.AlgebraicGeometry.Space.inducedSpacesHom B S hS (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩) p q eF eG f hf.comp_eq).hom) :
    Stacks.AlgebraicGeometry.RingedToposHom.TwoIso (A := Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS ⟨F, hF⟩)
      (B := Stacks.AlgebraicGeometry.FibredSite.associatedRingedTopos B S hS q hq .etale)
      (Stacks.AlgebraicGeometry.Space.etaleSquareFibredLeg B S hS F p q hp hq hF eF f hf)
      (Stacks.AlgebraicGeometry.Space.etaleSquareSpaceLeg B S hS F G p q hq hF hG eF eG f hf) :=
  Stacks.AlgebraicGeometry.RingedToposHom.TwoIso.ofSquareInverseImage
    (Stacks.AlgebraicGeometry.Space.restrictionRingedToposHom B S hS F p hp eF hF)
    (Stacks.AlgebraicGeometry.FibredSite.ringedToposMorphism B S hS p q hp hq f hf .etale)
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS
      (Stacks.AlgebraicGeometry.Space.inducedSpacesHom B S hS (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩) p q eF eG f hf.comp_eq))
    (Stacks.AlgebraicGeometry.Space.restrictionRingedToposHom B S hS G q hq eG hG)
    (Stacks.AlgebraicGeometry.Space.smallToposMorphismTypeU_inverseImageIso B S hS _ hg)
    (Stacks.AlgebraicGeometry.Space.etaleSquare_hR B S hS F G p q hF hG eF eG f hf hg)
    (Stacks.AlgebraicGeometry.Space.forgetRing_map_smallEtaleRingedToposHom_fSharpInverseImage_eq B S hS F G p q hF hG eF eG f
      hf hg)
    (Stacks.AlgebraicGeometry.Space.etaleSquareInverseImageIso B S hS F G p q hp hq hF hG eF eG f hf hg)
    (Stacks.AlgebraicGeometry.Space.etaleSquare_h B S hS F G p q hp hq hF hG eF eG f hf hg)

end UpperSquare

/-- **Stacks 0GQA.** Let `f : 𝒳 ⥤ 𝒴` be a morphism of categories fibred in groupoids over
`(Sch/S)_{fppf}`, with `𝒳` and `𝒴` representable by algebraic spaces `F` and `G` through the
chosen equivalences `eF` and `eG`, such that the induced morphism of algebraic spaces
`f : F ⟶ G` (`AlgebraicGeometry.Space.inducedSpacesHom`) is étale, and let `f_small` be the
corresponding morphism of small étale ringed topoi
(`AlgebraicGeometry.Space.smallEtaleRingedToposHom`). Then the diagram
```
(Sh(F_étale), 𝒪_F) --f_small--> (Sh(G_étale), 𝒪_G)
       |                              |
      i_F                            i_G
       v                              v
(Sh(𝒳_étale), 𝒪_𝒳) -----f-----> (Sh(𝒴_étale), 𝒪_𝒴)
       |                              |
      π_F                            π_G
       v                              v
(Sh(F_étale), 𝒪_F) --f_small--> (Sh(G_étale), 𝒪_G)
```
is a commutative diagram of ringed topoi: the first component is a 2-isomorphism (Stacks 04IC)
`f ∘ i_F ≅ i_G ∘ f_small` of morphisms of ringed topoi, the second a 2-isomorphism
`π_G ∘ f ≅ f_small ∘ π_F`. Here `i_F`, `i_G` are
`AlgebraicGeometry.Space.restrictionRingedToposHom` and `π_F`, `π_G` are
`AlgebraicGeometry.Space.projectionRingedToposHom` (Stacks 073M), and the middle arrow is
`AlgebraicGeometry.FibredSite.ringedToposMorphism` (Stacks 06TW), whose direct image exists by
`AlgebraicGeometry.Space.hasPointwiseRightKanExtension_op_of_equivalenceOver`. -/
@[stacks 0GQA "both squares of the diagram formed by i_F, i_G, pi_F, pi_G, f and f_small commute \
as diagrams of ringed topoi, for an etale induced morphism f : F -> G"]
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.etaleLocalizationRingedSquares
    (hg : Stacks.AlgebraicGeometry.Space.IsEtale B S hS
      (Stacks.AlgebraicGeometry.Space.inducedSpacesHom B S hS (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩) p q eF eG f hf.comp_eq).hom) :
    letI : ∀ P : 𝒳ᵒᵖ ⥤ Type u, f.op.HasPointwiseRightKanExtension P :=
      Stacks.AlgebraicGeometry.Space.hasPointwiseRightKanExtension_op_of_equivalenceOver B S hS F p G q eF eG f
    Stacks.AlgebraicGeometry.RingedToposHom.TwoIso (A := Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS ⟨F, hF⟩)
        (B := Stacks.AlgebraicGeometry.FibredSite.associatedRingedTopos B S hS q hq .etale)
        (Stacks.AlgebraicGeometry.Space.etaleSquareFibredLeg B S hS F p q hp hq hF eF f hf)
        (Stacks.AlgebraicGeometry.Space.etaleSquareSpaceLeg B S hS F G p q hq hF hG eF eG f hf) ×
      Stacks.AlgebraicGeometry.RingedToposHom.TwoIso (A := Stacks.AlgebraicGeometry.FibredSite.associatedRingedTopos B S hS p hp .etale)
        (B := Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS ⟨G, hG⟩)
        (Stacks.AlgebraicGeometry.Space.restrictionSquareFibredLeg B S hS G p q hp hq hG eG f hf)
        (Stacks.AlgebraicGeometry.Space.restrictionSquareSpaceLeg B S hS F G p hp hF hG eF
          (Stacks.AlgebraicGeometry.Space.inducedSpacesHom B S hS (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩) p q eF eG f hf.comp_eq)) :=
  letI : ∀ P : 𝒳ᵒᵖ ⥤ Type u, f.op.HasPointwiseRightKanExtension P :=
    Stacks.AlgebraicGeometry.Space.hasPointwiseRightKanExtension_op_of_equivalenceOver B S hS F p G q eF eG f
  (Stacks.AlgebraicGeometry.Space.etaleSquareUpperTwoIso B S hS F G p q hp hq hF hG eF eG f hf hg,
    Stacks.AlgebraicGeometry.Space.restrictionRingedSquareTwoIso B S hS F G p q hp hq hF hG eF eG f hf)

end AlgebraicGeometry.Space

end
