module

public import StacksFrontier.AlgebraicGeometry.Spaces.GeometricStalkCohomologyMapAffinePoint
public import StacksFrontier.AlgebraicGeometry.Spaces.GeometricStalkCohomologyMapIso
public import StacksFrontier.AlgebraicGeometry.BaseChange.TorIndependence.RingCohomologyMapSecondSquare
public import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedAffineBaseChangeCompCriterion
public import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedAffineFlatBaseChange
public import StacksFrontier.AlgebraicGeometry.Spaces.GeometricStalkAffineFlatness
public import StacksFrontier.Homology.KFlat.Resolution

/-!
# Conditions (1) and (2) of Stacks 0DKG on a cartesian square of affine schemes

For a cartesian square of affine objects of the big fppf site, `K ∈ D_QCoh(𝒪_U)`,
`K' ∈ D_QCoh(𝒪_{U'})` and `φ : L(g')^*K ⟶ K'`, the map of Equation 0DKF is invertible at every
geometric point of `U'` in every degree if and only if the composite
`RΓ(U, K) ⊗ᴸ_{𝒪(V)} 𝒪(V') ⟶ RΓ(U', K')` of Stacks 065Z with the map induced by `φ` is an
isomorphism. The proof reads the map of Equation 0DKF as the ring-level map of Stacks 0DJ7 of the
square of geometric stalks and applies Stacks 0DJ8 to the covering family of these squares.
-/

attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

/- Instances that come into scope here only through the base versions of imported modules,
and that would change the elaboration below (universe joins, the small model of `D(R)`). -/
attribute [-instance] Stacks.SheafOfModules.hasBinBiprod

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits

namespace Stacks.Generic

/-- The input of Equation 0DKF built from an affine base change isomorphism, against an
isomorphism of the source and the counits. -/
theorem map_comp_eq_of_spec {C₀ C₁ D₁ D₂ : Type*} [Category* C₀] [Category* C₁] [Category* D₁]
    [Category* D₂] {L : D₁ ⥤ D₂} {Φ : C₀ ⥤ D₁} {Φ' : C₁ ⥤ D₂} {Dρ : C₀ ⥤ C₁}
    (β : Φ ⋙ L ⟶ Dρ ⋙ Φ') {X Y : C₀} (ι : X ⟶ Y) {K : D₁} {K' : D₂} (ε : Φ.obj Y ⟶ K)
    {Z : C₁} (φs : Dρ.obj Y ⟶ Z) (ε' : Φ'.obj Z ⟶ K') (φ : L.obj K ⟶ K')
    (spec : L.map ε ≫ φ = β.app Y ≫ Φ'.map φs ≫ ε') :
    L.map (Φ.map ι ≫ ε) ≫ φ = (β.app X ≫ Φ'.map (Dρ.map ι ≫ φs)) ≫ ε' := by
  have hn := β.naturality ι
  simp only [Functor.comp_map] at hn
  rw [L.map_comp, Category.assoc, spec, reassoc_of% hn, Φ'.map_comp]
  simp only [Category.assoc]

/-- Invertibility of a component of a natural transformation followed by the image of a morphism
is invariant under an isomorphism of the source. -/
theorem isIso_app_comp_map_comp_iff {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {F : C ⥤ E} {G : C ⥤ D} {H : D ⥤ E} (τ : F ⟶ G ⋙ H) {X Y : C} (ι : X ≅ Y) {Z : D}
    (φ : G.obj Y ⟶ Z) :
    IsIso (τ.app X ≫ H.map (G.map ι.hom ≫ φ)) ↔ IsIso (τ.app Y ≫ H.map φ) := by
  have hn := τ.naturality ι.hom
  simp only [Functor.comp_map] at hn
  rw [H.map_comp, ← reassoc_of% hn]
  exact isIso_comp_left_iff _ _


end Stacks.Generic

namespace RingTheory.TorIndependence

/-- For a cocartesian square of rings, `A ⊗_R R' ⟶ A'` is bijective. -/
theorem _root_.Stacks.RingTheory.TorIndependence.bijective_baseChangeTensorRingMap_of_isPushout {R A R' A' : Type u} [CommRing R]
    [CommRing A] [CommRing R'] [CommRing A'] [Algebra R A] [Algebra R R'] [Algebra R A']
    [Algebra A A'] [Algebra R' A'] [IsScalarTower R A A'] [IsScalarTower R R' A']
    [Algebra.IsPushout R A R' A'] :
    Function.Bijective (Stacks.RingTheory.TorIndependence.baseChangeTensorRingMap (R := R) (A := A) (R' := R') (A' := A')) := by
  have h : ∀ z, Stacks.RingTheory.TorIndependence.baseChangeTensorRingMap (R := R) (A := A) (R' := R') (A' := A') z =
      Algebra.IsPushout.equiv R A R' A' z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a r =>
      rw [Stacks.RingTheory.TorIndependence.baseChangeTensorRingMap_tmul, Algebra.IsPushout.equiv_tmul]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hf : (Stacks.RingTheory.TorIndependence.baseChangeTensorRingMap (R := R) (A := A) (R' := R') (A' := A') : _ → _) =
      Algebra.IsPushout.equiv R A R' A' := funext h
  rw [hf]
  exact (Algebra.IsPushout.equiv R A R' A').bijective

end RingTheory.TorIndependence

namespace AlgebraicGeometry.Space

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The geometric stalk ring map of an affine representable, transported along an equality of
geometric points. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedAffineStalkRingHom_eqToHom {U : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
    {p q : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS (yoneda.obj U)}
    [IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U)] (h : p = q)
    (a : Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U, ⊤)) :
    (eqToHom (congrArg (fun z => Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS
        (X := ⟨yoneda.obj U, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U⟩) z) h)).hom
        (Stacks.AlgebraicGeometry.Space.representedAffineGlobalStalkRingHom B S hS U p a) =
      Stacks.AlgebraicGeometry.Space.representedAffineGlobalStalkRingHom B S hS U q a := by
  subst h
  rfl

/-- **Stacks 08HV for affine representables, global against stalk**, at a geometric point
equal to the image of `ȳ'`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.flat_baseChangeTensorRingMap_representedAffineStalk_of_eq {V V' : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
    [IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V)]
    [IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V')] (g : V' ⟶ V)
    (y : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS (yoneda.obj V')) (p : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS (yoneda.obj V))
    (hp : p = Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g).hom y) :
    letI : Algebra Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V, ⊤)
        (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS (X := ⟨yoneda.obj V, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS V⟩) p) :=
      (Stacks.AlgebraicGeometry.Space.representedAffineGlobalStalkRingHom B S hS V p).toAlgebra
    letI : Algebra Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V, ⊤)
        Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V', ⊤) :=
      (Stacks.AlgebraicGeometry.Space.representedAffineCommRingCatHom B S hS g).hom.toAlgebra
    letI : Algebra Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V', ⊤)
        (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS (X := ⟨yoneda.obj V', Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS V'⟩) y) :=
      (Stacks.AlgebraicGeometry.Space.representedAffineGlobalStalkRingHom B S hS V' y).toAlgebra
    letI : Algebra
        (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS (X := ⟨yoneda.obj V, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS V⟩) p)
        (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS (X := ⟨yoneda.obj V', Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS V'⟩) y) :=
      (eqToHom (congrArg (fun z => Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS
        (X := ⟨yoneda.obj V, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS V⟩) z) hp) ≫
        Stacks.AlgebraicGeometry.Space.stalkStructureMap B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) y).hom.toAlgebra
    letI : Algebra Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V, ⊤)
        (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS (X := ⟨yoneda.obj V', Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS V'⟩) y) :=
      ((Stacks.AlgebraicGeometry.Space.representedAffineGlobalStalkRingHom B S hS V' y).comp
        (Stacks.AlgebraicGeometry.Space.representedAffineCommRingCatHom B S hS g).hom).toAlgebra
    letI : IsScalarTower Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V, ⊤)
        Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V', ⊤)
        (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS (X := ⟨yoneda.obj V', Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS V'⟩) y) :=
      IsScalarTower.of_algebraMap_eq' rfl
    letI : IsScalarTower Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V, ⊤)
        (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS (X := ⟨yoneda.obj V, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS V⟩) p)
        (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS (X := ⟨yoneda.obj V', Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS V'⟩) y) :=
      IsScalarTower.of_algebraMap_eq' (RingHom.ext fun a => by
        change _ = (Stacks.AlgebraicGeometry.Space.stalkStructureMap B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) y).hom
          ((eqToHom (congrArg (fun z => Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS
            (X := ⟨yoneda.obj V, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS V⟩) z) hp)).hom
              (Stacks.AlgebraicGeometry.Space.representedAffineGlobalStalkRingHom B S hS V p a))
        rw [Stacks.AlgebraicGeometry.Space.representedAffineStalkRingHom_eqToHom B S hS hp a,
          Stacks.AlgebraicGeometry.Space.stalkStructureMap_representedAffineStalkRingHom B S hS g y a]
        rfl)
    RingHom.Flat (Stacks.RingTheory.TorIndependence.baseChangeTensorRingMap
      (R := Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V, ⊤))
      (A := Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS (X := ⟨yoneda.obj V, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS V⟩) p)
      (R' := Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V', ⊤))
      (A' := Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS
        (X := ⟨yoneda.obj V', Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS V'⟩) y)) := by
  subst hp
  exact Stacks.AlgebraicGeometry.Space.flat_baseChangeTensorRingMap_representedAffineStalk B S hS g y

/-- The base stalk map of the square of affine representables against the geometric stalk ring
maps. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.geometricBaseStalkMap_representedAffineStalkRingHom {U V V' U' : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
    [IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U)]
    [IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U')]
    [IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V)]
    [IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V')]
    (f₀ : U ⟶ V) (g₀ : V' ⟶ V) (f₀' : U' ⟶ V') (g₀' : U' ⟶ U) (w₀ : g₀' ≫ f₀ = f₀' ≫ g₀)
    (x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS (yoneda.obj U')) (a : Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V, ⊤)) :
    (Stacks.AlgebraicGeometry.Space.geometricBaseStalkMap B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀) (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀)
        (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀') (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀')
        (Stacks.AlgebraicGeometry.Space.representedSpaceMap_square B S hS f₀ g₀ f₀' g₀' w₀) x).hom
        (Stacks.AlgebraicGeometry.Space.representedAffineGlobalStalkRingHom B S hS V
          (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀).hom
            (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀').hom x)) a) =
      Stacks.AlgebraicGeometry.Space.representedAffineGlobalStalkRingHom B S hS V'
          (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀').hom x)
        ((Stacks.AlgebraicGeometry.Space.representedAffineCommRingCatHom B S hS g₀).hom a) := by
  change (Stacks.AlgebraicGeometry.Space.stalkStructureMap B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀)
    (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀').hom x)).hom
      ((eqToHom (congrArg (fun z => Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS
        (X := ⟨yoneda.obj V, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS V⟩) z)
        (Stacks.AlgebraicGeometry.Space.geometricPointMap_square B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀)
          (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀) (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀')
          (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀') (Stacks.AlgebraicGeometry.Space.representedSpaceMap_square B S hS f₀ g₀ f₀' g₀' w₀)
          x))).hom (Stacks.AlgebraicGeometry.Space.representedAffineGlobalStalkRingHom B S hS V _ a)) = _
  rw [Stacks.AlgebraicGeometry.Space.representedAffineStalkRingHom_eqToHom B S hS (Stacks.AlgebraicGeometry.Space.geometricPointMap_square B S hS
      (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀) (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀)
      (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀') (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀')
      (Stacks.AlgebraicGeometry.Space.representedSpaceMap_square B S hS f₀ g₀ f₀' g₀' w₀) x) a,
    Stacks.AlgebraicGeometry.Space.stalkStructureMap_representedAffineStalkRingHom B S hS g₀ _ a]

open RingTheory.TorIndependence in
/-- **Conditions (1) and (2) of Stacks 0DKG on a cartesian square of affine schemes.** For
`K ∈ D_QCoh(𝒪_U)`, `K' ∈ D_QCoh(𝒪_{U'})` and any `φ : L(g')^*K ⟶ K'`, the map of Equation 0DKF
is invertible at every geometric point of `U'` in every degree if and only if the composite
`RΓ(U, K) ⊗ᴸ_{𝒪(V)} 𝒪(V') ⟶ RΓ(U', K')` of Stacks 065Z with the map induced by `φ` is an
isomorphism. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.forall_isIso_geometricStalkBaseChangeCohomologyMap_iff_isIso_affineSectionsBaseChangeComp
    {U V V' U' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} [IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U)]
    [IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V)]
    [IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V')]
    [IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U')]
    (f₀ : U ⟶ V) (g₀ : V' ⟶ V) (f₀' : U' ⟶ V') (g₀' : U' ⟶ U) (w₀ : g₀' ≫ f₀ = f₀' ≫ g₀)
    (hpb : IsPullback g₀' f₀' f₀ g₀)
    (K : DerivedCategory (SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.ringedToposStructureRingSheaf B S hS
      ⟨yoneda.obj U, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U⟩)))
    (hK : Stacks.AlgebraicGeometry.Space.QcohDerived B S hS ⟨yoneda.obj U, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U⟩ K)
    (K' : DerivedCategory (SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.ringedToposStructureRingSheaf B S hS
      ⟨yoneda.obj U', Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U'⟩)))
    (hK' : Stacks.AlgebraicGeometry.Space.QcohDerived B S hS ⟨yoneda.obj U', Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U'⟩ K')
    (φ : (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀')).obj K ⟶ K') :
    (∀ (x₁' : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS (yoneda.obj U')) (n : ℤ),
        IsIso (Stacks.AlgebraicGeometry.Space.canonicalGeometricStalkBaseChangeCohomologyMap B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀)
          (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀) (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀')
          (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀') (Stacks.AlgebraicGeometry.Space.representedSpaceMap_square B S hS f₀ g₀ f₀' g₀' w₀)
          x₁' K K' φ n)) ↔
      IsIso (Stacks.AlgebraicGeometry.Space.representedAffineSectionsBaseChangeComp B S hS f₀ g₀ f₀' g₀' w₀ K K' φ) := by
  refine (Stacks.CochainComplex.KFlat.exists_kFlat_representative.{u, u}
    ((Stacks.AlgebraicGeometry.Space.representedAffineDerivedSections B S hS U).obj K)).elim fun M hM => ?_
  refine hM.2.elim fun ι => ?_
  have hε := Stacks.AlgebraicGeometry.Space.isIso_representedAffineDerivedAdjunction_counit_app B S hS U K hK
  have hε' := Stacks.AlgebraicGeometry.Space.isIso_representedAffineDerivedAdjunction_counit_app B S hS U' K' hK'
  have step₁ := fun (x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS (yoneda.obj U')) (n : ℤ) =>
    (Stacks.AlgebraicGeometry.Space.isIso_geometricStalkBaseChangeCohomologyMap_iff_of_iso B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀)
      (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀) (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀')
      (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀') (Stacks.AlgebraicGeometry.Space.representedSpaceMap_square B S hS f₀ g₀ f₀' g₀' w₀) x
      ((Stacks.AlgebraicGeometry.Space.representedAffineToposDerivedBaseChangeIso B S hS g₀').hom.app (DerivedCategory.Q.obj M) ≫
        (Stacks.AlgebraicGeometry.Space.representedAffineToposDerivedAssociated B S hS U').map
          ((Stacks.AlgebraicGeometry.Space.representedAffineDerivedExtension B S hS g₀').functor.map ι.hom ≫
            Stacks.AlgebraicGeometry.Space.representedAffineSectionsBaseChangeMap B S hS g₀' K K' φ)) φ
      ((Stacks.AlgebraicGeometry.Space.representedAffineToposDerivedAssociated B S hS U).mapIso ι ≪≫
        @asIso _ _ _ _ ((Stacks.AlgebraicGeometry.Space.representedAffineDerivedAdjunction B S hS U).counit.app K) hε)
      (@asIso _ _ _ _ ((Stacks.AlgebraicGeometry.Space.representedAffineDerivedAdjunction B S hS U').counit.app K') hε')
      (Stacks.Generic.map_comp_eq_of_spec
        (Stacks.AlgebraicGeometry.Space.representedAffineToposDerivedBaseChangeIso B S hS g₀').hom
        ι.hom ((Stacks.AlgebraicGeometry.Space.representedAffineDerivedAdjunction B S hS U).counit.app K)
        (Stacks.AlgebraicGeometry.Space.representedAffineSectionsBaseChangeMap B S hS g₀' K K' φ)
        ((Stacks.AlgebraicGeometry.Space.representedAffineDerivedAdjunction B S hS U').counit.app K') φ
        (Stacks.AlgebraicGeometry.Space.representedAffineSectionsBaseChangeMap_spec B S hS g₀' K K' φ)) n).symm
  refine (forall_congr' fun x => forall_congr' fun n => (step₁ x n).trans
    (Stacks.AlgebraicGeometry.Space.isIso_geometricStalkBaseChangeCohomologyMap_representedAffine_iff_of_kFlat B S hS f₀ g₀ f₀' g₀'
      w₀ x M hM.1 _ _ n)).trans ?_
  refine forall_comm.trans ?_
  let : Algebra Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V, ⊤)
      Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U, ⊤) :=
    (Stacks.AlgebraicGeometry.Space.representedAffineCommRingCatHom B S hS f₀).hom.toAlgebra
  let : Algebra Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V, ⊤)
      Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V', ⊤) :=
    (Stacks.AlgebraicGeometry.Space.representedAffineCommRingCatHom B S hS g₀).hom.toAlgebra
  let : Algebra Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U, ⊤)
      Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U', ⊤) :=
    (Stacks.AlgebraicGeometry.Space.representedAffineCommRingCatHom B S hS g₀').hom.toAlgebra
  let : Algebra Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V', ⊤)
      Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U', ⊤) :=
    (Stacks.AlgebraicGeometry.Space.representedAffineCommRingCatHom B S hS f₀').hom.toAlgebra
  let : Algebra Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V, ⊤)
      Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U', ⊤) :=
    ((Stacks.AlgebraicGeometry.Space.representedAffineCommRingCatHom B S hS f₀').hom.comp
      (Stacks.AlgebraicGeometry.Space.representedAffineCommRingCatHom B S hS g₀).hom).toAlgebra
  have : IsScalarTower Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V, ⊤)
      Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U, ⊤) Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U', ⊤) :=
    IsScalarTower.of_algebraMap_eq'
      ((Stacks.AlgebraicGeometry.Space.representedAffineRingHom_square B S hS f₀ g₀ f₀' g₀' w₀).trans
        (Stacks.AlgebraicGeometry.Space.representedAffineRingHom_comp B S hS f₀' g₀)).symm
  have : IsScalarTower Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V, ⊤)
      Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V', ⊤) Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U', ⊤) :=
    IsScalarTower.of_algebraMap_eq' rfl
  let : ∀ x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS (yoneda.obj U'), Algebra
      (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS
        (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀).hom
          (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀').hom x)))
      (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀').hom x)) :=
    fun x =>
      (Stacks.AlgebraicGeometry.Space.stalkStructureMap B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀)
          (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀').hom x)).hom.toAlgebra
  let : ∀ x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS (yoneda.obj U'), Algebra
      (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS
        (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀).hom
          (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀').hom x)))
      (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀').hom x)) :=
    fun x =>
      (Stacks.AlgebraicGeometry.Space.geometricBaseStalkMap B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀)
          (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀) (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀')
          (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀')
          (Stacks.AlgebraicGeometry.Space.representedSpaceMap_square B S hS f₀ g₀ f₀' g₀' w₀) x).hom.toAlgebra
  let : ∀ x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS (yoneda.obj U'), Algebra
      (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS
        (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀).hom
          (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀').hom x)))
      (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS (X := ⟨yoneda.obj U', Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U'⟩) x) :=
    fun x =>
      ((Stacks.AlgebraicGeometry.Space.stalkStructureMap B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀') x).hom.comp
          (Stacks.AlgebraicGeometry.Space.stalkStructureMap B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀)
            (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀').hom x)).hom).toAlgebra
  let : ∀ x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS (yoneda.obj U'), Algebra
      (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀').hom x))
      (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS (X := ⟨yoneda.obj U', Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U'⟩) x) :=
    fun x => (Stacks.AlgebraicGeometry.Space.stalkStructureMap B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀') x).hom.toAlgebra
  let : ∀ x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS (yoneda.obj U'), Algebra
      (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀').hom x))
      (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS (X := ⟨yoneda.obj U', Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U'⟩) x) :=
    fun x => (Stacks.AlgebraicGeometry.Space.stalkStructureMap B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀') x).hom.toAlgebra
  have : ∀ x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS (yoneda.obj U'), IsScalarTower
      (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS
        (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀).hom
          (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀').hom x)))
      (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀').hom x))
      (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS (X := ⟨yoneda.obj U', Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U'⟩) x) :=
    fun x => IsScalarTower.of_algebraMap_eq' rfl
  have : ∀ x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS (yoneda.obj U'), IsScalarTower
      (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS
        (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀).hom
          (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀').hom x)))
      (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀').hom x))
      (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS (X := ⟨yoneda.obj U', Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U'⟩) x) :=
    fun x =>
      IsScalarTower.of_algebraMap_eq'
        (Stacks.AlgebraicGeometry.Space.stalkStructureMap_square B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀)
          (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀) (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀')
          (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀') (Stacks.AlgebraicGeometry.Space.representedSpaceMap_square B S hS f₀ g₀ f₀' g₀' w₀)
          x)
  let : ∀ x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS (yoneda.obj U'), Algebra
      Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V, ⊤)
      (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS
        (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀).hom
          (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀').hom x))) := fun x =>
    (Stacks.AlgebraicGeometry.Space.representedAffineGlobalStalkRingHom B S hS V
        (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀).hom
          (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀').hom x))).toAlgebra
  let : ∀ x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS (yoneda.obj U'), Algebra
      Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U, ⊤)
      (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀').hom x)) :=
    fun x =>
      (Stacks.AlgebraicGeometry.Space.representedAffineGlobalStalkRingHom B S hS U
          (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀').hom x)).toAlgebra
  let : ∀ x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS (yoneda.obj U'), Algebra
      Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V', ⊤)
      (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀').hom x)) :=
    fun x =>
      (Stacks.AlgebraicGeometry.Space.representedAffineGlobalStalkRingHom B S hS V'
          (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀').hom x)).toAlgebra
  let : ∀ x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS (yoneda.obj U'), Algebra
      Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U', ⊤)
      (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS (X := ⟨yoneda.obj U', Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U'⟩) x) :=
    fun x => (Stacks.AlgebraicGeometry.Space.representedAffineGlobalStalkRingHom B S hS U' x).toAlgebra
  let : ∀ x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS (yoneda.obj U'), Algebra
      Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V, ⊤)
      (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀').hom x)) :=
    fun x =>
      ((Stacks.AlgebraicGeometry.Space.representedAffineGlobalStalkRingHom B S hS U
            (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀').hom x)).comp
          (Stacks.AlgebraicGeometry.Space.representedAffineCommRingCatHom B S hS f₀).hom).toAlgebra
  have : ∀ x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS (yoneda.obj U'), IsScalarTower
      Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V, ⊤) Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U, ⊤)
      (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀').hom x)) :=
    fun x => IsScalarTower.of_algebraMap_eq' rfl
  have : ∀ x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS (yoneda.obj U'), IsScalarTower
      Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V, ⊤)
      (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS
        (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀).hom
          (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀').hom x)))
      (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀').hom x)) :=
    fun x =>
      IsScalarTower.of_algebraMap_eq' (RingHom.ext fun a =>
        (Stacks.AlgebraicGeometry.Space.stalkStructureMap_representedAffineStalkRingHom B S hS f₀
            (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀').hom x) a).symm)
  let : ∀ x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS (yoneda.obj U'), Algebra
      Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V, ⊤)
      (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀').hom x)) :=
    fun x =>
      ((Stacks.AlgebraicGeometry.Space.representedAffineGlobalStalkRingHom B S hS V'
            (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀').hom x)).comp
          (Stacks.AlgebraicGeometry.Space.representedAffineCommRingCatHom B S hS g₀).hom).toAlgebra
  have : ∀ x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS (yoneda.obj U'), IsScalarTower
      Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V, ⊤) Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V', ⊤)
      (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀').hom x)) :=
    fun x => IsScalarTower.of_algebraMap_eq' rfl
  have : ∀ x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS (yoneda.obj U'), IsScalarTower
      Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V, ⊤)
      (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS
        (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀).hom
          (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀').hom x)))
      (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀').hom x)) :=
    fun x =>
      IsScalarTower.of_algebraMap_eq' (RingHom.ext fun a =>
        (Stacks.AlgebraicGeometry.Space.geometricBaseStalkMap_representedAffineStalkRingHom B S hS f₀ g₀ f₀' g₀' w₀ x a).symm)
  let : ∀ x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS (yoneda.obj U'), Algebra
      Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U, ⊤)
      (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS (X := ⟨yoneda.obj U', Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U'⟩) x) :=
    fun x =>
      ((Stacks.AlgebraicGeometry.Space.representedAffineGlobalStalkRingHom B S hS U' x).comp
          (Stacks.AlgebraicGeometry.Space.representedAffineCommRingCatHom B S hS g₀').hom).toAlgebra
  have : ∀ x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS (yoneda.obj U'), IsScalarTower
      Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U, ⊤) Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U', ⊤)
      (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS (X := ⟨yoneda.obj U', Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U'⟩) x) :=
    fun x => IsScalarTower.of_algebraMap_eq' rfl
  have : ∀ x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS (yoneda.obj U'), IsScalarTower
      Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U, ⊤)
      (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀').hom x))
      (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS (X := ⟨yoneda.obj U', Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U'⟩) x) :=
    fun x =>
      IsScalarTower.of_algebraMap_eq'
        (Stacks.AlgebraicGeometry.Space.representedAffineStalkRingHom_square B S hS g₀' x).symm
  let : ∀ x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS (yoneda.obj U'), Algebra
      Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V', ⊤)
      (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS (X := ⟨yoneda.obj U', Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U'⟩) x) :=
    fun x =>
      ((Stacks.AlgebraicGeometry.Space.representedAffineGlobalStalkRingHom B S hS U' x).comp
          (Stacks.AlgebraicGeometry.Space.representedAffineCommRingCatHom B S hS f₀').hom).toAlgebra
  have : ∀ x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS (yoneda.obj U'), IsScalarTower
      Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V', ⊤) Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U', ⊤)
      (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS (X := ⟨yoneda.obj U', Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U'⟩) x) :=
    fun x => IsScalarTower.of_algebraMap_eq' rfl
  have : ∀ x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS (yoneda.obj U'), IsScalarTower
      Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V', ⊤)
      (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀').hom x))
      (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS (X := ⟨yoneda.obj U', Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U'⟩) x) :=
    fun x =>
      IsScalarTower.of_algebraMap_eq' (RingHom.ext fun a =>
        (Stacks.AlgebraicGeometry.Space.stalkStructureMap_representedAffineStalkRingHom B S hS f₀' x a).symm)
  have : ∀ x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS (yoneda.obj U'), Module.Flat
      Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V, ⊤)
      (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS
        (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀).hom
          (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀').hom x))) := fun x =>
    Stacks.AlgebraicGeometry.Space.flat_representedAffineStalkRingHom B S hS V
      (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀).hom
        (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀').hom x))
  have : ∀ x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS (yoneda.obj U'), Module.Flat
      Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U, ⊤)
      (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀').hom x)) :=
    fun x =>
      Stacks.AlgebraicGeometry.Space.flat_representedAffineStalkRingHom B S hS U
        (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀').hom x)
  have : ∀ x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS (yoneda.obj U'), Module.Flat
      Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U', ⊤)
      (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS (X := ⟨yoneda.obj U', Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U'⟩) x) :=
    fun x => Stacks.AlgebraicGeometry.Space.flat_representedAffineStalkRingHom B S hS U' x
  have : Algebra.IsPushout Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V, ⊤)
      Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U, ⊤) Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V', ⊤)
      Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U', ⊤) :=
    CommRingCat.isPushout_iff_isPushout.1
    (Stacks.AlgebraicGeometry.Space.isPushout_representedAffineRingHom B S hS f₀ g₀ f₀' g₀' hpb)
  refine (forall_congr' fun n => (Stacks.RingTheory.TorIndependence.isIso_ringBaseChangeCohomologyMap_iff_forall_secondSquare
    (R := Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V, ⊤))
    (A := Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U, ⊤))
    (R' := Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V', ⊤))
    (A' := Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U', ⊤))
    (R₁ := fun x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS (yoneda.obj U') =>
      (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS
        (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀).hom
          (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀').hom x)) : Type u))
    (A₁ := fun x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS (yoneda.obj U') =>
      (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀').hom x) :
        Type u))
    (R₁' := fun x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS (yoneda.obj U') =>
      (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀').hom x) :
        Type u))
    (A₁' := fun x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS (yoneda.obj U') =>
      (Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS (X := ⟨yoneda.obj U', Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U'⟩) x :
        Type u))
    (fun x => Stacks.AlgebraicGeometry.Space.flat_baseChangeTensorRingMap_representedAffineStalk_of_eq B S hS g₀
      (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀').hom x)
      (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀).hom
        (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀').hom x))
      (Stacks.AlgebraicGeometry.Space.geometricPointMap_square B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀)
        (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀) (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀')
        (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀') (Stacks.AlgebraicGeometry.Space.representedSpaceMap_square B S hS f₀ g₀ f₀' g₀' w₀) x))
    (fun q => Stacks.AlgebraicGeometry.Space.exists_mem_range_comap_representedAffineStalkRingHom B S hS U' q)
    (DerivedCategory.Q.obj M) _ _ n).symm).trans ?_
  refine (forall_congr' fun n => Stacks.RingTheory.TorIndependence.isIso_ringBaseChangeCohomologyMap_iff
    (Stacks.RingTheory.TorIndependence.bijective_baseChangeTensorRingMap_of_isPushout
      (R := Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V, ⊤))
      (A := Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U, ⊤))
      (R' := Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V', ⊤))
      (A' := Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U', ⊤)))
    _ _ _ n).trans ?_
  refine (Stacks.RingTheory.TorIndependence.isIso_ringHomSquareComparison_comp_iff_forall_cohomology
    (Stacks.AlgebraicGeometry.Space.representedAffineCommRingCatHom B S hS f₀).hom (Stacks.AlgebraicGeometry.Space.representedAffineCommRingCatHom B S hS g₀).hom
    (Stacks.AlgebraicGeometry.Space.representedAffineCommRingCatHom B S hS g₀').hom
    (Stacks.AlgebraicGeometry.Space.representedAffineCommRingCatHom B S hS f₀').hom
    ((Stacks.AlgebraicGeometry.Space.representedAffineRingHom_square B S hS f₀ g₀ f₀' g₀' w₀).trans
      (Stacks.AlgebraicGeometry.Space.representedAffineRingHom_comp B S hS f₀' g₀)) (DerivedCategory.Q.obj M) _ _).symm.trans ?_
  exact Stacks.Generic.isIso_app_comp_map_comp_iff _ ι _


end AlgebraicGeometry.Space

end
