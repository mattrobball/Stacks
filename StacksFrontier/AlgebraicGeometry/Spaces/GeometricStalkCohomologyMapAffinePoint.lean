module

public import StacksFrontier.AlgebraicGeometry.Spaces.GeometricStalkCohomologyMapAffineDegreewise
public import StacksFrontier.AlgebraicGeometry.Spaces.GeometricStalkCohomologyMapCanonical
public import StacksFrontier.AlgebraicGeometry.BaseChange.TorIndependence.AffinePointwiseRingChange
public import StacksFrontier.AlgebraicGeometry.BaseChange.TorIndependence.RingCohomologyMapIso

/-!
# Equation 0DKF on affine representables, at a geometric point

For a commutative square of affine objects of the big fppf site and a geometric point `x̄'` of the
corner `U'`, the map of Equation 0DKF attached to `Φ(M)` for a K-flat complex `M` of
`Γ(U)`-modules, `Φ(K₀')` and the morphism induced by `φ₀ : M ⊗ᴸ Γ(U') ⟶ K₀'` is identified with
the ring-level map of Stacks 0DJ7 for the square of geometric stalks, through the stalk
isomorphisms of `Φ` and the unit relating the two stalk paths.

## Main results

* `Space.representedAffineChase_heq_smul`: the two sides of the chase differ by the unit of
  `Space.exists_isUnit_representedAffineStalkPath`.
* `Space.isIso_geometricStalkBaseChangeCohomologyMap_representedAffine_iff_of_kFlat`: the map of
  Equation 0DKF at `x̄'` is invertible exactly when the ring-level map of Stacks 0DJ7 for the
  square of geometric stalks is.
-/

attribute [local instance] Stacks.AlgebraicGeometry.Space.additive_representedStalkFunctor
attribute [local instance 10000] Stacks.AlgebraicGeometry.Space.modules_abelian
attribute [local instance]
  Stacks.AlgebraicGeometry.Space.preservesFiniteColimits_representedAffineAssociated
attribute [local instance] Stacks.AlgebraicGeometry.Space.preservesFiniteColimits_representedStalkFunctor
attribute [local instance] Stacks.AlgebraicGeometry.Space.preservesFiniteLimits_representedAffineAssociated
attribute [local instance] Stacks.AlgebraicGeometry.Space.preservesFiniteLimits_representedStalkFunctor
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits

namespace Stacks.Generic

/-- Assembling two chases into an equality up to a scalar. -/
theorem chase_heq_smul {k C D : Type*} [CommRing k] {_ : Category C} {_ : Preadditive C}
    {_ : Linear k C} {_ : Category D} {_ : Preadditive D} {_ : Linear k D} {Q : C ⥤ D}
    [Q.Additive] [Q.Linear k]
    {X₀ X₁ X₂ X₃ Z₁ Z₂ X₀' Z₁' : D} {V₁ V₂ W₁ W₂ : C}
    {L : X₀ ⟶ X₃} {a : X₀ ⟶ X₁} {m : X₁ ⟶ X₂} {t : X₂ ⟶ X₃} {d : X₁ ⟶ Z₁} {b : Z₁ ⟶ Z₂}
    {e : Z₂ ⟶ X₂} {y : X₀ ⟶ Z₁} {pL pR : V₁ ⟶ V₂}
    {R : X₀' ⟶ Q.obj W₂} {y' : X₀' ⟶ Z₁'} {b' : Z₁' ⟶ Q.obj W₁} {cR : W₁ ⟶ W₂} {c : k}
    (hL : L = a ≫ m ≫ t) (hD : m = d ≫ b ≫ e) (hH : a ≫ d = y) (hT : HEq (e ≫ t) (Q.map pL))
    (hR : R = y' ≫ b' ≫ Q.map cR) (hs : pL = c • pR)
    (hy : HEq y y') (hb : HEq b b') (hc : HEq cR pR)
    (hX₀ : X₀ = X₀') (hZ₁ : Z₁ = Z₁') (hZ₂ : Z₂ = Q.obj V₁) (hX₃ : X₃ = Q.obj V₂)
    (hW₁ : W₁ = V₁) (hW₂ : W₂ = V₂) :
    HEq L (c • R) := by
  subst hL hD hR hW₁ hW₂ hZ₂ hX₃ hZ₁ hX₀
  obtain rfl := eq_of_heq hc
  obtain rfl := eq_of_heq hy
  obtain rfl := eq_of_heq hb
  have hT' := eq_of_heq hT
  subst hs
  refine heq_of_eq ?_
  rw [Category.assoc, Category.assoc, hT', ← Category.assoc, hH, Q.map_smul, Linear.comp_smul,
    Linear.comp_smul]

/-- Cancelling an isomorphism from an equality of two chases up to a scalar, after moving a
morphism through a naturality square. -/
theorem cancel_heq_smul {k C₀ D : Type*} [CommRing k] {_ : Category C₀} {_ : Category D}
    {_ : Preadditive D} {_ : Linear k D} (G : C₀ ⥤ D)
    {A A' Y₁ Y₁' Z Z' W R₁ R₂ R₃ R₄ R₅ : D} {P₀ P₁ P₂ : C₀}
    {d : A ⟶ G.obj P₀} {β : P₀ ⟶ P₁} {φ : P₁ ⟶ P₂} {eY : G.obj P₂ ⟶ Z} {q : Z ⟶ W}
    {eY' : G.obj P₂ ⟶ Z'} {eX : G.obj P₁ ⟶ Y₁} {Df : Y₁ ⟶ Z'} {eX₂ : G.obj P₁ ⟶ Y₁'}
    {r₁ : A' ⟶ R₁} {r₂ : R₁ ⟶ R₂} {r₃ : R₂ ⟶ R₃} {r₄ : R₃ ⟶ R₄} {t₁ : R₄ ⟶ R₅} {t₂ : R₅ ⟶ W}
    {c : k}
    (hA : HEq (d ≫ G.map (β ≫ φ) ≫ eY ≫ q) (c • (r₁ ≫ r₂ ≫ r₃ ≫ r₄ ≫ t₁ ≫ t₂)))
    (nat : G.map φ ≫ eY' = eX ≫ Df) (h : HEq eY eY') (hX : HEq eX eX₂) (ht₁ : HEq Df t₁)
    (ht₂ : HEq q t₂) (hT : IsIso (t₁ ≫ t₂))
    (hA' : A = A') (hY₁ : Y₁ = R₄) (hY₁' : Y₁' = R₄) (hZ : Z = R₅) (hZ' : Z' = R₅) :
    HEq (d ≫ G.map β ≫ eX₂) (c • (r₁ ≫ r₂ ≫ r₃ ≫ r₄)) := by
  subst hA' hY₁ hZ' hZ hY₁'
  obtain rfl := eq_of_heq h
  obtain rfl := eq_of_heq hX
  obtain rfl := eq_of_heq ht₁
  obtain rfl := eq_of_heq ht₂
  have h₁ := eq_of_heq hA
  rw [G.map_comp, Category.assoc, reassoc_of% nat] at h₁
  refine heq_of_eq ((cancel_mono (Df ≫ q)).1 ?_)
  rw [Category.assoc, Category.assoc, h₁, Linear.smul_comp]
  simp only [Category.assoc]

/-- The compatibility of a chase up to a scalar with an isomorphism rescaled by its inverse. -/
theorem comp_trans_hom_eq_of_smul {k C₀ D : Type*} [CommRing k] {_ : Category C₀}
    {_ : Category D} {_ : Preadditive D} {_ : Linear k D} (G : C₀ ⥤ D)
    {A Y₁ Y₂ Y₃ Y₄ Z₁ : D} {P₀ P₁ P₂ : C₀}
    {d : A ⟶ G.obj P₀} {β : P₀ ⟶ P₁} {Φφ : P₁ ⟶ P₂} {eX : G.obj P₁ ⟶ Y₄}
    {eY : G.obj P₂ ⟶ Z₁} {eYI : G.obj P₂ ≅ Z₁} {Dφ : Y₄ ⟶ Z₁} {ι : Z₁ ≅ Z₁}
    {r₁ : A ⟶ Y₁} {r₂ : Y₁ ⟶ Y₂} {r₃ : Y₂ ⟶ Y₃} {r₄ : Y₃ ⟶ Y₄} {c c' : k}
    (hB : d ≫ G.map β ≫ eX = c • (r₁ ≫ r₂ ≫ r₃ ≫ r₄)) (nat : G.map Φφ ≫ eY = eX ≫ Dφ)
    (heY : eYI.hom = eY) (hι : ι.hom = c' • 𝟙 Z₁) (hcc : c' * c = 1) :
    (d ≫ G.map (β ≫ Φφ)) ≫ (eYI ≪≫ ι).hom = r₁ ≫ r₂ ≫ r₃ ≫ r₄ ≫ Dφ := by
  rw [Iso.trans_hom, heY, hι, G.map_comp, Category.assoc, Category.assoc, reassoc_of% nat,
    reassoc_of% hB]
  simp only [Linear.comp_smul, Category.comp_id, Linear.smul_comp, smul_smul, hcc, one_smul,
    Category.assoc]


end Stacks.Generic

namespace AlgebraicGeometry.Space

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section Chase

variable {P U : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
  [IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U)] [IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj P)]
  (g₀ : P ⟶ U) (x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS (yoneda.obj P))

/-- **The two sides of the chase of Equation 0DKF differ by the unit of the stalk paths.** On a
complex `M`, the derived pullback-stalk comparison at `Φ_U(M)` followed by the stalk of the affine
base change morphism, read through derived extension of scalars, is `c` times the composite
through the stalk ring maps, for `c` the unit relating the two stalk paths. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedAffineChase_heq_smul
    (c : Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS (X := ⟨yoneda.obj P, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS P⟩) x)
    (hc : ∀ M, (Stacks.AlgebraicGeometry.Space.representedAffineStalkPathLeft B S hS g₀ x).hom.app M =
        c • (Stacks.AlgebraicGeometry.Space.representedAffineStalkPathRight B S hS g₀ x).hom.app M)
    (M : CochainComplex (ModuleCat.{u} Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U, ⊤)) ℤ) :
    HEq ((Stacks.AlgebraicGeometry.Space.derivedPullbackGeometricStalkMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀) x).app
        ((Stacks.AlgebraicGeometry.Space.representedAffineDerivedAssociated B S hS U).obj (DerivedCategory.Q.obj M)) ≫
      (Stacks.AlgebraicGeometry.Space.geometricDerivedStalk B S hS (X := ⟨yoneda.obj P, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS P⟩) x).map
        ((Stacks.AlgebraicGeometry.Space.representedAffineDerivedBaseChangeIso B S hS g₀).hom.app (DerivedCategory.Q.obj M) ≫
          (Stacks.AlgebraicGeometry.Space.representedAffineDerivedAssociated B S hS P).map
            ((Stacks.AlgebraicGeometry.Space.representedAffineDerivedExtension B S hS g₀).comparison.app M)) ≫
      (Stacks.AlgebraicGeometry.Space.representedAffineDerivedStalkIso B S hS P x).hom.app (DerivedCategory.Q.obj
          (((ModuleCat.extendScalars.{u, u, u}
              (Stacks.AlgebraicGeometry.Space.representedAffineCommRingCatHom B S hS g₀).hom).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj M)) ≫
      (Stacks.CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
        (Stacks.AlgebraicGeometry.Space.representedAffineGlobalStalkRingHom B S hS P x)).comparison.app
          (((ModuleCat.extendScalars.{u, u, u}
              (Stacks.AlgebraicGeometry.Space.representedAffineCommRingCatHom B S hS g₀).hom).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj M))
    (c • ((Stacks.AlgebraicGeometry.Space.geometricStalkDerivedExtension (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀) x).functor.map
        ((Stacks.AlgebraicGeometry.Space.representedAffineDerivedStalkIso B S hS U
          (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀).hom x)).hom.app
            (DerivedCategory.Q.obj M)) ≫
      (Stacks.CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalarsComp.{u, u}
        (Stacks.AlgebraicGeometry.Space.representedAffineGlobalStalkRingHom B S hS U
          (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀).hom x))
        (Stacks.AlgebraicGeometry.Space.stalkStructureMap B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀) x).hom).hom.app
          (DerivedCategory.Q.obj M) ≫
      eqToHom (congrArg (fun φ =>
        (Stacks.CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
          φ).functor.obj (DerivedCategory.Q.obj M))
        (Stacks.AlgebraicGeometry.Space.representedAffineStalkRingHom_square B S hS g₀ x)) ≫
      (Stacks.CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalarsComp.{u, u}
        (Stacks.AlgebraicGeometry.Space.representedAffineCommRingCatHom B S hS g₀).hom
        (Stacks.AlgebraicGeometry.Space.representedAffineGlobalStalkRingHom B S hS P x)).inv.app
          (DerivedCategory.Q.obj M) ≫
      (Stacks.CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
        (Stacks.AlgebraicGeometry.Space.representedAffineGlobalStalkRingHom B S hS P x)).functor.map
          ((Stacks.AlgebraicGeometry.Space.representedAffineDerivedExtension B S hS g₀).comparison.app M) ≫
      (Stacks.CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
        (Stacks.AlgebraicGeometry.Space.representedAffineGlobalStalkRingHom B S hS P x)).comparison.app
          (((ModuleCat.extendScalars.{u, u, u}
              (Stacks.AlgebraicGeometry.Space.representedAffineCommRingCatHom B S hS g₀).hom).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj M))) :=
  Stacks.Generic.chase_heq_smul (Q := DerivedCategory.Q) (Stacks.AlgebraicGeometry.Space.chaseL₁ B S hS g₀ x M)
    (Stacks.AlgebraicGeometry.Space.derivedPullbackGeometricStalkComplexMap_app (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀) x
      (((Stacks.AlgebraicGeometry.Space.representedAffineAssociated B S hS U).mapHomologicalComplex (ComplexShape.up ℤ)).obj M))
    (Stacks.AlgebraicGeometry.Space.chaseHead B S hS g₀ x M) (Stacks.AlgebraicGeometry.Space.chaseTail_heq_map_representedAffineStalkPathLeft B S hS g₀ x M)
    (Stacks.AlgebraicGeometry.Space.chaseR B S hS g₀ x M)
    (Stacks.AlgebraicGeometry.Space.representedAffineStalkPath_mapHomologicalComplex_eq_smul B S hS g₀ x c hc M)
    (by exact HEq.rfl) (by heq_congr) (Stacks.AlgebraicGeometry.Space.representedAffineChaseRight_heq B S hS g₀ x M)
    (by exact rfl) (by exact rfl) (by exact rfl) (by exact rfl) (by exact rfl) (by exact rfl)

/-- **The derived pullback-stalk comparison of affine representables at a K-flat complex.**
After the stalk isomorphisms of `Φ_U` and `Φ_P`, the derived pullback-stalk comparison at
`Φ_U(M)` followed by the stalk of the affine base change isomorphism is `c` times the composite of
the composition isomorphisms of derived extension of scalars around the square of stalk rings. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedAffineDerivedStalk_heq_smul
    (c : Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS (X := ⟨yoneda.obj P, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS P⟩) x)
    (hc : ∀ M, (Stacks.AlgebraicGeometry.Space.representedAffineStalkPathLeft B S hS g₀ x).hom.app M =
        c • (Stacks.AlgebraicGeometry.Space.representedAffineStalkPathRight B S hS g₀ x).hom.app M)
    (M : CochainComplex (ModuleCat.{u} Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U, ⊤)) ℤ)
    (hM : Stacks.CochainComplex.KFlat.{u, u} M) :
    HEq ((Stacks.AlgebraicGeometry.Space.derivedPullbackGeometricStalkMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀) x).app
        ((Stacks.AlgebraicGeometry.Space.representedAffineDerivedAssociated B S hS U).obj (DerivedCategory.Q.obj M)) ≫
      (Stacks.AlgebraicGeometry.Space.geometricDerivedStalk B S hS (X := ⟨yoneda.obj P, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS P⟩) x).map
        ((Stacks.AlgebraicGeometry.Space.representedAffineDerivedBaseChangeIso B S hS g₀).hom.app (DerivedCategory.Q.obj M)) ≫
      (Stacks.AlgebraicGeometry.Space.representedAffineDerivedStalkIso B S hS P x).hom.app
        ((Stacks.AlgebraicGeometry.Space.representedAffineDerivedExtension B S hS g₀).functor.obj (DerivedCategory.Q.obj M)))
    (c • ((Stacks.AlgebraicGeometry.Space.geometricStalkDerivedExtension (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀) x).functor.map
        ((Stacks.AlgebraicGeometry.Space.representedAffineDerivedStalkIso B S hS U
          (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀).hom x)).hom.app
            (DerivedCategory.Q.obj M)) ≫
      (Stacks.CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalarsComp.{u, u}
        (Stacks.AlgebraicGeometry.Space.representedAffineGlobalStalkRingHom B S hS U
          (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀).hom x))
        (Stacks.AlgebraicGeometry.Space.stalkStructureMap B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀) x).hom).hom.app
          (DerivedCategory.Q.obj M) ≫
      eqToHom (congrArg (fun φ =>
        (Stacks.CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
          φ).functor.obj (DerivedCategory.Q.obj M))
        (Stacks.AlgebraicGeometry.Space.representedAffineStalkRingHom_square B S hS g₀ x)) ≫
      (Stacks.CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalarsComp.{u, u}
        (Stacks.AlgebraicGeometry.Space.representedAffineCommRingCatHom B S hS g₀).hom
        (Stacks.AlgebraicGeometry.Space.representedAffineGlobalStalkRingHom B S hS P x)).inv.app
          (DerivedCategory.Q.obj M))) := by
  have h₁ := Stacks.AlgebraicGeometry.Space.isIso_totalDerivedExtensionScalars_comparison_of_flat _
    (Stacks.AlgebraicGeometry.Space.flat_representedAffineStalkRingHom B S hS P x)
  have h₂ := (Stacks.AlgebraicGeometry.Space.representedAffineDerivedExtension B S hS g₀).comparison_isIso_of_kFlat M hM
  exact Stacks.Generic.cancel_heq_smul
    (Stacks.AlgebraicGeometry.Space.geometricDerivedStalk B S hS (X := ⟨yoneda.obj P, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS P⟩) x)
    (Stacks.AlgebraicGeometry.Space.representedAffineChase_heq_smul B S hS g₀ x c hc M)
    (Stacks.AlgebraicGeometry.Space.representedAffineDerivedStalkIso_naturality B S hS x
      ((Stacks.AlgebraicGeometry.Space.representedAffineDerivedExtension B S hS g₀).comparison.app M))
    (by heq_congr) (by heq_congr) (by exact HEq.rfl) (by exact HEq.rfl)
    (@IsIso.comp_isIso _ _ _ _ _ _ _ (Functor.map_isIso _ _) (NatIso.isIso_app_of_isIso _ _))
    (by exact rfl) (by exact rfl) (by exact rfl) (by exact rfl) (by exact rfl)


end Chase

open _root_.Stacks.RingTheory.TorIndependence in
/-- **The map of Equation 0DKF on affine representables, at a K-flat complex.** For a commutative
square of affine objects, a K-flat complex `M` of `Γ(U)`-modules, `K₀'` over `Γ(U')` and
`φ₀ : M ⊗ᴸ Γ(U') ⟶ K₀'`, the map of Equation 0DKF at `x̄'` for `Φ(M)`, `Φ(K₀')` and the induced
morphism is invertible exactly when the ring-level map of Stacks 0DJ7 of the square of geometric
stalks at `M ⊗ᴸ 𝒪_{U,x̄}`, `K₀' ⊗ᴸ 𝒪_{U',x̄'}` is. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_geometricStalkBaseChangeCohomologyMap_representedAffine_iff_of_kFlat
    {U V V' U' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} [IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U)]
    [IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V)]
    [IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V')]
    [IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U')]
    (f₀ : U ⟶ V) (g₀ : V' ⟶ V) (f₀' : U' ⟶ V') (g₀' : U' ⟶ U) (w₀ : g₀' ≫ f₀ = f₀' ≫ g₀)
    (x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS (yoneda.obj U'))
    (M : CochainComplex (ModuleCat.{u} Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U, ⊤)) ℤ)
    (hM : Stacks.CochainComplex.KFlat.{u, u} M)
    (K₀' : DerivedCategory (ModuleCat.{u} Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U', ⊤)))
    (φ₀ : (Stacks.AlgebraicGeometry.Space.representedAffineDerivedExtension B S hS g₀').functor.obj (DerivedCategory.Q.obj M) ⟶
      K₀')
    (n : ℤ) :
    let R := Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀).hom
      (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀').hom x))
    let A := Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀').hom x)
    let R' := Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀').hom x)
    let A' :=
      Stacks.AlgebraicGeometry.Space.geometricStalkRing B S hS (X := ⟨yoneda.obj U', Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U'⟩) x
    let a := (Stacks.AlgebraicGeometry.Space.stalkStructureMap B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀)
      (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀').hom x)).hom
    let b := (Stacks.AlgebraicGeometry.Space.geometricBaseStalkMap B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀)
      (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀) (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀')
      (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀') (Stacks.AlgebraicGeometry.Space.representedSpaceMap_square B S hS f₀ g₀ f₀' g₀' w₀) x).hom
    let c := (Stacks.AlgebraicGeometry.Space.stalkStructureMap B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀') x).hom
    let e := (Stacks.AlgebraicGeometry.Space.stalkStructureMap B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀') x).hom
    letI : Algebra R A := a.toAlgebra
    letI : Algebra R R' := b.toAlgebra
    letI : Algebra R A' := (c.comp a).toAlgebra
    letI : Algebra A A' := c.toAlgebra
    letI : Algebra R' A' := e.toAlgebra
    letI : IsScalarTower R A A' := IsScalarTower.of_algebraMap_eq' rfl
    letI : IsScalarTower R R' A' := IsScalarTower.of_algebraMap_eq'
      (Stacks.AlgebraicGeometry.Space.stalkStructureMap_square B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀)
        (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀) (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀')
        (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀') (Stacks.AlgebraicGeometry.Space.representedSpaceMap_square B S hS f₀ g₀ f₀' g₀' w₀) x)
    letI : Algebra Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U, ⊤)
        Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U', ⊤) :=
      (Stacks.AlgebraicGeometry.Space.representedAffineCommRingCatHom B S hS g₀').hom.toAlgebra
    letI : Algebra Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U, ⊤) A :=
      (Stacks.AlgebraicGeometry.Space.representedAffineGlobalStalkRingHom B S hS U
        (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀').hom x)).toAlgebra
    letI : Algebra Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U', ⊤) A' :=
      (Stacks.AlgebraicGeometry.Space.representedAffineGlobalStalkRingHom B S hS U' x).toAlgebra
    letI : Algebra Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U, ⊤) A' :=
      ((Stacks.AlgebraicGeometry.Space.representedAffineGlobalStalkRingHom B S hS U' x).comp
        (Stacks.AlgebraicGeometry.Space.representedAffineCommRingCatHom B S hS g₀').hom).toAlgebra
    letI : IsScalarTower Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U, ⊤) A A' :=
      IsScalarTower.of_algebraMap_eq' (Stacks.AlgebraicGeometry.Space.representedAffineStalkRingHom_square B S hS g₀' x).symm
    letI : IsScalarTower Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U, ⊤)
        Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U', ⊤) A' := IsScalarTower.of_algebraMap_eq' rfl
    IsIso (Stacks.AlgebraicGeometry.Space.canonicalGeometricStalkBaseChangeCohomologyMap B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀)
        (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀) (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀')
        (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀')
        (Stacks.AlgebraicGeometry.Space.representedSpaceMap_square B S hS f₀ g₀ f₀' g₀' w₀) x
        ((Stacks.AlgebraicGeometry.Space.representedAffineToposDerivedAssociated B S hS U).obj (DerivedCategory.Q.obj M))
        ((Stacks.AlgebraicGeometry.Space.representedAffineToposDerivedAssociated B S hS U').obj K₀')
        ((Stacks.AlgebraicGeometry.Space.representedAffineToposDerivedBaseChangeIso B S hS g₀').hom.app
            (DerivedCategory.Q.obj M) ≫
          (Stacks.AlgebraicGeometry.Space.representedAffineToposDerivedAssociated B S hS U').map φ₀) n) ↔
      IsIso (ringBaseChangeCohomologyMap (R := R) (A := A) (R' := R') (A' := A')
        ((Stacks.CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
          (algebraMap Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U, ⊤) A)).functor.obj
            (DerivedCategory.Q.obj M))
        ((Stacks.CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
          (algebraMap Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U', ⊤) A')).functor.obj K₀')
        (extendScalarsBaseChangeHom (A := Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U, ⊤))
          (A' := Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U', ⊤)) (A₁ := A) (A₁' := A')
          (DerivedCategory.Q.obj M) K₀' φ₀) n) := by
  intro R A R' A' a b c e
  let : Algebra R A := a.toAlgebra
  let : Algebra R R' := b.toAlgebra
  let : Algebra R A' := (c.comp a).toAlgebra
  let : Algebra A A' := c.toAlgebra
  let : Algebra R' A' := e.toAlgebra
  let : IsScalarTower R A A' := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower R R' A' := IsScalarTower.of_algebraMap_eq'
    (Stacks.AlgebraicGeometry.Space.stalkStructureMap_square B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀)
      (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀) (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS f₀')
      (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀') (Stacks.AlgebraicGeometry.Space.representedSpaceMap_square B S hS f₀ g₀ f₀' g₀' w₀) x)
  let : Algebra Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U, ⊤)
      Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U', ⊤) :=
    (Stacks.AlgebraicGeometry.Space.representedAffineCommRingCatHom B S hS g₀').hom.toAlgebra
  let : Algebra Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U, ⊤) A :=
    (Stacks.AlgebraicGeometry.Space.representedAffineGlobalStalkRingHom B S hS U
      (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀').hom x)).toAlgebra
  let : Algebra Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U', ⊤) A' :=
    (Stacks.AlgebraicGeometry.Space.representedAffineGlobalStalkRingHom B S hS U' x).toAlgebra
  let : Algebra Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U, ⊤) A' :=
    ((Stacks.AlgebraicGeometry.Space.representedAffineGlobalStalkRingHom B S hS U' x).comp
      (Stacks.AlgebraicGeometry.Space.representedAffineCommRingCatHom B S hS g₀').hom).toAlgebra
  let : IsScalarTower Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U, ⊤) A A' :=
    IsScalarTower.of_algebraMap_eq' (Stacks.AlgebraicGeometry.Space.representedAffineStalkRingHom_square B S hS g₀' x).symm
  let : IsScalarTower Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U, ⊤)
      Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U', ⊤) A' := IsScalarTower.of_algebraMap_eq' rfl
  refine (Stacks.AlgebraicGeometry.Space.exists_isUnit_representedAffineStalkPath B S hS g₀' x).elim fun u hu => ?_
  have hB := eq_of_heq (Stacks.AlgebraicGeometry.Space.representedAffineDerivedStalk_heq_smul B S hS g₀' x u hu.2 M hM)
  exact isIso_ringBaseChangeCohomologyMap_iff_of_iso (R := R) (A := A) (R' := R') (A' := A')
    ((Stacks.AlgebraicGeometry.Space.representedAffineDerivedStalkIso B S hS U
        (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g₀').hom x)).app
      (DerivedCategory.Q.obj M))
    ((Stacks.AlgebraicGeometry.Space.representedAffineDerivedStalkIso B S hS U' x).app K₀' ≪≫
      (Stacks.AlgebraicGeometry.Space.unitCentralIso u hu.1).symm.app _) _ _
    (Eq.symm <| eq_of_heq (HEq.trans (by heq_congr) (HEq.trans (heq_of_eq
      (Stacks.Generic.comp_trans_hom_eq_of_smul
        (Stacks.AlgebraicGeometry.Space.geometricDerivedStalk B S hS (X := ⟨yoneda.obj U', Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U'⟩) x)
        (eYI := (Stacks.AlgebraicGeometry.Space.representedAffineDerivedStalkIso B S hS U' x).app K₀')
        (ι := (Stacks.AlgebraicGeometry.Space.unitCentralIso u hu.1).symm.app _) hB
        (Stacks.AlgebraicGeometry.Space.representedAffineDerivedStalkIso_naturality B S hS x φ₀) (by exact rfl) (by exact rfl)
        hu.1.val_inv_mul)) (by heq_congr)))) n


end AlgebraicGeometry.Space

end
