module

public import StacksFrontier.AlgebraicGeometry.FormalGeometry.DerivedCompletionRinged.ConstantToposHom
public import StacksFrontier.AlgebraicGeometry.FormalGeometry.DerivedCompletionRinged.ConstantNoetherianCompletion
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackGlobalSectionSmul
public import StacksFrontier.CategoryTheory.Preadditive.FunctorIsoOnSummands

/-!
# Pulling back constant sheaves of modules along a morphism of topoi

Let `f : Sh(𝒟) ⟶ Sh(𝒞)` be a morphism of topoi, `Λ` a commutative ring, and read `f` as the
morphism of ringed topoi `(Sh(𝒟), Λ̲) ⟶ (Sh(𝒞), Λ̲)` of
`MorphismOfTopoi.constantRingedToposHom`. The pullback `f^*` of sheaves of modules carries the
constant sheaf of modules `M̲` on a finite free `Λ`-module `M` to `M̲`, naturally in `M`: both
`M ↦ f^*M̲` and `M ↦ M̲` are additive, they agree on `Λ` by `f^*Λ̲ = Λ̲`, and under that
identification `f^*` carries multiplication by `a̲` to multiplication by `a̲`, which is the
action of `a ∈ Λ`. In particular `f^*` carries the constant sheaf of modules applied termwise to
a complex of finite free `Λ`-modules to the same on `𝒟`, naturally in the complex, and this
applies to the tower of Koszul complexes `K(Λ, g_1^{n+1}, …, g_r^{n+1})` through which the
derived completion along `IΛ̲` is computed in [Stacks, Tag 099M].

## Main results

* `MorphismOfTopoi.pullbackTerminalSection_constantSectionHom`: the image of the global section
  `a̲` under the structure map is `a̲`.
* `MorphismOfTopoi.pullbackModules_map_constantScalar`: `f^*` carries multiplication by `a̲` to
  multiplication by `a̲`.
* `MorphismOfTopoi.constantPullbackUnitIso` and
  `MorphismOfTopoi.constantPullbackUnitIso_naturality`: `f^*Λ̲ ≅ Λ̲` as constant sheaves of modules
  on `Λ`, compatibly with every endomorphism of `Λ`.
* `MorphismOfTopoi.constantKoszulPullbackSystemIso`: the tower `n ↦ f^*K(Λ, g^{n+1})̲` of
  complexes is the tower `n ↦ K(Λ, g^{n+1})̲`.

## References

* [Stacks Project, Tag 099M](https://stacks.math.columbia.edu/tag/099M)
* [Stacks Project, Tag 099N](https://stacks.math.columbia.edu/tag/099N)
-/

attribute [local instance] Stacks.AlgebraicGeometry.RingedSite.additive_constantModuleFunctor

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

namespace MorphismOfTopoi

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
  {D : Type u} [Category.{u} D] {K : GrothendieckTopology D} (Λ : Type u) [CommRing Λ]
  (f : Stacks.MorphismOfTopoi (Sheaf K (Type u)) (Sheaf J (Type u)))

/-- **The structure map of `MorphismOfTopoi.constantRingedToposHom` carries `a̲` to `a̲`**, as
global sections. -/
theorem _root_.Stacks.MorphismOfTopoi.pullbackTerminalSection_constantSectionHom (a : Λ) :
    Stacks.Sheaves.RingedToposModules.pullbackTerminalSection
        (Stacks.MorphismOfTopoi.constantRingedToposHom Λ f).toModulesHom (Stacks.AlgebraicGeometry.RingedSite.constantSectionHom J Λ a) =
      Stacks.AlgebraicGeometry.RingedSite.constantSectionHom K Λ a := by
  change f.inverseImageTerminalIso.inv ≫
    (f.inverseImage.map (Stacks.AlgebraicGeometry.RingedSite.constantSectionHom J Λ a) ≫
      (sheafCompose K (forget RingCat.{u})).map
        (Stacks.MorphismOfTopoi.constantRingedToposHom Λ f).fSharpInverseImageRing) = _
  rw [Stacks.MorphismOfTopoi.map_constantSectionHom_comp_fSharpInverseImageRing, Iso.inv_hom_id_assoc]

/-- **The pullback carries multiplication by `a̲` to multiplication by `a̲`**, under the
identification `f^*Λ̲ ≅ Λ̲`. -/
theorem _root_.Stacks.MorphismOfTopoi.pullbackModules_map_constantScalar (a : Λ) :
    (Stacks.MorphismOfTopoi.constantRingedToposHom Λ f).toModulesHom.pullbackModules.map
        ((Stacks.SheafOfModules.globalSectionToEnd _ (Stacks.AlgebraicGeometry.RingedSite.constantSection J Λ a)).asHom.app
          (SheafOfModules.unit _)) ≫
        (Stacks.Sheaves.RingedToposModules.pullbackModulesObjUnitIso
          (Stacks.MorphismOfTopoi.constantRingedToposHom Λ f).toModulesHom).inv =
      (Stacks.Sheaves.RingedToposModules.pullbackModulesObjUnitIso
          (Stacks.MorphismOfTopoi.constantRingedToposHom Λ f).toModulesHom).inv ≫
        (Stacks.SheafOfModules.globalSectionToEnd _ (Stacks.AlgebraicGeometry.RingedSite.constantSection K Λ a)).asHom.app
          (SheafOfModules.unit _) := by
  have h := Stacks.Sheaves.RingedToposModules.pullbackModules_map_globalSectionToEnd_unit
    (Stacks.MorphismOfTopoi.constantRingedToposHom Λ f).toModulesHom (Stacks.AlgebraicGeometry.RingedSite.constantSectionHom J Λ a)
  rw [Stacks.MorphismOfTopoi.pullbackTerminalSection_constantSectionHom] at h
  exact h

/-- The functor `M ↦ f^*M̲` from `Λ`-modules to sheaves of `Λ̲`-modules on `𝒟`. -/
abbrev _root_.Stacks.MorphismOfTopoi.constantPullbackFunctor :
    ModuleCat.{u} Λ ⥤ SheafOfModules.{u}
      (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.RingedSite.constant K Λ).O) :=
  Stacks.AlgebraicGeometry.RingedSite.constantModuleFunctor J Λ ⋙ (Stacks.MorphismOfTopoi.constantRingedToposHom Λ f).toModulesHom.pullbackModules

/-- The pullback of sheaves of modules along `MorphismOfTopoi.constantRingedToposHom` is
additive. -/
theorem _root_.Stacks.MorphismOfTopoi.additive_constantRingedToposHom_pullbackModules :
    (Stacks.MorphismOfTopoi.constantRingedToposHom Λ f).toModulesHom.pullbackModules.Additive :=
  Stacks.AlgebraicGeometry.RingedToposHom.pullbackModules_additive (Stacks.MorphismOfTopoi.constantRingedToposHom Λ f)

attribute [local instance] Stacks.MorphismOfTopoi.additive_constantRingedToposHom_pullbackModules

/-- **`f^*Λ̲ ≅ Λ̲`**, read as constant sheaves of modules on `Λ`. -/
def _root_.Stacks.MorphismOfTopoi.constantPullbackUnitIso :
    (Stacks.MorphismOfTopoi.constantPullbackFunctor Λ f).obj (ModuleCat.of Λ Λ) ≅
      (Stacks.AlgebraicGeometry.RingedSite.constantModuleFunctor K Λ).obj (ModuleCat.of Λ Λ) :=
  (Stacks.MorphismOfTopoi.constantRingedToposHom Λ f).toModulesHom.pullbackModules.mapIso
      (Stacks.AlgebraicGeometry.RingedSite.constantModuleFunctorUnitIso J Λ) ≪≫
    (Stacks.Sheaves.RingedToposModules.pullbackModulesObjUnitIso
      (Stacks.MorphismOfTopoi.constantRingedToposHom Λ f).toModulesHom).symm ≪≫
    (Stacks.AlgebraicGeometry.RingedSite.constantModuleFunctorUnitIso K Λ).symm

/-- Every endomorphism of the `Λ`-module `Λ` is multiplication by its value at `1`. -/
theorem _root_.Stacks.ModuleCat.self_hom_eq_smul_id (φ : ModuleCat.of Λ Λ ⟶ ModuleCat.of Λ Λ) :
    φ = (φ.hom (1 : Λ)) • 𝟙 (ModuleCat.of Λ Λ) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  change φ.hom x = φ.hom 1 • x
  rw [smul_eq_mul, mul_comm, ← smul_eq_mul, ← LinearMap.map_smul, smul_eq_mul, mul_one]

/-- **`f^*Λ̲ ≅ Λ̲` is compatible with the action of `Λ`**: it intertwines the two images of every
endomorphism of the `Λ`-module `Λ`. -/
theorem _root_.Stacks.MorphismOfTopoi.constantPullbackUnitIso_naturality (φ : ModuleCat.of Λ Λ ⟶ ModuleCat.of Λ Λ) :
    (Stacks.MorphismOfTopoi.constantPullbackFunctor Λ f).map φ ≫ (Stacks.MorphismOfTopoi.constantPullbackUnitIso Λ f).hom =
      (Stacks.MorphismOfTopoi.constantPullbackUnitIso Λ f).hom ≫ (Stacks.AlgebraicGeometry.RingedSite.constantModuleFunctor K Λ).map φ := by
  rw [Stacks.ModuleCat.self_hom_eq_smul_id Λ φ]
  set a := φ.hom 1
  have hC := Stacks.AlgebraicGeometry.RingedSite.constantModuleFunctor_map_smul_unitIso J Λ a
  have hD := Stacks.AlgebraicGeometry.RingedSite.constantModuleFunctor_map_smul_unitIso K Λ a
  have hD' : (Stacks.AlgebraicGeometry.RingedSite.constantModuleFunctorUnitIso K Λ).inv ≫
      (Stacks.AlgebraicGeometry.RingedSite.constantModuleFunctor K Λ).map (a • 𝟙 (ModuleCat.of Λ Λ)) =
      (Stacks.SheafOfModules.globalSectionToEnd _ (Stacks.AlgebraicGeometry.RingedSite.constantSection K Λ a)).asHom.app
          (SheafOfModules.unit _) ≫ (Stacks.AlgebraicGeometry.RingedSite.constantModuleFunctorUnitIso K Λ).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hD, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  simp only [Stacks.MorphismOfTopoi.constantPullbackUnitIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Category.assoc, hD']
  change (Stacks.MorphismOfTopoi.constantRingedToposHom Λ f).toModulesHom.pullbackModules.map
      ((Stacks.AlgebraicGeometry.RingedSite.constantModuleFunctor J Λ).map (a • 𝟙 (ModuleCat.of Λ Λ))) ≫ _ = _
  rw [← Functor.map_comp_assoc, hC, Functor.map_comp_assoc, reassoc_of%
    Stacks.MorphismOfTopoi.pullbackModules_map_constantScalar Λ f a]

variable {r : ℕ} (x : Fin r → Λ)

/-- **The pullback of the constant Koszul complex**: `f^*K(Λ, x^{n+1})̲ ≅ K(Λ, x^{n+1})̲`,
degreewise the comparison of the finite sums of copies of `Λ̲` given by the exterior bases. -/
def _root_.Stacks.MorphismOfTopoi.constantKoszulPullbackIso (n : ℕ) :
    ((Stacks.MorphismOfTopoi.constantPullbackFunctor Λ f).mapHomologicalComplex _).obj
        (Stacks.AlgebraicGeometry.RingedSite.ringKoszulComplex x n) ≅
      ((Stacks.AlgebraicGeometry.RingedSite.constantModuleFunctor K Λ).mapHomologicalComplex _).obj
        (Stacks.AlgebraicGeometry.RingedSite.ringKoszulComplex x n) :=
  Stacks.CategoryTheory.Functor.mapHomologicalComplexIsoOfSummands (Stacks.MorphismOfTopoi.constantPullbackUnitIso Λ f)
    (Stacks.MorphismOfTopoi.constantPullbackUnitIso_naturality Λ f) (Stacks.AlgebraicGeometry.RingedSite.ringKoszulComplex x n)
    (fun j => Stacks.CategoryTheory.AlternatingCech.Idx r (-j)) (fun _ S => Stacks.AlgebraicGeometry.RingedSite.ringKoszulCoord x n S)
    (fun _ => Stacks.CategoryTheory.Functor.summandsOfIsIsoPiLift (fun S => Stacks.AlgebraicGeometry.RingedSite.ringKoszulCoord x n S))
    (fun _ => Stacks.CategoryTheory.Functor.sum_comp_summandsOfIsIsoPiLift _)

/-- **The pullback of the tower of constant Koszul complexes is the tower of constant Koszul
complexes**, naturally in the exponent. -/
def _root_.Stacks.MorphismOfTopoi.constantKoszulPullbackSystemIso :
    Stacks.AlgebraicGeometry.RingedSite.ringKoszulSystem x ⋙ (Stacks.MorphismOfTopoi.constantPullbackFunctor Λ f).mapHomologicalComplex _ ≅
      Stacks.AlgebraicGeometry.RingedSite.ringKoszulSystem x ⋙
        (Stacks.AlgebraicGeometry.RingedSite.constantModuleFunctor K Λ).mapHomologicalComplex _ :=
  NatIso.ofComponents (fun n => Stacks.MorphismOfTopoi.constantKoszulPullbackIso Λ f x n.unop) (fun _ =>
    Stacks.CategoryTheory.Functor.mapHomologicalComplexIsoOfSummands_hom_naturality (Stacks.MorphismOfTopoi.constantPullbackUnitIso Λ f)
      (Stacks.MorphismOfTopoi.constantPullbackUnitIso_naturality Λ f) _ _ _ _ _ _ _ _ _ _ _)

/-- **The pullback of the tower of dual Koszul complexes on the constant site of `𝒞` is the tower
of dual Koszul complexes on the constant site of `𝒟`**, for the sections `x̲_1, …, x̲_r` on both
sides. -/
def _root_.Stacks.MorphismOfTopoi.koszulPowerDualComplexSystemPullbackIso :
    Stacks.AlgebraicGeometry.RingedSite.koszulPowerDualComplexSystem (Stacks.AlgebraicGeometry.RingedSite.constant J Λ)
        (fun i => Stacks.AlgebraicGeometry.RingedSite.constantGlobalSection J Λ (x i)) ⋙
      (Stacks.MorphismOfTopoi.constantRingedToposHom Λ f).toModulesHom.pullbackModules.mapHomologicalComplex _ ≅
      Stacks.AlgebraicGeometry.RingedSite.koszulPowerDualComplexSystem (Stacks.AlgebraicGeometry.RingedSite.constant K Λ)
        (fun i => Stacks.AlgebraicGeometry.RingedSite.constantGlobalSection K Λ (x i)) :=
  Functor.isoWhiskerRight (Stacks.AlgebraicGeometry.RingedSite.koszulPowerDualComplexSystemIso J Λ x).symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (Stacks.AlgebraicGeometry.RingedSite.ringKoszulSystem x)
      (Functor.mapHomologicalComplexCompIso (Iso.refl (Stacks.MorphismOfTopoi.constantPullbackFunctor Λ f)) _) ≪≫
    Stacks.MorphismOfTopoi.constantKoszulPullbackSystemIso Λ f x ≪≫ Stacks.AlgebraicGeometry.RingedSite.koszulPowerDualComplexSystemIso K Λ x

end MorphismOfTopoi

end
