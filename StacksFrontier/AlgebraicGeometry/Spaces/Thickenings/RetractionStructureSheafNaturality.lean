module

public import StacksFrontier.AlgebraicGeometry.Spaces.Thickenings.RetractionStructureSheafSquareZero
public import StacksFrontier.Deformation.Artin.Infinitesimal.DeformationSpaceComparison

/-!
# Naturality in `V` of the structure sheaf `𝒪_{X₀}[𝒪_{X₀} ⊗_k V]` of `X₀ ×_{Spec k} Spec k[V]`

Let `X₀ ⟶ X_V ⟶ X₀` be the base change of `Spec k ⟶ Spec k[V] ⟶ Spec k` along
`p : X₀ ⟶ Spec k`, so that the structure sheaf of `X_V` carried to the small étale site of `X₀`
is `𝒪_{X₀}[𝒪_{X₀} ⊗_k V]` (`AlgebraicGeometry.Space.squareZeroRetractionRingIso`). A linear map
`f : V ⟶ W` induces `Spec k[W] ⟶ Spec k[V]`, and a morphism `g : X_W ⟶ X_V` over it compatible
with the sections and the retractions induces the ring map `q_{V*} 𝒪_{X_V} ⟶ q_{W*} 𝒪_{X_W}`
of pullback of functions (`AlgebraicGeometry.Space.thickeningRetractionRingMap`). Under the two
identifications it is the map `𝒪_{X₀}[𝒪_{X₀} ⊗_k V] ⟶ 𝒪_{X₀}[𝒪_{X₀} ⊗_k W]` induced by
`𝒪_{X₀} ⊗_k f` (`AlgebraicGeometry.Space.squareZeroRetractionRingIso_naturality`), that is
`Deformation.ComplexLift.coefficientRingMap` for finite-dimensional `V`, `W`
(`AlgebraicGeometry.Space.squareZeroRetractionRingIso_naturality_coefficientRingMap`).

The proof goes through the three steps of the construction, each natural on its own:

* a split square-zero extension `A ≅ O₀[ker r]` is natural in maps of split extensions
  (`Deformation.ComplexLift.splitSqZeroExtIso_inv_naturality`);
* the gluing of a comparison `𝓕 ⊗_R M ⟶ G` is natural in `M` and `G`
  (`Stacks.TensorByBaseModule.tensorByBaseModuleIsoOfComparisonOfHom_naturality`);
* on the ideals, `g` carries `s(a) · j_V(v)` to `s(a) · j_W(f v)`
  (`AlgebraicGeometry.Space.retractionIdealIso_naturality`), since the functions `j(v) = (0, v)`
  of `Spec k[V]` pull back to `j(f v)` on `Spec k[W]`.

Nothing here is registered.

## References

* [Stacks Project, Tag 0DLL](https://stacks.math.columbia.edu/tag/0DLL)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe u v w

/-! ### Naturality of the gluing of a comparison -/

namespace Stacks.TensorByBaseModule

open Stacks.PresheafOfModules.ChangeOfRings

variable {C : Type u} [Category.{v} C]
  (R : Type w) [CommRing R] (J : GrothendieckTopology C)
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] (O : Sheaf J CommRingCat.{w})
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  (𝓕 : SheafOfModules.{w} (ringSheaf J O)) (θ : constantRingPresheaf (C := C) R ⟶ O.obj)

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}] in
/-- **The comparison is natural**: for `f : M ⟶ N` and `ψ : G ⟶ G'` with `σ' (f m) = σ m ≫ ψ`,
the comparisons of `σ` and `σ'` commute with `𝓕 ⊗_R f` and `ψ`, at the level of presheaves. -/
theorem comparisonOfHom_naturality_of_compatible {M N : ModuleCat.{w} R} (f : M ⟶ N)
    {P P' : PMod O.obj}
    (ψ : P ⟶ P') (σ : M → (𝓕.val ⟶ P))
    (hadd : ∀ (m₁ m₂ : M) (X : Cᵒᵖ) (x : 𝓕.val.obj X),
      ((σ (m₁ + m₂)).app X).hom x = ((σ m₁).app X).hom x + ((σ m₂).app X).hom x)
    (hsmul : ∀ (r : R) (m : M) (X : Cᵒᵖ) (x : 𝓕.val.obj X),
      ((σ (r • m)).app X).hom x = ((θ.app X).hom r) • ((σ m).app X).hom x)
    (σ' : N → (𝓕.val ⟶ P'))
    (hadd' : ∀ (m₁ m₂ : N) (X : Cᵒᵖ) (x : 𝓕.val.obj X),
      ((σ' (m₁ + m₂)).app X).hom x = ((σ' m₁).app X).hom x + ((σ' m₂).app X).hom x)
    (hsmul' : ∀ (r : R) (m : N) (X : Cᵒᵖ) (x : 𝓕.val.obj X),
      ((σ' (r • m)).app X).hom x = ((θ.app X).hom r) • ((σ' m).app X).hom x)
    (hσ : ∀ (m : M) (X : Cᵒᵖ) (x : 𝓕.val.obj X),
      ((σ' (f m)).app X).hom x = (ψ.app X).hom (((σ m).app X).hom x)) :
    (tensorByBaseModulePresheafOfHom R J O 𝓕 θ).map f ≫
        comparison R J O 𝓕 θ N P' σ' hadd' hsmul' =
      comparison R J O 𝓕 θ M P σ hadd hsmul ≫ ψ := by
  refine PresheafOfModules.hom_ext fun X => ModuleCat.hom_ext (LinearMap.ext fun t => ?_)
  let := coefficientAlgebraOfHom R J O θ X
  suffices h :
      ((comparisonApp R J O 𝓕 θ N P' σ' hadd' hsmul' X).hom.toAddMonoidHom.comp
          (((tensorByBaseModulePresheafOfHom R J O 𝓕 θ).map f).app X).hom.toAddMonoidHom :
        (𝓕.val.obj X ⊗[O.obj.obj X] (O.obj.obj X ⊗[R] M)) →+ P'.obj X)
        = (ψ.app X).hom.toAddMonoidHom.comp
          (comparisonApp R J O 𝓕 θ M P σ hadd hsmul X).hom.toAddMonoidHom by
    exact congrFun (congrArg DFunLike.coe h) t
  refine addHom_ext_tmul_tmul fun x a m => ?_
  change (comparisonApp R J O 𝓕 θ N P' σ' hadd' hsmul' X).hom
      ((((tensorByBaseModulePresheafOfHom R J O 𝓕 θ).map f).app X).hom
        ((x ⊗ₜ[O.obj.obj X] (a ⊗ₜ[R] m) :
          𝓕.val.obj X ⊗[O.obj.obj X] (O.obj.obj X ⊗[R] M)))) =
    (ψ.app X).hom (a • ((σ m).app X).hom x)
  rw [(ψ.app X).hom.map_smul, ← hσ]
  rfl

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- **The gluing of a comparison is natural**: for `f : M ⟶ N` and `ψ : G ⟶ G'` with
`σ' (f m) = σ m ≫ ψ`, the isomorphisms `𝓕 ⊗_R M ≅ G` and `𝓕 ⊗_R N ≅ G'` of
`Stacks.TensorByBaseModule.tensorByBaseModuleIsoOfComparisonOfHom` commute with `𝓕 ⊗_R f` and
`ψ`. -/
theorem tensorByBaseModuleIsoOfComparisonOfHom_naturality {M N : ModuleCat.{w} R} (f : M ⟶ N)
    {G G' : SheafOfModules.{w} (ringSheaf J O)} (ψ : G ⟶ G')
    (σ : M → (𝓕.val ⟶ (PresheafOfModules.restrictScalars (𝟙 (ringSheaf J O).obj)).obj
      ((SheafOfModules.forget (ringSheaf J O)).obj G)))
    (hadd : ∀ (m₁ m₂ : M) (X : Cᵒᵖ) (x : 𝓕.val.obj X),
      ((σ (m₁ + m₂)).app X).hom x = ((σ m₁).app X).hom x + ((σ m₂).app X).hom x)
    (hsmul : ∀ (r : R) (m : M) (X : Cᵒᵖ) (x : 𝓕.val.obj X),
      ((σ (r • m)).app X).hom x = ((θ.app X).hom r) • ((σ m).app X).hom x)
    (σ' : N → (𝓕.val ⟶ (PresheafOfModules.restrictScalars (𝟙 (ringSheaf J O).obj)).obj
      ((SheafOfModules.forget (ringSheaf J O)).obj G')))
    (hadd' : ∀ (m₁ m₂ : N) (X : Cᵒᵖ) (x : 𝓕.val.obj X),
      ((σ' (m₁ + m₂)).app X).hom x = ((σ' m₁).app X).hom x + ((σ' m₂).app X).hom x)
    (hsmul' : ∀ (r : R) (m : N) (X : Cᵒᵖ) (x : 𝓕.val.obj X),
      ((σ' (r • m)).app X).hom x = ((θ.app X).hom r) • ((σ' m).app X).hom x)
    (P : C → Prop)
    (hcov : ∀ X : C, Sieve.generate (fun {W : C} (_ : W ⟶ X) => P W) ∈ J X)
    (hbij : ∀ W : C, P W →
      Function.Bijective (comparisonApp R J O 𝓕 θ M _ σ hadd hsmul (op W)).hom)
    (hbij' : ∀ W : C, P W →
      Function.Bijective (comparisonApp R J O 𝓕 θ N _ σ' hadd' hsmul' (op W)).hom)
    (hσ : ∀ (m : M) (X : Cᵒᵖ) (x : 𝓕.val.obj X),
      ((σ' (f m)).app X).hom x = (ψ.val.app X).hom (((σ m).app X).hom x)) :
    (tensorByBaseModuleOfHom R J O 𝓕 θ).map f ≫
        (tensorByBaseModuleIsoOfComparisonOfHom R J O 𝓕 θ N G' σ' hadd' hsmul' P hcov
          hbij').hom =
      (tensorByBaseModuleIsoOfComparisonOfHom R J O 𝓕 θ M G σ hadd hsmul P hcov hbij).hom ≫
        ψ := by
  have hp := comparisonOfHom_naturality_of_compatible R J O 𝓕 θ f
    ((PresheafOfModules.restrictScalars (𝟙 (ringSheaf J O).obj)).map
      ((SheafOfModules.forget (ringSheaf J O)).map ψ)) σ hadd hsmul σ' hadd' hsmul' hσ
  let adj := PresheafOfModules.sheafificationAdjunction (J := J) (𝟙 (ringSheaf J O).obj)
  have h1 := adj.homEquiv_naturality_left_symm
    ((tensorByBaseModulePresheafOfHom R J O 𝓕 θ).map f)
    (comparison R J O 𝓕 θ N _ σ' hadd' hsmul')
  have h2 := adj.homEquiv_naturality_right_symm
    (comparison R J O 𝓕 θ M _ σ hadd hsmul) ψ
  have k : ∀ {Q : PMod O.obj} {H : SheafOfModules.{w} (ringSheaf J O)}
      (Φ : Q ⟶ (PresheafOfModules.restrictScalars (𝟙 (ringSheaf J O).obj)).obj
        ((SheafOfModules.forget (ringSheaf J O)).obj H)),
      (PresheafOfModules.sheafificationHomEquiv (𝟙 (ringSheaf J O).obj)).symm Φ =
        (adj.homEquiv Q H).symm Φ := fun {Q H} Φ => (adj.homEquiv Q H).injective (by
    rw [Equiv.apply_symm_apply, PresheafOfModules.sheafificationAdjunction_homEquiv_apply,
      Equiv.apply_symm_apply])
  have e1 : (tensorByBaseModuleIsoOfComparisonOfHom R J O 𝓕 θ N G' σ' hadd' hsmul' P hcov
      hbij').hom = (PresheafOfModules.sheafificationHomEquiv (𝟙 (ringSheaf J O).obj)).symm
        (comparison R J O 𝓕 θ N _ σ' hadd' hsmul') := rfl
  have e2 : (tensorByBaseModuleIsoOfComparisonOfHom R J O 𝓕 θ M G σ hadd hsmul P hcov
      hbij).hom = (PresheafOfModules.sheafificationHomEquiv (𝟙 (ringSheaf J O).obj)).symm
        (comparison R J O 𝓕 θ M _ σ hadd hsmul) := rfl
  rw [e1, e2, k, k]
  exact h1.symm.trans ((congrArg (adj.homEquiv _ _).symm hp).trans h2)

end Stacks.TensorByBaseModule

/-! ### Naturality of the trivialization of a split square-zero extension -/

namespace Deformation.ComplexLift

open PresheafOfModules

variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
variable {O₀ A A' : Sheaf J CommRingCat.{u}} {s : O₀ ⟶ A} {r : A ⟶ O₀} {s' : O₀ ⟶ A'}
  {r' : A' ⟶ O₀} (G : A ⟶ A') (hGs : s ≫ G = s') (hGr : G ≫ r' = r)

include hGs in
/-- `G` carries `s(a) · x` to `s'(a) · G x`. -/
theorem _root_.Stacks.Deformation.ComplexLift.splitIdealMap_smul_aux (U : Cᵒᵖ) (a : O₀.obj.obj U) (x : A.obj.obj U) :
    G.hom.app U (s.hom.app U a * x) = s'.hom.app U a * G.hom.app U x := by
  rw [map_mul, ← hGs]
  rfl

include hGr in
/-- `G` carries the kernel of `r` into the kernel of `r'`. -/
theorem _root_.Stacks.Deformation.ComplexLift.splitIdealMap_mem_aux {U : Cᵒᵖ} (m : (Stacks.Deformation.ComplexLift.splitIdeal s r).val.obj U) :
    r'.hom.app U (G.hom.app U (Stacks.Deformation.ComplexLift.splitIdealVal s r m)) = 0 :=
  (congrArg (fun φ : A ⟶ O₀ => φ.hom.app U (Stacks.Deformation.ComplexLift.splitIdealVal s r m)) hGr).trans
    (Stacks.Deformation.ComplexLift.splitIdealVal_mem s r m)

/-- **The map of kernels induced by a map of split extensions**: `G : A ⟶ A'` with `s ≫ G = s'`
and `G ≫ r' = r` carries the kernel of `r` into the kernel of `r'`, `O₀`-linearly. -/
def _root_.Stacks.Deformation.ComplexLift.splitIdealMap : Stacks.Deformation.ComplexLift.splitIdeal s r ⟶ Stacks.Deformation.ComplexLift.splitIdeal s' r' :=
  ⟨PresheafOfModules.homMk
    { app U := AddCommGrpCat.ofHom (AddMonoidHom.mk'
        (fun m => Stacks.Deformation.ComplexLift.splitIdealMk s' r' (G.hom.app U (Stacks.Deformation.ComplexLift.splitIdealVal s r m))
          (Stacks.Deformation.ComplexLift.splitIdealMap_mem_aux G hGr m))
        (fun m n => Stacks.Deformation.ComplexLift.splitIdealVal_injective s' r' (map_add (G.hom.app U).hom _ _)))
      naturality {U V} i := by
        ext m
        refine Stacks.Deformation.ComplexLift.splitIdealVal_injective s' r' ?_
        change G.hom.app V (A.obj.map i (Stacks.Deformation.ComplexLift.splitIdealVal s r m)) =
          A'.obj.map i (G.hom.app U (Stacks.Deformation.ComplexLift.splitIdealVal s r m))
        rw [← CommRingCat.comp_apply, G.hom.naturality, CommRingCat.comp_apply] }
    (fun U a m => Stacks.Deformation.ComplexLift.splitIdealVal_injective s' r' (Stacks.Deformation.ComplexLift.splitIdealMap_smul_aux G hGs U a _))⟩

/-- The map of kernels is `G` on the underlying sections. -/
theorem _root_.Stacks.Deformation.ComplexLift.splitIdealVal_splitIdealMap {U : Cᵒᵖ} (m : (Stacks.Deformation.ComplexLift.splitIdeal s r).val.obj U) :
    Stacks.Deformation.ComplexLift.splitIdealVal s' r' ((Stacks.Deformation.ComplexLift.splitIdealMap G hGs hGr).val.app U m) =
      G.hom.app U (Stacks.Deformation.ComplexLift.splitIdealVal s r m) := rfl

variable (hsq : ∀ (U : Cᵒᵖ) (a b : A.obj.obj U), r.hom.app U a = 0 → r.hom.app U b = 0 → a * b = 0)
  (hsq' : ∀ (U : Cᵒᵖ) (a b : A'.obj.obj U), r'.hom.app U a = 0 → r'.hom.app U b = 0 → a * b = 0)

/-- **`O₀[ker r] ⟶ A` is natural in maps of split extensions**: `(a, m) ↦ s(a) + m` followed by
`G` is `(a, m) ↦ (a, G m)` followed by `(a, m') ↦ s'(a) + m'`. -/
theorem _root_.Stacks.Deformation.ComplexLift.splitSqZeroExtHom_naturality :
    Stacks.Deformation.ComplexLift.splitSqZeroExtHom s r hsq ≫ G =
      Stacks.Deformation.ComplexLift.sqZeroExtSheafAnySiteMap (Stacks.Deformation.ComplexLift.splitIdealMap G hGs hGr) ≫ Stacks.Deformation.ComplexLift.splitSqZeroExtHom s' r' hsq' := by
  ext U x
  change G.hom.app U (s.hom.app U (Stacks.PresheafOfModules.sqZeroExtFstAnySite (M := (Stacks.Deformation.ComplexLift.splitIdeal s r).val) x) +
      Stacks.Deformation.ComplexLift.splitIdealVal s r (Stacks.PresheafOfModules.sqZeroExtSndAnySite (M := (Stacks.Deformation.ComplexLift.splitIdeal s r).val) x)) =
    s'.hom.app U (Stacks.PresheafOfModules.sqZeroExtFstAnySite (M := (Stacks.Deformation.ComplexLift.splitIdeal s r).val) x) +
      G.hom.app U (Stacks.Deformation.ComplexLift.splitIdealVal s r (Stacks.PresheafOfModules.sqZeroExtSndAnySite (M := (Stacks.Deformation.ComplexLift.splitIdeal s r).val) x))
  rw [map_add, ← hGs]
  rfl

variable (hsr : s ≫ r = 𝟙 O₀) (hsr' : s' ≫ r' = 𝟙 O₀)

/-- **`A ≅ O₀[ker r]` is natural in maps of split extensions.** -/
theorem _root_.Stacks.Deformation.ComplexLift.splitSqZeroExtIso_inv_naturality :
    G ≫ (Stacks.Deformation.ComplexLift.splitSqZeroExtIso s' r' hsr' hsq').inv =
      (Stacks.Deformation.ComplexLift.splitSqZeroExtIso s r hsr hsq).inv ≫ Stacks.Deformation.ComplexLift.sqZeroExtSheafAnySiteMap (Stacks.Deformation.ComplexLift.splitIdealMap G hGs hGr) := by
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
  exact Stacks.Deformation.ComplexLift.splitSqZeroExtHom_naturality G hGs hGr hsq hsq'

/-- Two isomorphisms of sheaves of modules intertwining `φ` and `ψ` induce, on the trivial
square-zero extensions, inverses intertwining `ψ` and `φ`. -/
theorem _root_.Stacks.Deformation.ComplexLift.sqZeroExtSheafAnySiteMap_inv_naturality
    {M M' N N' : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf O₀)}
    (e : M ≅ M') (e' : N ≅ N') (φ : M ⟶ N) (ψ : M' ⟶ N') (hφψ : φ ≫ e'.hom = e.hom ≫ ψ) :
    Stacks.Deformation.ComplexLift.sqZeroExtSheafAnySiteMap ψ ≫ Stacks.Deformation.ComplexLift.sqZeroExtSheafAnySiteMap e'.inv =
      Stacks.Deformation.ComplexLift.sqZeroExtSheafAnySiteMap e.inv ≫ Stacks.Deformation.ComplexLift.sqZeroExtSheafAnySiteMap φ := by
  rw [← Stacks.Deformation.ComplexLift.sqZeroExtSheafAnySiteMap_comp, ← Stacks.Deformation.ComplexLift.sqZeroExtSheafAnySiteMap_comp]
  congr 1
  rw [Iso.comp_inv_eq, Category.assoc, hφψ, Iso.inv_hom_id_assoc]

end Deformation.ComplexLift

/-! ### The ring map of a morphism of retractions -/

namespace AlgebraicGeometry.Space

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X X'V X'W : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}
  {qV : X'V ⟶ X} (hqV : yoneda.relativelyRepresentable qV.hom)
  {qW : X'W ⟶ X} (hqW : yoneda.relativelyRepresentable qW.hom)
  {g : X'W ⟶ X'V} (hg : g ≫ qV = qW)

include hg in
/-- `g ≫ q_V = q_W` on the underlying morphisms of presheaves. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.retractionMap_hom_comp : g.hom ≫ qV.hom = qW.hom :=
  congrArg (fun t : X'W ⟶ X => t.hom) hg

/-- **The map of base-changed charts** `U ×_X X'_W ⟶ U ×_X X'_V` induced by `g : X'_W ⟶ X'_V`
over `X`. -/
def _root_.Stacks.AlgebraicGeometry.Space.thickeningRetractionChartMap (U : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) :
    hqW.pullback U.obj.hom ⟶ hqV.pullback U.obj.hom :=
  hqV.lift (hqW.fst U.obj.hom ≫ g.hom) (hqW.snd U.obj.hom) (by
    rw [Category.assoc, Stacks.AlgebraicGeometry.Space.retractionMap_hom_comp B S hS hg]
    exact hqW.w U.obj.hom)

/-- The map of base-changed charts lies over `g`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.thickeningRetractionChartMap_fst (U : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) :
    yoneda.map (Stacks.AlgebraicGeometry.Space.thickeningRetractionChartMap B S hS hqV hqW hg U) ≫ hqV.fst U.obj.hom =
      hqW.fst U.obj.hom ≫ g.hom :=
  hqV.lift_fst _ _ _

/-- The map of base-changed charts lies over `U`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.thickeningRetractionChartMap_snd (U : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) :
    Stacks.AlgebraicGeometry.Space.thickeningRetractionChartMap B S hS hqV hqW hg U ≫ hqV.snd U.obj.hom = hqW.snd U.obj.hom :=
  hqV.lift_snd _ _ _

/-- **The map of base-changed charts is the unique map over `U` and over `g`.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.eq_thickeningRetractionChartMap (U : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)
    (m : hqW.pullback U.obj.hom ⟶ hqV.pullback U.obj.hom)
    (hfst : yoneda.map m ≫ hqV.fst U.obj.hom = hqW.fst U.obj.hom ≫ g.hom)
    (hsnd : m ≫ hqV.snd U.obj.hom = hqW.snd U.obj.hom) :
    m = Stacks.AlgebraicGeometry.Space.thickeningRetractionChartMap B S hS hqV hqW hg U :=
  hqV.hom_ext (hfst.trans (Stacks.AlgebraicGeometry.Space.thickeningRetractionChartMap_fst B S hS hqV hqW hg U).symm)
    (hsnd.trans (Stacks.AlgebraicGeometry.Space.thickeningRetractionChartMap_snd B S hS hqV hqW hg U).symm)

/-- The maps of base-changed charts are natural in the chart. -/
def _root_.Stacks.AlgebraicGeometry.Space.thickeningRetractionChartTrans :
    Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS qW hqW ⋙ Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS X'W.obj ⟶
      Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS qV hqV ⋙ Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS X'V.obj where
  app U := Stacks.AlgebraicGeometry.Space.thickeningRetractionChartMap B S hS hqV hqW hg U
  naturality {U U'} k := by
    have key : hqW.lift (hqW.fst U.obj.hom) (hqW.snd U.obj.hom ≫ k.hom.left)
          (Stacks.AlgebraicGeometry.Space.representablePullback_lift_cond B S hS qW hqW k) ≫
          Stacks.AlgebraicGeometry.Space.thickeningRetractionChartMap B S hS hqV hqW hg U' =
        Stacks.AlgebraicGeometry.Space.thickeningRetractionChartMap B S hS hqV hqW hg U ≫
          hqV.lift (hqV.fst U.obj.hom) (hqV.snd U.obj.hom ≫ k.hom.left)
            (Stacks.AlgebraicGeometry.Space.representablePullback_lift_cond B S hS qV hqV k) :=
      hqV.hom_ext (by simp [Stacks.AlgebraicGeometry.Space.thickeningRetractionChartMap]) (by simp [Stacks.AlgebraicGeometry.Space.thickeningRetractionChartMap])
    exact key

/-- **The ring map `q_{V*} 𝒪_{X'_V} ⟶ q_{W*} 𝒪_{X'_W}` of a morphism `g : X'_W ⟶ X'_V` over
`X`**: pullback of functions along the maps `U ×_X X'_W ⟶ U ×_X X'_V` of base-changed charts. -/
def _root_.Stacks.AlgebraicGeometry.Space.thickeningRetractionRingMap :
    Stacks.AlgebraicGeometry.Space.thickeningRetractionRing B S hS hqV ⟶ Stacks.AlgebraicGeometry.Space.thickeningRetractionRing B S hS hqW where
  hom := Functor.whiskerRight (NatTrans.op (Stacks.AlgebraicGeometry.Space.thickeningRetractionChartTrans B S hS hqV hqW hg))
    ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).op ⋙ Scheme.Γ)

/-- The ring map over a chart is pullback along the map of base-changed charts. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.thickeningRetractionRingMap_app_apply (U : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)ᵒᵖ)
    (x : (Stacks.AlgebraicGeometry.Space.thickeningRetractionRing B S hS hqV).obj.obj U) :
    (Stacks.AlgebraicGeometry.Space.thickeningRetractionRingMap B S hS hqV hqW hg).hom.app U x =
      Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map
        (Stacks.AlgebraicGeometry.Space.thickeningRetractionChartMap B S hS hqV hqW hg U.unop)).op x := rfl

/-- Pullback of regular functions along `a` and `b` is pullback along `c` when `a ≫ b = c`. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.Γ_map_toScheme_comp_apply_of_eq {Y Z T : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a : Y ⟶ Z}
    {b : Z ⟶ T} {c : Y ⟶ T} (h : a ≫ b = c) (x : Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T, ⊤)) :
    (Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map a).op).hom
        ((Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map b).op).hom x) =
      (Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map c).op).hom x :=
  h ▸ (Stacks.AlgebraicGeometry.Space.Γ_map_toScheme_comp_apply B S hS a b x).symm

/-- **`g` commutes with the sections**: `𝒪_X ⟶ q_{V*} 𝒪_{X'_V} ⟶ q_{W*} 𝒪_{X'_W}` is the
section of `X'_W`, the charts maps commuting with the projections to `U`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.thickeningRetractionSection_comp_ringMap :
    Stacks.AlgebraicGeometry.Space.thickeningRetractionSection B S hS hqV ≫ Stacks.AlgebraicGeometry.Space.thickeningRetractionRingMap B S hS hqV hqW hg =
      Stacks.AlgebraicGeometry.Space.thickeningRetractionSection B S hS hqW := by
  ext U x
  exact Stacks.AlgebraicGeometry.Space.Γ_map_toScheme_comp_apply_of_eq B S hS
    (Stacks.AlgebraicGeometry.Space.thickeningRetractionChartMap_snd B S hS hqV hqW hg U.unop) x

/-- **`g` commutes with pulled-back functions of the bases**: for `e : T_W ⟶ T_V` with
`g ≫ p'_V = p'_W ≫ e`, pulling a function of `T_V` back to `U ×_X X'_V` and then along `g` is
pulling its image in `Γ(T_W)` back to `U ×_X X'_W`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.thickeningRetractionRingMap_baseFunction {TV TW : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {e : TW ⟶ TV}
    {p'V : X'V.obj ⟶ yoneda.obj TV} {p'W : X'W.obj ⟶ yoneda.obj TW}
    (hgp : g.hom ≫ p'V = p'W ≫ yoneda.map e) (U : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)ᵒᵖ)
    (t : Scheme.Γ.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj TV))) :
    (Stacks.AlgebraicGeometry.Space.thickeningRetractionRingMap B S hS hqV hqW hg).hom.app U
        (Stacks.AlgebraicGeometry.Space.retractionBaseFunction B S hS hqV (p' := p'V) U.unop t) =
      Stacks.AlgebraicGeometry.Space.retractionBaseFunction B S hS hqW (p' := p'W) U.unop
        (Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map e).op t) := by
  have hm : Stacks.AlgebraicGeometry.Space.thickeningRetractionChartMap B S hS hqV hqW hg U.unop ≫
      Stacks.AlgebraicGeometry.Space.retractionChartToBase B S hS hqV (p' := p'V) U.unop =
        Stacks.AlgebraicGeometry.Space.retractionChartToBase B S hS hqW (p' := p'W) U.unop ≫ e := by
    apply Yoneda.fullyFaithful.map_injective
    rw [Functor.map_comp, Functor.map_comp]
    change yoneda.map (Stacks.AlgebraicGeometry.Space.thickeningRetractionChartMap B S hS hqV hqW hg U.unop) ≫
        yoneda.map (Yoneda.fullyFaithful.preimage (hqV.fst U.unop.obj.hom ≫ p'V)) =
      yoneda.map (Yoneda.fullyFaithful.preimage (hqW.fst U.unop.obj.hom ≫ p'W)) ≫ yoneda.map e
    rw [Functor.FullyFaithful.map_preimage, Functor.FullyFaithful.map_preimage,
      ← Category.assoc, Stacks.AlgebraicGeometry.Space.thickeningRetractionChartMap_fst, Category.assoc, hgp, Category.assoc]
  exact (Stacks.AlgebraicGeometry.Space.Γ_map_toScheme_comp_apply_of_eq B S hS hm t).trans
    (Stacks.AlgebraicGeometry.Space.Γ_map_toScheme_comp_apply B S hS _ _ t)

section Restriction

variable {iV : X ⟶ X'V} (hiV : Stacks.AlgebraicGeometry.Space.IsThickeningHom B S hS iV) (hV : iV ≫ qV = 𝟙 X)
  {iW : X ⟶ X'W} (hiW : Stacks.AlgebraicGeometry.Space.IsThickeningHom B S hS iW) (hW : iW ≫ qW = 𝟙 X)

variable {B S hS} in
/-- The section `U ⟶ U ×_X X'` of a chart, through `X ⟶ X'`. -/
def _root_.Stacks.AlgebraicGeometry.Space.retractionSectionChart {X' : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} {i : X ⟶ X'} {q : X' ⟶ X}
    (h : i ≫ q = 𝟙 X) (hq : yoneda.relativelyRepresentable q.hom) (U : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) :
    U.obj.left ⟶ hq.pullback U.obj.hom :=
  hq.lift (U.obj.hom ≫ i.hom) (𝟙 U.obj.left) (by
    rw [Category.assoc, Stacks.AlgebraicGeometry.Space.retraction_hom_comp B S hS i q h, Category.comp_id,
      CategoryTheory.Functor.map_id, Category.id_comp])

variable {B S hS} in
/-- **Restriction to `X` on a base-changed chart** is pullback along the section
`U ⟶ U ×_X X'`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.thickeningRetractionRestriction_app_apply {X' : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} {i : X ⟶ X'}
    (hi : Stacks.AlgebraicGeometry.Space.IsThickeningHom B S hS i) {q : X' ⟶ X} (h : i ≫ q = 𝟙 X)
    (hq : yoneda.relativelyRepresentable q.hom) (U : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)
    (x : (Stacks.AlgebraicGeometry.Space.thickeningRetractionRing B S hS hq).obj.obj (op U)) :
    (Stacks.AlgebraicGeometry.Space.thickeningRetractionRestriction B S hS hi h hq).hom.app (op U) x =
      Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (Stacks.AlgebraicGeometry.Space.retractionSectionChart h hq U)).op x :=
  Stacks.AlgebraicGeometry.Space.Γ_map_toScheme_comp_apply_of_eq B S hS
    (a := ((Stacks.AlgebraicGeometry.Space.smallBaseChangeRetractionIso B S hS i q h hi.isClosedImmersion.rep hq).inv.app
      U).hom.left)
    (hi.isClosedImmersion.rep.lift_snd _ _ _) x

include hV in
/-- The sections `U ⟶ U ×_X X'` commute with the map of base-changed charts, as
`i_W ≫ g = i_V`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.retractionSectionChart_comp_chartMap (hig : iW ≫ g = iV) (U : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) :
    Stacks.AlgebraicGeometry.Space.retractionSectionChart hW hqW U ≫ Stacks.AlgebraicGeometry.Space.thickeningRetractionChartMap B S hS hqV hqW hg U =
      Stacks.AlgebraicGeometry.Space.retractionSectionChart hV hqV U := by
  have hig' : iW.hom ≫ g.hom = iV.hom := congrArg (fun t : X ⟶ X'V => t.hom) hig
  refine hqV.hom_ext ?_ ?_
  · simp [Stacks.AlgebraicGeometry.Space.retractionSectionChart, Stacks.AlgebraicGeometry.Space.thickeningRetractionChartMap, hig']
  · simp [Stacks.AlgebraicGeometry.Space.retractionSectionChart, Stacks.AlgebraicGeometry.Space.thickeningRetractionChartMap]

include hV in
/-- **`g` commutes with the restrictions to `X`**, as `i_W ≫ g = i_V`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.thickeningRetractionRingMap_comp_restriction (hig : iW ≫ g = iV) :
    Stacks.AlgebraicGeometry.Space.thickeningRetractionRingMap B S hS hqV hqW hg ≫
        Stacks.AlgebraicGeometry.Space.thickeningRetractionRestriction B S hS hiW hW hqW =
      Stacks.AlgebraicGeometry.Space.thickeningRetractionRestriction B S hS hiV hV hqV := by
  ext U x
  refine (Stacks.AlgebraicGeometry.Space.thickeningRetractionRestriction_app_apply hiW hW hqW U.unop _).trans ?_
  refine Eq.trans ?_ (Stacks.AlgebraicGeometry.Space.thickeningRetractionRestriction_app_apply hiV hV hqV U.unop x).symm
  exact Stacks.AlgebraicGeometry.Space.Γ_map_toScheme_comp_apply_of_eq B S hS
    (Stacks.AlgebraicGeometry.Space.retractionSectionChart_comp_chartMap B S hS hqV hqW hg hV hW hig U.unop) x

/-! ### The identifications are natural -/

section Naturality

open Deformation.ComplexLift Stacks.TensorByBaseModule

variable (hig : iW ≫ g = iV)
  {T₀ TV TW : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {τV : TV ⟶ T₀} {βV : T₀ ⟶ TV} {τW : TW ⟶ T₀} {βW : T₀ ⟶ TW}
  {e : TW ⟶ TV} {p : X.obj ⟶ yoneda.obj T₀} {p'V : X'V.obj ⟶ yoneda.obj TV}
  {p'W : X'W.obj ⟶ yoneda.obj TW} (hgp : g.hom ≫ p'V = p'W ≫ yoneda.map e)
  (hipV : iV.hom ≫ p'V = p ≫ yoneda.map βV) (hpbV : IsPullback qV.hom p'V p (yoneda.map τV))
  (hβτV : βV ≫ τV = 𝟙 T₀)
  (hipW : iW.hom ≫ p'W = p ≫ yoneda.map βW) (hpbW : IsPullback qW.hom p'W p (yoneda.map τW))
  (hβτW : βW ≫ τW = 𝟙 T₀)
  [IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj TV)]
  [IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj TW)]
  [IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₀)]
  (R : Type u) [CommRing R]
  (φ₀ : CommRingCat.of R ≅ Scheme.Γ.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₀)))
  {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (jV : M →+ Scheme.Γ.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj TV)))
  (hjβV : ∀ m, Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map βV).op (jV m) = 0)
  (hjsV : ∀ (c : R) (m : M), jV (c • m) =
    Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map τV).op (φ₀.hom c) * jV m)
  (hjinjV : Function.Injective jV)
  (hjkerV : ∀ t, Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map βV).op t = 0 → ∃ m, jV m = t)
  (hjsqV : ∀ m m', jV m * jV m' = 0)
  (jW : N →+ Scheme.Γ.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj TW)))
  (hjβW : ∀ m, Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map βW).op (jW m) = 0)
  (hjsW : ∀ (c : R) (m : N), jW (c • m) =
    Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map τW).op (φ₀.hom c) * jW m)
  (hjinjW : Function.Injective jW)
  (hjkerW : ∀ t, Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map βW).op t = 0 → ∃ m, jW m = t)
  (hjsqW : ∀ m m', jW m * jW m' = 0)
  (f : M →ₗ[R] N)
  (hje : ∀ m, jW (f m) = Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map e).op (jV m))

omit [IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj TV)]
  [IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj TW)]
  [IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₀)] in
include hig hgp hje in
/-- **On the comparison families, `g` is `f`**: `g` carries `s(a) · j_V(m)` to
`s(a) · j_W(f m)`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.retractionComparisonFamily_naturality (m : M) (U : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)ᵒᵖ)
    (x : (SheafOfModules.unit (ringSheaf (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
      (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property))).val.obj U) :
    ((Stacks.AlgebraicGeometry.Space.retractionComparisonFamily B S hS hiW hW hqW hipW R jW hjβW (f m)).app U).hom x =
      ((Stacks.Deformation.ComplexLift.splitIdealMap (Stacks.AlgebraicGeometry.Space.thickeningRetractionRingMap B S hS hqV hqW hg)
          (Stacks.AlgebraicGeometry.Space.thickeningRetractionSection_comp_ringMap B S hS hqV hqW hg)
          (Stacks.AlgebraicGeometry.Space.thickeningRetractionRingMap_comp_restriction B S hS hqV hqW hg hiV hV hiW hW
            hig)).val.app
        U).hom (((Stacks.AlgebraicGeometry.Space.retractionComparisonFamily B S hS hiV hV hqV hipV R jV hjβV m).app U).hom x) := by
  apply Stacks.Deformation.ComplexLift.splitIdealVal_injective (Stacks.AlgebraicGeometry.Space.thickeningRetractionSection B S hS hqW)
    (Stacks.AlgebraicGeometry.Space.thickeningRetractionRestriction B S hS hiW hW hqW)
  change (Stacks.AlgebraicGeometry.Space.thickeningRetractionSection B S hS hqW).hom.app U
      (show (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property).obj.obj U from x) *
        Stacks.AlgebraicGeometry.Space.retractionBaseFunction B S hS hqW (p' := p'W) U.unop (jW (f m)) =
    (Stacks.AlgebraicGeometry.Space.thickeningRetractionRingMap B S hS hqV hqW hg).hom.app U
      ((Stacks.AlgebraicGeometry.Space.thickeningRetractionSection B S hS hqV).hom.app U
        (show (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property).obj.obj U from x) *
        Stacks.AlgebraicGeometry.Space.retractionBaseFunction B S hS hqV (p' := p'V) U.unop (jV m))
  rw [map_mul, Stacks.AlgebraicGeometry.Space.thickeningRetractionRingMap_baseFunction B S hS hqV hqW hg hgp U, hje]
  congr 1
  exact (congrArg
      (fun φ => φ.hom.app U (show (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property).obj.obj U from x))
    (Stacks.AlgebraicGeometry.Space.thickeningRetractionSection_comp_ringMap B S hS hqV hqW hg)).symm

include hig hgp hje in
/-- **The identification `𝒪_X ⊗_R M ≅ ker r` of the ideal is natural**: under the
identifications for `X'_V` and `X'_W`, the map of ideals induced by `g` is `𝒪_X ⊗_R f`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.retractionIdealIso_naturality :
    (tensorByBaseModuleOfHom R (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
        (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property)
        (SheafOfModules.unit _) (Stacks.AlgebraicGeometry.Space.retractionCoefficientMap B S hS (p := p) R φ₀.hom)).map
        (ModuleCat.ofHom f) ≫
      (Stacks.AlgebraicGeometry.Space.retractionIdealIso hiW hW hipW hpbW hβτW jW hjβW hjsW hjinjW hjkerW).hom =
    (Stacks.AlgebraicGeometry.Space.retractionIdealIso hiV hV hipV hpbV hβτV jV hjβV hjsV hjinjV hjkerV).hom ≫
      Stacks.Deformation.ComplexLift.splitIdealMap (Stacks.AlgebraicGeometry.Space.thickeningRetractionRingMap B S hS hqV hqW hg)
        (Stacks.AlgebraicGeometry.Space.thickeningRetractionSection_comp_ringMap B S hS hqV hqW hg)
        (Stacks.AlgebraicGeometry.Space.thickeningRetractionRingMap_comp_restriction B S hS hqV hqW hg hiV hV hiW hW hig) :=
  tensorByBaseModuleIsoOfComparisonOfHom_naturality R (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
    (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property) (SheafOfModules.unit _)
    (Stacks.AlgebraicGeometry.Space.retractionCoefficientMap B S hS (p := p) R φ₀.hom) (ModuleCat.ofHom f) _ _
    (Stacks.AlgebraicGeometry.Space.retractionComparisonFamily_add B S hS hiV hV hqV hipV R jV hjβV)
    (Stacks.AlgebraicGeometry.Space.retractionComparisonFamily_smul B S hS hiV hV hqV hipV jV hjβV hpbV hjsV) _
    (Stacks.AlgebraicGeometry.Space.retractionComparisonFamily_add B S hS hiW hW hqW hipW R jW hjβW)
    (Stacks.AlgebraicGeometry.Space.retractionComparisonFamily_smul B S hS hiW hW hqW hipW jW hjβW hpbW hjsW) _
    (Stacks.AlgebraicGeometry.Space.generate_isAffine_chart_mem B S hS X)
    (fun U hU => (bijective_comparisonApp_iff R (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
      (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property) (SheafOfModules.unit _)
      (Stacks.AlgebraicGeometry.Space.retractionCoefficientMap B S hS (p := p) R φ₀.hom) (ModuleCat.of R M) _ _ _ _ (op U)).mpr
      (Stacks.AlgebraicGeometry.Space.bijective_retractionComparison hiV hV hipV hpbV hβτV jV hjβV hjsV hjinjV hjkerV U hU))
    (fun U hU => (bijective_comparisonApp_iff R (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
      (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property) (SheafOfModules.unit _)
      (Stacks.AlgebraicGeometry.Space.retractionCoefficientMap B S hS (p := p) R φ₀.hom) (ModuleCat.of R N) _ _ _ _ (op U)).mpr
      (Stacks.AlgebraicGeometry.Space.bijective_retractionComparison hiW hW hipW hpbW hβτW jW hjβW hjsW hjinjW hjkerW U hU))
    (Stacks.AlgebraicGeometry.Space.retractionComparisonFamily_naturality B S hS hqV hqW hg hiV hV hiW hW hig hgp hipV hipW R
      jV hjβV jW hjβW f hje)

include hig hgp hje in
/-- **The identification `q_* 𝒪_{X'} ≅ 𝒪_X[𝒪_X ⊗_R M]` is natural**: under the identifications for
`X'_V` and `X'_W`, the ring map `q_{V*} 𝒪_{X'_V} ⟶ q_{W*} 𝒪_{X'_W}` of `g` is the map
`𝒪_X[𝒪_X ⊗_R M] ⟶ 𝒪_X[𝒪_X ⊗_R N]` induced by `𝒪_X ⊗_R f`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.thickeningRetractionRingIso_naturality :
    Stacks.AlgebraicGeometry.Space.thickeningRetractionRingMap B S hS hqV hqW hg ≫
        (Stacks.AlgebraicGeometry.Space.thickeningRetractionRingIso hiW hW hipW hpbW hβτW jW hjβW hjsW hjinjW hjkerW hjsqW).hom =
      (Stacks.AlgebraicGeometry.Space.thickeningRetractionRingIso hiV hV hipV hpbV hβτV jV hjβV hjsV hjinjV hjkerV hjsqV).hom ≫
        Stacks.Deformation.ComplexLift.sqZeroExtSheafAnySiteMap
          ((tensorByBaseModuleOfHom R (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
            (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property) (SheafOfModules.unit _)
            (Stacks.AlgebraicGeometry.Space.retractionCoefficientMap B S hS (p := p) R φ₀.hom)).map (ModuleCat.ofHom f)) := by
  have hI := Stacks.AlgebraicGeometry.Space.retractionIdealIso_naturality B S hS hqV hqW hg hiV hV hiW hW hig hgp hipV hpbV hβτV
    hipW hpbW hβτW R φ₀ jV hjβV hjsV hjinjV hjkerV jW hjβW hjsW hjinjW hjkerW f hje
  have hspl := Stacks.Deformation.ComplexLift.splitSqZeroExtIso_inv_naturality (Stacks.AlgebraicGeometry.Space.thickeningRetractionRingMap B S hS hqV hqW hg)
    (Stacks.AlgebraicGeometry.Space.thickeningRetractionSection_comp_ringMap B S hS hqV hqW hg)
    (Stacks.AlgebraicGeometry.Space.thickeningRetractionRingMap_comp_restriction B S hS hqV hqW hg hiV hV hiW hW hig)
    (Stacks.AlgebraicGeometry.Space.thickeningRetraction_mul_eq_zero hiV hV hipV hpbV hβτV jV hjβV hjsV hjinjV hjkerV hjsqV)
    (Stacks.AlgebraicGeometry.Space.thickeningRetraction_mul_eq_zero hiW hW hipW hpbW hβτW jW hjβW hjsW hjinjW hjkerW hjsqW)
    (Stacks.AlgebraicGeometry.Space.thickeningRetractionSection_comp_restriction B S hS hiV hV hqV)
    (Stacks.AlgebraicGeometry.Space.thickeningRetractionSection_comp_restriction B S hS hiW hW hqW)
  refine (congrArg (Stacks.AlgebraicGeometry.Space.thickeningRetractionRingMap B S hS hqV hqW hg ≫ ·)
    (show (Stacks.AlgebraicGeometry.Space.thickeningRetractionRingIso hiW hW hipW hpbW hβτW jW hjβW hjsW hjinjW hjkerW
      hjsqW).hom = _ ≫ Stacks.Deformation.ComplexLift.sqZeroExtSheafAnySiteMap
        (Stacks.AlgebraicGeometry.Space.retractionIdealIso hiW hW hipW hpbW hβτW jW hjβW hjsW hjinjW hjkerW).inv
      from rfl)).trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ _)
    (show (Stacks.AlgebraicGeometry.Space.thickeningRetractionRingIso hiV hV hipV hpbV hβτV jV hjβV hjsV hjinjV hjkerV
      hjsqV).hom = _ ≫ Stacks.Deformation.ComplexLift.sqZeroExtSheafAnySiteMap
        (Stacks.AlgebraicGeometry.Space.retractionIdealIso hiV hV hipV hpbV hβτV jV hjβV hjsV hjinjV hjkerV).inv from rfl)).symm
  rw [Iso.symm_hom, Iso.symm_hom, ← Category.assoc, hspl, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (Stacks.Deformation.ComplexLift.sqZeroExtSheafAnySiteMap_inv_naturality _ _ _ _ hI)

end Naturality

/-! ### The base change of `Spec k ⟶ Spec k[V] ⟶ Spec k` -/

section SquareZero

open _root_.Stacks.Deformation.Artin Deformation.ComplexLift Stacks.TensorByBaseModule

variable (k : Type u) [CommRing k] (toS : Spec (.of k) ⟶ S) (hk : B.Contains (Spec (.of k)))

/-- **The functions `(0, v)` of `Spec k[V]` are natural in `V`**: `Spec k[W] ⟶ Spec k[V]` pulls
`(0, v)` back to `(0, f v)`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.dualNumbersIdealInclusion_naturality {V W : SiteModule k B} (f : V ⟶ W) (v : V.obj) :
    Stacks.AlgebraicGeometry.Space.dualNumbersIdealInclusion k B S hS toS W (f.hom v) =
      Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (squareZeroOverMap k B S hS toS f)).op
        (Stacks.AlgebraicGeometry.Space.dualNumbersIdealInclusion k B S hS toS V v) := by
  have h := congrArg (fun φ => CommRingCat.Hom.hom φ (TrivSqZeroExt.inr v))
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (TrivSqZeroExt.map f.hom.hom).toRingHom))
  refine Eq.trans ?_ h
  rw [Stacks.AlgebraicGeometry.Space.dualNumbersIdealInclusion_apply]
  exact congrArg (Stacks.AlgebraicGeometry.Space.squareZeroSectionsEquiv k B S hS toS W) (TrivSqZeroExt.map_inr f.hom.hom v).symm

variable {k B S hS toS hk} {V W : SiteModule k B} (f : V ⟶ W)
  (p : X.obj ⟶ yoneda.obj (algebraOver k B S hS toS hk))
  {p'V : X'V.obj ⟶ yoneda.obj (squareZeroOver k B S hS toS V)}
  {τV : squareZeroOver k B S hS toS V ⟶ algebraOver k B S hS toS hk}
  {p'W : X'W.obj ⟶ yoneda.obj (squareZeroOver k B S hS toS W)}
  {τW : squareZeroOver k B S hS toS W ⟶ algebraOver k B S hS toS hk}

include hV hW in
/-- **The structure sheaf `𝒪_X[𝒪_X ⊗_k V]` of the base change `X'_V` of `Spec k[V]` is natural in
`V`** (Stacks 0DLL): for a linear map `f : V ⟶ W` and a morphism `g : X'_W ⟶ X'_V` over `X` and
over `Spec k[W] ⟶ Spec k[V]`, compatible with the sections, the identifications
`q_* 𝒪_{X'} ≅ 𝒪_X[𝒪_X ⊗_k -]` carry the pullback of functions along `g` to the map induced by
`𝒪_X ⊗_k f`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.squareZeroRetractionRingIso_naturality
    (hipV : iV.hom ≫ p'V = p ≫ yoneda.map (squareZeroArrow k B S hS toS hk V))
    (hpbV : IsPullback qV.hom p'V p (yoneda.map τV))
    (hβτV : squareZeroArrow k B S hS toS hk V ≫ τV = 𝟙 _)
    (hipW : iW.hom ≫ p'W = p ≫ yoneda.map (squareZeroArrow k B S hS toS hk W))
    (hpbW : IsPullback qW.hom p'W p (yoneda.map τW))
    (hβτW : squareZeroArrow k B S hS toS hk W ≫ τW = 𝟙 _)
    (hig : iW ≫ g = iV)
    (hgp : g.hom ≫ p'V = p'W ≫ yoneda.map (squareZeroOverMap k B S hS toS f)) :
    (Stacks.AlgebraicGeometry.Space.squareZeroRetractionRingIso hiV hV hipV hpbV hβτV).hom ≫
        Stacks.Deformation.ComplexLift.sqZeroExtSheafAnySiteMap
          ((tensorByBaseModuleOfHom k (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
            (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property) (SheafOfModules.unit _)
            (Stacks.AlgebraicGeometry.Space.squareZeroCoefficientMap k B S hS toS hk p)).map f.hom) =
      Stacks.AlgebraicGeometry.Space.thickeningRetractionRingMap B S hS hqV hqW hg ≫
        (Stacks.AlgebraicGeometry.Space.squareZeroRetractionRingIso hiW hW hipW hpbW hβτW).hom :=
  (Stacks.AlgebraicGeometry.Space.thickeningRetractionRingIso_naturality B S hS hqV hqW (hg := hg) (hiV := hiV) (hV := hV)
    (hiW := hiW) (hW := hW) (hig := hig) (hgp := hgp) (hipV := hipV) (hpbV := hpbV)
    (hβτV := hβτV) (hipW := hipW) (hpbW := hpbW) (hβτW := hβτW) (R := k)
    (φ₀ := Stacks.AlgebraicGeometry.Space.squareZeroBaseIso k B S hS toS hk)
    (jV := Stacks.AlgebraicGeometry.Space.dualNumbersIdealInclusion k B S hS toS V)
    (hjβV := Stacks.AlgebraicGeometry.Space.dualNumbersIdealInclusion_retraction k B S hS toS hk V)
    (hjsV := Stacks.AlgebraicGeometry.Space.dualNumbersIdealInclusion_smul hβτV)
    (hjinjV := Stacks.AlgebraicGeometry.Space.dualNumbersIdealInclusion_injective k B S hS toS V)
    (hjkerV := Stacks.AlgebraicGeometry.Space.dualNumbersIdealInclusion_surjective_ker k B S hS toS hk V)
    (hjsqV := Stacks.AlgebraicGeometry.Space.dualNumbersIdealInclusion_mul k B S hS toS V)
    (jW := Stacks.AlgebraicGeometry.Space.dualNumbersIdealInclusion k B S hS toS W)
    (hjβW := Stacks.AlgebraicGeometry.Space.dualNumbersIdealInclusion_retraction k B S hS toS hk W)
    (hjsW := Stacks.AlgebraicGeometry.Space.dualNumbersIdealInclusion_smul hβτW)
    (hjinjW := Stacks.AlgebraicGeometry.Space.dualNumbersIdealInclusion_injective k B S hS toS W)
    (hjkerW := Stacks.AlgebraicGeometry.Space.dualNumbersIdealInclusion_surjective_ker k B S hS toS hk W)
    (hjsqW := Stacks.AlgebraicGeometry.Space.dualNumbersIdealInclusion_mul k B S hS toS W) (f := f.hom.hom)
    (hje := Stacks.AlgebraicGeometry.Space.dualNumbersIdealInclusion_naturality B S hS k toS f)).symm

section Field

variable {k : Type u} [Field k] {toS : Spec (.of k) ⟶ S} {hk : B.Contains (Spec (.of k))}
  {V W : FGModuleCat.{u} k} (f : V ⟶ W) (p : X.obj ⟶ yoneda.obj (algebraOver k B S hS toS hk))
  {p'V : X'V.obj ⟶ yoneda.obj (squareZeroOver k B S hS toS ((fgSiteModule B hk).obj V))}
  {τV : squareZeroOver k B S hS toS ((fgSiteModule B hk).obj V) ⟶ algebraOver k B S hS toS hk}
  {p'W : X'W.obj ⟶ yoneda.obj (squareZeroOver k B S hS toS ((fgSiteModule B hk).obj W))}
  {τW : squareZeroOver k B S hS toS ((fgSiteModule B hk).obj W) ⟶ algebraOver k B S hS toS hk}

include hV hW in
/-- **`squareZeroRetractionRingIso_naturality` for finite-dimensional `V`, `W`**: the map induced
by `𝒪_X ⊗_k f` is `Deformation.ComplexLift.coefficientRingMap` of the `k`-algebra structure of
`𝒪_X` through `p`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.squareZeroRetractionRingIso_naturality_coefficientRingMap
    (hipV : iV.hom ≫ p'V =
      p ≫ yoneda.map (squareZeroArrow k B S hS toS hk ((fgSiteModule B hk).obj V)))
    (hpbV : IsPullback qV.hom p'V p (yoneda.map τV))
    (hβτV : squareZeroArrow k B S hS toS hk ((fgSiteModule B hk).obj V) ≫ τV = 𝟙 _)
    (hipW : iW.hom ≫ p'W =
      p ≫ yoneda.map (squareZeroArrow k B S hS toS hk ((fgSiteModule B hk).obj W)))
    (hpbW : IsPullback qW.hom p'W p (yoneda.map τW))
    (hβτW : squareZeroArrow k B S hS toS hk ((fgSiteModule B hk).obj W) ≫ τW = 𝟙 _)
    (hig : iW ≫ g = iV)
    (hgp : g.hom ≫ p'V =
      p'W ≫ yoneda.map (squareZeroOverMap k B S hS toS ((fgSiteModule B hk).map f))) :
    (Stacks.AlgebraicGeometry.Space.squareZeroRetractionRingIso hiV hV hipV hpbV hβτV).hom ≫
        Stacks.Deformation.ComplexLift.coefficientRingMap (Stacks.AlgebraicGeometry.Space.squareZeroCoefficientMap k B S hS toS hk p) f =
      Stacks.AlgebraicGeometry.Space.thickeningRetractionRingMap B S hS hqV hqW hg ≫
        (Stacks.AlgebraicGeometry.Space.squareZeroRetractionRingIso hiW hW hipW hpbW hβτW).hom :=
  Stacks.AlgebraicGeometry.Space.squareZeroRetractionRingIso_naturality (hqV := hqV) (hqW := hqW) (hg := hg) (hiV := hiV)
    (hV := hV) (hiW := hiW) (hW := hW) (f := (fgSiteModule B hk).map f) (p := p) hipV hpbV hβτV
    hipW hpbW hβτW hig hgp

end Field

end SquareZero

end Restriction

end AlgebraicGeometry.Space

end
