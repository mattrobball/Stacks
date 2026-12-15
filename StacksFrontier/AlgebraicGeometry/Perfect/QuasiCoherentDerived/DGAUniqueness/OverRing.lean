module

public import StacksFrontier.AlgebraicGeometry.Perfect.QuasiCoherentDerived.DGAModel
public import StacksFrontier.CategoryTheory.Sites.Modules.TensorWithComplexOverRing.CompactGeneratorEquivalence
public import StacksFrontier.CategoryTheory.Sites.Modules.TensorWithComplexOverRing.QuasicoherentImage
public import StacksFrontier.CategoryTheory.Sites.Modules.TensorWithComplexOverRing.Linear
public import StacksFrontier.Topology.Sheaves.Cohomology.MayerVietoris.PowerTorsionGlobalSection
public import StacksFrontier.CategoryTheory.Sites.Modules.ComplexesDGCategoryBaseRing

/-!
# The construction of Tag 09M5 over a base ring

Let `X` be a quasi-compact and quasi-separated scheme over a ring `R`, i.e. with a morphism
`X ⟶ Spec R`. Then the sheaves of `𝒪_X`-modules are `R`-linear: a scalar acts through its image
in `Γ(X, 𝒪_X)`, which is the datum of a sheaf of `R`-algebras on `𝒪_X` as in Tag 0CS6.
For a K-injective complex `K` of `𝒪_X`-modules representing a perfect generator of
`D_QCoh(𝒪_X)`, the endomorphism differential graded algebra `E = Hom_{Comp^dg(𝒪_X)}(K, K)` is
then a differential graded `R`-algebra, and the construction of the proof of Tag 09M5 gives the
equivalence

`- ⊗_E^𝐋 K : D(E, d) ⥤ D_QCoh(𝒪_X)`,

which is `R`-linear and, through the sign-twisted identity, exact.

## Main definitions

* `AlgebraicGeometry.overRingHom`: the ring map `R → Γ(X, 𝒪_X)` of a scheme over `R`, read as
  global sections of the structure sheaf of the site of opens.
* `AlgebraicGeometry.overRingLinear`, `AlgebraicGeometry.overRingScalarSections`: the resulting
  `R`-linear structure on `𝒪_X`-modules, with its scalars being sections of `𝒪_X`.
* `AlgebraicGeometry.overRingLinearModules`: the same `R`-linear structure on `X.Modules`.
* `AlgebraicGeometry.IsPerfectGeneratorRepresentative`: `K` is K-injective and represents a perfect
  generator of `D_QCoh(𝒪_X)`.
* `AlgebraicGeometry.dgaModelEquivalence`: the equivalence `D(E, d) ≌ D_QCoh(𝒪_X)` of the
  construction, at the standard model of `D(𝒪_X)`.

## Main results

* `AlgebraicGeometry.dgaModelEquivalence_functor_linear`: it is `R`-linear.
* `AlgebraicGeometry.dgaModelEquivalence_functor_isTriangulated`: it is exact.

## References

* [Stacks Project, Tag 09M5](https://stacks.math.columbia.edu/tag/09M5)
* [Stacks Project, Tag 09SU](https://stacks.math.columbia.edu/tag/09SU)
* [Stacks Project, Tag 0CS6](https://stacks.math.columbia.edu/tag/0CS6)
-/

attribute [local instance] Stacks.AlgebraicGeometry.RingedSite.tensorWEqualsLocallyBijective
attribute [local instance] Stacks.AlgebraicGeometry.isClosedUnderIsomorphisms_qcohDerivedProperty
attribute [local instance] Stacks.AlgebraicGeometry.isTriangulated_qcohDerivedProperty
attribute [local instance] Stacks.Sites.FibredCategory.hasSheafify_addCommGrpCat

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open Stacks.Duality.CompactBoundedness _root_.Stacks.StacksDraft.DerivedModel

namespace AlgebraicGeometry

universe u

/-- The scheme read as a ringed site. -/
local notation "𝒮" X => Stacks.AlgebraicGeometry.ReflexiveModules.schemeRingedSite X

variable {X : Scheme.{u}} {R : CommRingCat.{u}} (f : X ⟶ Spec R)

/-- The structure map of a scheme over `R` on global sections: `R ≅ Γ(Spec R, 𝒪) → Γ(X, 𝒪_X)`,
read as a compatible family of sections of the structure sheaf of the site of opens of `X`. -/
def _root_.Stacks.AlgebraicGeometry.overRingHom : R →+* ↥(Stacks.Cohomology.SiteModules.GlobalSectionRing
    (Stacks.SheafOfModules.Tensor.ringSheaf (𝒮 X).O)) :=
  (@Stacks.ExtensionByZero.globalScalarHom _ (Stacks.SheafOfModules.Tensor.ringSheaf (𝒮 X).O)
    (fun U => Stacks.AlgebraicGeometry.RingedSite.ringSheafSectionsIsMulCommutative (𝒮 X) U)).comp
    ((Scheme.ΓSpecIso R).inv ≫ f.appTop).hom

/-- The `R`-linear structure on `𝒪_X`-modules of a scheme over `R`: a scalar acts through its
image in `Γ(X, 𝒪_X)`. -/
@[instance_reducible]
def _root_.Stacks.AlgebraicGeometry.overRingLinear : Linear R (Stacks.AlgebraicGeometry.RingedSite.TensorModO.{u, u, u, u, u} (𝒮 X)) :=
  Stacks.CategoryTheory.Linear.ofRingHom (Stacks.AlgebraicGeometry.overRingHom f)

/-- The scalars of `overRingLinear` act by multiplication by sections of `𝒪_X`: they are the
datum of a sheaf of `R`-algebras on `𝒪_X`. -/
@[instance_reducible]
def _root_.Stacks.AlgebraicGeometry.overRingScalarSections :
    letI := Stacks.AlgebraicGeometry.overRingLinear f
    Stacks.AlgebraicGeometry.RingedSite.ScalarSections.{u, u, u, u, u, u} (𝒮 X) R :=
  letI := Stacks.AlgebraicGeometry.overRingLinear f
  { scalarSection r U := (Stacks.AlgebraicGeometry.overRingHom f r).val U
    smul_app r P Q g U y := by
      change ((Stacks.Cohomology.SiteModules.globalSmul
        (Stacks.SheafOfModules.Tensor.ringSheaf (𝒮 X).O) (Stacks.AlgebraicGeometry.overRingHom f r) P ≫ g).val.app U) y = _
      rw [SheafOfModules.comp_val, PresheafOfModules.comp_app]
      change (g.val.app U) ((Stacks.Cohomology.SiteModules.globalSmul
        (Stacks.SheafOfModules.Tensor.ringSheaf (𝒮 X).O) (Stacks.AlgebraicGeometry.overRingHom f r) P).val.app U y) = _
      rw [Stacks.Cohomology.SiteModules.globalSmul_app]
      exact map_smul (g.val.app U).hom _ y }

/-- The `R`-linear structure on `X.Modules` of a scheme over `R`. -/
@[instance_reducible]
def _root_.Stacks.AlgebraicGeometry.overRingLinearModules : Linear R X.Modules :=
  Stacks.AlgebraicGeometry.overRingLinear f

/-! ### The construction of Tag 09M5 over the base ring -/

section Construction

variable (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X]
  (R : Type u) [CommRing R] [Linear R (Stacks.AlgebraicGeometry.RingedSite.TensorModO.{u, u, u, u, u} (𝒮 X))]
  [Stacks.AlgebraicGeometry.RingedSite.ScalarSections.{u, u, u, u, u, u} (𝒮 X) R]
  (K : CochainComplex (Stacks.AlgebraicGeometry.RingedSite.ModO.{u, u, u, u} (𝒮 X)) ℤ)

/-- The hypotheses of the construction of Tag 09M5 on a complex `K`: it is K-injective (as the
complex `liftComplex K` that the endomorphism algebra is formed from), and it represents a perfect
generator of `D_QCoh(𝒪_X)`. -/
structure _root_.Stacks.AlgebraicGeometry.IsPerfectGeneratorRepresentative : Prop where
  isKInjective : (Stacks.AlgebraicGeometry.RingedSite.liftComplex.{u, u, u, u, u} (𝒮 X) K).IsKInjective
  isPerfect : IsPerfectStd (show Dstd X from
    (Stacks.AlgebraicGeometry.stdQ X).obj (Stacks.AlgebraicGeometry.RingedSite.liftComplex.{u, u, u, u, u} (𝒮 X) K))
  generates : ∀ L : Stacks.AlgebraicGeometry.stdDerived X, Stacks.AlgebraicGeometry.qcohDerivedProperty X L →
    (∀ (n : ℤ) (g : ((Stacks.AlgebraicGeometry.stdQ X).obj (Stacks.AlgebraicGeometry.RingedSite.liftComplex.{u, u, u, u, u} (𝒮 X) K))⟦n⟧ ⟶ L),
      g = 0) → IsZero L

variable {X K}

omit [CompactSpace X] [QuasiSeparatedSpace X] in
/-- `D_QCoh(𝒪_X)` is closed under direct sums. -/
theorem _root_.Stacks.AlgebraicGeometry.qcohDerivedProperty_sum : ∀ {ι : Type u} (Z : ι → Stacks.AlgebraicGeometry.stdDerived X) (c : Cofan Z),
    IsColimit c → (∀ i, Stacks.AlgebraicGeometry.qcohDerivedProperty X (Z i)) → Stacks.AlgebraicGeometry.qcohDerivedProperty X c.pt :=
  fun Z c hc hZ =>
    Stacks.AlgebraicGeometry.RingedSite.derivedCategoryB_prop_of_isColimit.{u, u, u, u, u} (𝒮 X)
      (SheafOfModules.isQuasicoherent X.ringCatSheaf) (Stacks.AlgebraicGeometry.isWeakSerre_isQuasicoherent X)
      (fun M hM => Stacks.AlgebraicGeometry.QuasicoherentColimits.isQuasicoherent_of_isColimit
        (fun i => hM i.as) (coproductIsCoproduct M)) Z c hc hZ

omit [CompactSpace X] [QuasiSeparatedSpace X] in
/-- `K` lies in `D_QCoh(𝒪_X)`. -/
theorem _root_.Stacks.AlgebraicGeometry.IsPerfectGeneratorRepresentative.mem (hK : Stacks.AlgebraicGeometry.IsPerfectGeneratorRepresentative X K) :
    Stacks.AlgebraicGeometry.qcohDerivedProperty X ((Stacks.AlgebraicGeometry.stdQ X).obj (Stacks.AlgebraicGeometry.RingedSite.liftComplex.{u, u, u, u, u} (𝒮 X) K)) :=
  isQuasicoherent_of_isPerfectStd _ hK.isPerfect

omit [CompactSpace X] [QuasiSeparatedSpace X] in
/-- `- ⊗_E^𝐋 K` lands in `D_QCoh(𝒪_X)` (Tag 09M3 over `R`). -/
theorem _root_.Stacks.AlgebraicGeometry.IsPerfectGeneratorRepresentative.tensor_mem (hK : Stacks.AlgebraicGeometry.IsPerfectGeneratorRepresentative X K)
    (M : Stacks.DifferentialGradedModule.derivedCategory.{u, u, u}
      (Stacks.AlgebraicGeometry.RingedSite.Rep.{u, u, u, u, u, u} (𝒮 X) R K).algebra) :
    Stacks.AlgebraicGeometry.qcohDerivedProperty X
      ((Stacks.AlgebraicGeometry.RingedSite.tensorWithComplexDerived.{u, u, u, u, u, u} (𝒮 X) R K).obj M) := by
  have hK' : Stacks.AlgebraicGeometry.RingedSite.tensorModOQuasicoherentDerived.{u, u, u, u, u} (𝒮 X)
      ((Stacks.AlgebraicGeometry.stdQ X).obj (Stacks.AlgebraicGeometry.RingedSite.liftComplex.{u, u, u, u, u} (𝒮 X) K)) := by
    rw [Stacks.AlgebraicGeometry.RingedSite.tensorModOQuasicoherentDerived,
      Stacks.AlgebraicGeometry.RingedSite.tensorModOQuasicoherent_schemeRingedSite_eq X]
    exact hK.mem
  exact Stacks.AlgebraicGeometry.RingedSite.derivedCategoryB_isQuasicoherent_tensorWithComplexDerived_obj_schemeOver X R K
    hK' M

/-- `K` is a compact object of `D_QCoh(𝒪_X)` (Tag 09M1). -/
theorem _root_.Stacks.AlgebraicGeometry.IsPerfectGeneratorRepresentative.isCompactObject
    (hK : Stacks.AlgebraicGeometry.IsPerfectGeneratorRepresentative X K) :
    Stacks.CategoryTheory.IsCompactObject.{u} (⟨(Stacks.AlgebraicGeometry.stdQ X).obj (Stacks.AlgebraicGeometry.RingedSite.liftComplex.{u, u, u, u, u} (𝒮 X) K), hK.mem⟩ :
      (Stacks.AlgebraicGeometry.qcohDerivedProperty X).FullSubcategory) :=
  Stacks.AlgebraicGeometry.isCompactObject_stdDerived X _ hK.isPerfect hK.mem

/-- The equivalence of the construction of Tag 09M5, over `R`: `- ⊗_E^𝐋 K : D(E, d) ≌
D_QCoh(𝒪_X)` for the endomorphism differential graded `R`-algebra `E` of `K`, at the standard
model of `D(𝒪_X)`. Its functor is `- ⊗_E^𝐋 K` (followed by the sign-twisted identity of `D(𝒪_X)`,
which is the identity on objects and morphisms and only changes the commutation with the shift). -/
def _root_.Stacks.AlgebraicGeometry.dgaModelEquivalence (hK : Stacks.AlgebraicGeometry.IsPerfectGeneratorRepresentative X K) :
    Stacks.DifferentialGradedModule.derivedCategory.{u, u, u}
        (Stacks.AlgebraicGeometry.RingedSite.Rep.{u, u, u, u, u, u} (𝒮 X) R K).algebra ≌
      (Stacks.AlgebraicGeometry.qcohDerivedProperty X).FullSubcategory :=
  haveI := hK.isKInjective
  Stacks.AlgebraicGeometry.RingedSite.tensorWithComplexDerivedLiftEquivalenceOver.{u, u, u, u, u, u} (𝒮 X) R K
    (Stacks.AlgebraicGeometry.qcohDerivedProperty X) (hK.tensor_mem R) Stacks.AlgebraicGeometry.qcohDerivedProperty_sum hK.mem hK.isCompactObject
    hK.generates

/-- The functor of `AlgebraicGeometry.dgaModelEquivalence`, followed by the inclusion of
`D_QCoh(𝒪_X)`, is `- ⊗_E^𝐋 K`. -/
theorem _root_.Stacks.AlgebraicGeometry.dgaModelEquivalence_functor_comp_ι (hK : Stacks.AlgebraicGeometry.IsPerfectGeneratorRepresentative X K) :
    (Stacks.AlgebraicGeometry.dgaModelEquivalence R hK).functor ⋙ (Stacks.AlgebraicGeometry.qcohDerivedProperty X).ι =
      Stacks.AlgebraicGeometry.RingedSite.tensorWithComplexDerived.{u, u, u, u, u, u} (𝒮 X) R K :=
  rfl



section Triangulated

attribute [local instance 10000] Stacks.DifferentialGradedModule.instPretriangulatedHomotopyCategory

/-- The functor of the equivalence of the construction commutes with the translations, as
`- ⊗_E^𝐋 K` followed by the sign-twisted identity of `D(𝒪_X)`. -/
instance _root_.Stacks.AlgebraicGeometry.dgaModelEquivalence_functor_commShift (hK : Stacks.AlgebraicGeometry.IsPerfectGeneratorRepresentative X K) :
    (Stacks.AlgebraicGeometry.dgaModelEquivalence R hK).functor.CommShift ℤ := by
  haveI := hK.isKInjective
  exact (inferInstance : (Stacks.AlgebraicGeometry.RingedSite.tensorWithComplexDerivedLiftTwistOver.{u, u, u, u, u, u} (𝒮 X)
    R K (Stacks.AlgebraicGeometry.qcohDerivedProperty X) (hK.tensor_mem R)).CommShift ℤ)

/-- The functor of the equivalence of the construction is exact. -/
instance _root_.Stacks.AlgebraicGeometry.dgaModelEquivalence_functor_isTriangulated (hK : Stacks.AlgebraicGeometry.IsPerfectGeneratorRepresentative X K) :
    (Stacks.AlgebraicGeometry.dgaModelEquivalence R hK).functor.IsTriangulated := by
  have := hK.isKInjective
  exact (inferInstance : (Stacks.AlgebraicGeometry.RingedSite.tensorWithComplexDerivedLiftTwistOver.{u, u, u, u, u, u} (𝒮 X)
    R K (Stacks.AlgebraicGeometry.qcohDerivedProperty X) (hK.tensor_mem R)).IsTriangulated)

end Triangulated

/-- The functor of the equivalence of the construction is `R`-linear. -/
theorem _root_.Stacks.AlgebraicGeometry.dgaModelEquivalence_functor_linear (hK : Stacks.AlgebraicGeometry.IsPerfectGeneratorRepresentative X K) :
    (Stacks.AlgebraicGeometry.dgaModelEquivalence R hK).functor.Linear R where
  map_smul g r := ObjectProperty.hom_ext _
    ((Stacks.AlgebraicGeometry.RingedSite.tensorWithComplexDerived.{u, u, u, u, u, u} (𝒮 X) R K).map_smul r g)

end Construction

end AlgebraicGeometry

end
