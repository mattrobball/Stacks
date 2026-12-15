module

public import StacksFrontier.AlgebraicGeometry.TopDegreeCoherentFiniteness.OpenSubscheme
public import StacksFrontier.AlgebraicGeometry.QuasiCoherent.Extend.Finiteness
public import StacksFrontier.AlgebraicGeometry.Duality.DerivedTilde.SchemeCoherentDerivedHom
public import StacksFrontier.AlgebraicGeometry.ProperCohomologyFinite.OverFieldProper
public import StacksFrontier.AlgebraicGeometry.EulerCharIso.Basic

/-!
# Top-degree coherent cohomology of an open subscheme of a proper scheme

Let `Y` be proper over a field `k` of dimension at most `d` and `j : X ⟶ Y` an open immersion.
For a coherent `𝒪_X`-module `F`, `H^d(X, F)` is finite-dimensional: `F` extends to a coherent
module `G` on `Y` ([Stacks, Tag 0G41]), `H^d(Y, G)` is finite-dimensional ([Stacks, Tag 02O6]) and
restriction `H^d(Y, G) ⟶ H^d(X, F)` is onto ([Stacks, Tag 0A3G] clause (2)).
-/

namespace Stacks
@[expose] public noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite _root_.TopologicalSpace

universe u

namespace AlgebraicGeometry.CohomologyScalars
open scoped _root_.AlgebraicGeometry

/-- **Top-degree coherent cohomology of an open subscheme of a proper scheme over a field is
finite-dimensional.** -/
theorem finiteDimensional_top_of_isOpenImmersion_of_isProper (k : Type u) [Field k]
    {X Y : AlgebraicGeometry.Scheme.{u}} (j : X ⟶ Y) [AlgebraicGeometry.IsOpenImmersion j] (g : Y ⟶ AlgebraicGeometry.Spec (.of k)) [AlgebraicGeometry.IsProper g]
    (d : ℕ) (hdim : topologicalKrullDim Y ≤ (d : WithBot ℕ∞)) (F : X.Modules)
    (hF : (Root.SheafOfModules.IsCoherent F)) :
    FiniteDimensional k (cohomologyOverField k (j ≫ g) F d) := by
  have : AlgebraicGeometry.IsLocallyNoetherian Y := AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian g
  have : CompactSpace Y := AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace g
  have : AlgebraicGeometry.IsNoetherian Y := { }
  let U := j.opensRange
  let e := j.isoOpensRange
  have : AlgebraicGeometry.IsLocallyNoetherian X := AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian (j ≫ g)
  let Fopen : U.toScheme.Modules := (AlgebraicGeometry.Scheme.Modules.restrictFunctor e.inv).obj F
  have hFopen : (Root.SheafOfModules.IsCoherent Fopen) := isCoherent_restrict_of_isOpenImmersion e.inv F hF
  obtain ⟨_, _⟩ :=
    Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent Fopen
  obtain ⟨G, hGqc, hGft, ⟨eG⟩⟩ :=
    exists_extension_of_isQuasicoherent_isFiniteType U (NoetherianSpace.isCompact _) Fopen
  have : (Root.SheafOfModules.IsCoherent G) :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isQuasicoherent_of_isFiniteType G
  have : FiniteDimensional k (cohomologyOverField k g G d) :=
    finiteDimensional_cohomologyOverField_of_isProper k g G d
  have hres := finiteDimensional_cohomologyOverField_restrict' k j g d hdim G
  let iso : (AlgebraicGeometry.Scheme.Modules.restrictFunctor j).obj G ≅ F :=
    (restrictFunctorIsoRange j).symm.app G ≪≫
      (AlgebraicGeometry.Scheme.Modules.restrictFunctor e.hom).mapIso eG ≪≫
      ((AlgebraicGeometry.Scheme.Modules.restrictFunctorComp e.hom e.inv).app F).symm ≪≫
      (AlgebraicGeometry.Scheme.Modules.restrictFunctorCongr e.hom_inv_id).app F ≪≫
      AlgebraicGeometry.Scheme.Modules.restrictFunctorId.app F
  exact (cohomologyOverFieldIso k (j ≫ g) iso d).toLinearEquiv.finiteDimensional

end AlgebraicGeometry.CohomologyScalars

end
end Stacks
