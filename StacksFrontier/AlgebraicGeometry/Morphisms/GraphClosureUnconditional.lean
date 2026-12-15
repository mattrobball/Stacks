module
public import StacksFrontier.AlgebraicGeometry.Morphisms.GraphClosure
import all StacksFrontier.AlgebraicGeometry.Morphisms.GraphClosure

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# GraphClosureUnconditional

Stronger forms of declarations of `StacksFrontier.AlgebraicGeometry.Morphisms.GraphClosure`,
stated as
separate declarations beside the ones there: over more general coefficient universes, or with
inputs that are carried there as hypotheses discharged, together with the new results built on
them.
-/

namespace Stacks
@[expose] public noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.TopologicalSpace

universe u

namespace AlgebraicGeometry
open scoped _root_.AlgebraicGeometry

namespace GraphClosure

variable {X S P : AlgebraicGeometry.Scheme.{u}} (sX : X ⟶ S) (q : P ⟶ S) (U : X.Opens) (g : U.toScheme ⟶ P)
  (hg : g ≫ q = U.ι ≫ sX)

/-- The graphGeneral `U ⟶ X ×_S P` of a morphism `g : U ⟶ P` over `S`. -/
def graphGeneral : U.toScheme ⟶ Limits.pullback sX q :=
  pullback.lift U.ι g hg.symm

/-- The graphGeneral morphism is quasi-compact as soon as the open immersion of `U` is and `q` is
quasi-separated: the graphGeneral is a section of `X ×_S P ⟶ X` over `U`. -/
instance quasiCompact_graph [AlgebraicGeometry.QuasiCompact U.ι] [AlgebraicGeometry.QuasiSeparated q] :
    AlgebraicGeometry.QuasiCompact (graphGeneral sX q U g hg) := by
  have : AlgebraicGeometry.QuasiCompact (graphGeneral sX q U g hg ≫ pullback.fst sX q) := by
    rw [graphGeneral, pullback.lift_fst]
    infer_instance
  exact AlgebraicGeometry.QuasiCompact.of_comp (graphGeneral sX q U g hg) (pullback.fst sX q)

end GraphClosure

end AlgebraicGeometry

end
end Stacks
