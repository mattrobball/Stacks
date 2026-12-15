module

public import Mathlib.FieldTheory.MvRatFunc.Rank
public import StacksCore.FieldTheory.MvRatFunc.Basic

/-! # Dimension of `MvRatFunc` -/

@[expose] public section

namespace Stacks
open Cardinal

namespace MvRatFunc
open scoped _root_.MvRatFunc

@[stacks 0BU1]
theorem not_moduleFinite (F σ : Type*) [Field F] [Nonempty σ] :
    ¬Module.Finite F (MvRatFunc σ F) := by
  rw [← Module.rank_lt_aleph0_iff, MvRatFunc.rank_eq_max_lift]
  simp

end MvRatFunc
end Stacks
