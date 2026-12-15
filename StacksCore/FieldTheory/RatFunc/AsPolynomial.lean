module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
import StacksCore.Tactic.StacksAttribute

/-! # Rational function field — Stacks links -/

@[expose] public section

namespace Stacks
add_to_stacks 09G1 "transcendental case" RatFunc.algEquivOfTranscendental

namespace RatFunc
open scoped _root_.RatFunc

@[simp] theorem num_X_pow (F : Type*) [Field F] (n : ℕ) : (RatFunc.X ^ n).num (K := F) = .X ^ n := by
  rw [RatFunc.X, ← map_pow, RatFunc.num_algebraMap]

@[simp] theorem denom_X_pow (F : Type*) [Field F] (n : ℕ) : (RatFunc.X ^ n).denom (K := F) = 1 := by
  rw [RatFunc.X, ← map_pow, RatFunc.denom_algebraMap]

end RatFunc
end Stacks
