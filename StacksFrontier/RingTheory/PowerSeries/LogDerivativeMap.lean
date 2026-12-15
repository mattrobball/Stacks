module

public import StacksFrontier.RingTheory.PowerSeries.LogDerivative

/-!
# The logarithmic derivative under a change of coefficients

A ring homomorphism `φ : R → S` commutes with the derivative of formal power series, with the
inverse `invOfUnit _ 1` of a series with constant coefficient `1`, and hence with the logarithmic
derivative `T · u' · u⁻¹`.

## Main results

* `PowerSeries.derivative_map`: `(φ u)' = φ (u')`.
* `PowerSeries.map_invOfUnit_one`: `φ (u⁻¹) = (φ u)⁻¹` for `u` with constant coefficient `1`.
* `PowerSeries.map_logDerivative`: `φ (T u' / u) = T (φ u)' / φ u`.
-/

namespace Stacks
@[expose] public section

namespace PowerSeries
open scoped _root_.PowerSeries

variable {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)

/-- The derivative commutes with a change of coefficients. -/
theorem derivative_map (u : R⟦X⟧) : d⁄dX (PowerSeries.map φ u) = PowerSeries.map φ (d⁄dX u) := by
  ext n
  simp [PowerSeries.coeff_derivative]

/-- The inverse of a series with constant coefficient `1` commutes with a change of
coefficients. -/
theorem map_invOfUnit_one {u : R⟦X⟧} (hu : PowerSeries.constantCoeff u = 1) :
    PowerSeries.map φ (PowerSeries.invOfUnit u 1) = PowerSeries.invOfUnit (PowerSeries.map φ u) 1 := by
  have hu' : PowerSeries.constantCoeff (PowerSeries.map φ u) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, hu,
      map_one]
  calc PowerSeries.map φ (PowerSeries.invOfUnit u 1)
      = PowerSeries.map φ (PowerSeries.invOfUnit u 1) * (PowerSeries.map φ u * PowerSeries.invOfUnit (PowerSeries.map φ u) 1) := by
        rw [mul_invOfUnit_one hu', mul_one]
    _ = (PowerSeries.map φ u * PowerSeries.map φ (PowerSeries.invOfUnit u 1)) * PowerSeries.invOfUnit (PowerSeries.map φ u) 1 := by ring
    _ = PowerSeries.invOfUnit (PowerSeries.map φ u) 1 := by rw [← map_mul, mul_invOfUnit_one hu, map_one, one_mul]

/-- The logarithmic derivative commutes with a change of coefficients. -/
theorem map_logDerivative {u : R⟦X⟧} (hu : PowerSeries.constantCoeff u = 1) :
    PowerSeries.map φ (logDerivative u) = logDerivative (PowerSeries.map φ u) := by
  rw [logDerivative, logDerivative, map_mul, map_mul, PowerSeries.map_X, derivative_map,
    map_invOfUnit_one φ hu]

end PowerSeries

end
end Stacks
