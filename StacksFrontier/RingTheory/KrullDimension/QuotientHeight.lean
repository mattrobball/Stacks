module

public import Mathlib.RingTheory.Ideal.Height

/-!
# The dimension of a proper quotient of a local ring

A proper quotient `S ⧸ I` of a local ring is again local, with maximal ideal the image of `𝔪_S`,
so its Krull dimension is the height of that image.

## Main results

* `IsLocalRing.ringKrullDim_quotient_eq_height_map_maximalIdeal`: for a proper ideal `I` of a
  local ring `S`, the Krull dimension of `S ⧸ I` is the height of the image of `𝔪_S`.
-/

namespace Stacks
@[expose] public section

namespace IsLocalRing
open scoped _root_.IsLocalRing

/-- The Krull dimension of a proper quotient of a local ring is the height of the image of the
maximal ideal. -/
lemma ringKrullDim_quotient_eq_height_map_maximalIdeal {S : Type*} [CommRing S]
    [IsLocalRing S] {I : Ideal S} (h : I ≠ ⊤) :
    ringKrullDim (S ⧸ I) = ((_root_.IsLocalRing.maximalIdeal S).map (Ideal.Quotient.mk I)).height := by
  have : Nontrivial (S ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr h
  have : IsLocalRing (S ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
  rw [_root_.IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective,
    _root_.IsLocalRing.maximalIdeal_height_eq_ringKrullDim]

end IsLocalRing

end
end Stacks
