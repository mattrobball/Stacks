module

public import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# The points of an affine scheme as the primes of its ring of global functions

An affine scheme `X` is isomorphic to `Spec Γ(X, ⊤)` by `AlgebraicGeometry.Scheme.isoSpec`, so its
points are the prime ideals of `Γ(X, ⊤)` and a morphism of affine schemes is, on points,
contraction of primes along the induced map of rings of global functions. This file records that
equivalence and its naturality.

## Main definitions

* `AlgebraicGeometry.Scheme.carrierEquivPrimeSpectrum`: the points of an affine scheme are the
  primes of its ring of global functions.

## Main results

* `AlgebraicGeometry.Scheme.carrierEquivPrimeSpectrum_naturality`: on points, a morphism of affine
  schemes is contraction along the induced map of rings of global functions.
-/

namespace Stacks
@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry
open scoped _root_.AlgebraicGeometry

/-- **The points of an affine scheme are the primes of its ring of global functions.** -/
def Scheme.carrierEquivPrimeSpectrum (X : AlgebraicGeometry.Scheme.{u}) [AlgebraicGeometry.IsAffine X] :
    X ≃ PrimeSpectrum Γ(X, ⊤) where
  toFun x := X.isoSpec.hom.base x
  invFun p := X.isoSpec.inv.base p
  left_inv x := congrArg (fun k : X ⟶ X => k.base x) X.isoSpec.hom_inv_id
  right_inv p := congrArg (fun k : AlgebraicGeometry.Spec Γ(X, ⊤) ⟶ AlgebraicGeometry.Spec Γ(X, ⊤) => k.base p) X.isoSpec.inv_hom_id

/-- The prime of `Γ(X, ⊤)` corresponding to a point `x` of an affine scheme `X` is the image of `x`
under `X.isoSpec`. -/
@[simp]
theorem Scheme.carrierEquivPrimeSpectrum_apply (X : AlgebraicGeometry.Scheme.{u}) [AlgebraicGeometry.IsAffine X] (x : X) :
    (carrierEquivPrimeSpectrum X x) = X.isoSpec.hom.base x :=
  rfl

/-- On points, a morphism of affine schemes is contraction of prime ideals along the induced map
of rings of global functions. -/
theorem Scheme.carrierEquivPrimeSpectrum_naturality {X Y : AlgebraicGeometry.Scheme.{u}} [AlgebraicGeometry.IsAffine X] [AlgebraicGeometry.IsAffine Y]
    (f : X ⟶ Y) (x : X) :
    (carrierEquivPrimeSpectrum Y (f.base x)) =
      PrimeSpectrum.comap f.appTop.hom ((carrierEquivPrimeSpectrum X x)) :=
  (congrArg (fun k : X ⟶ AlgebraicGeometry.Spec Γ(Y, ⊤) => k.base x) (AlgebraicGeometry.Scheme.isoSpec_hom_naturality f)).symm

end AlgebraicGeometry

end

end
end Stacks
