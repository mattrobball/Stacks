module

public import StacksFrontier.AlgebraicGeometry.ProjectiveLineCube.Chart
public import StacksFrontier.AlgebraicGeometry.SectionDivision.TripleTensor
public import StacksFrontier.AlgebraicGeometry.SectionDivision.Pullback
public import StacksFrontier.AlgebraicGeometry.SectionDivision.Trivialization

/-!
# Triquadratic forms on a product of three projective lines

On `P = S × ℙ¹ × ℙ¹ × ℙ¹` let `𝓗ᵢ = prᵢ^*𝒪(1)` with coordinate sections `prᵢ^*T₀`, `prᵢ^*T₁`.
The module `𝓗ᵢ ⊗ 𝓗ᵢ` has the three quadratic monomials `m₀ = T₀ ⊗ T₀`, `m₁ = T₀ ⊗ T₁`,
`m₂ = T₁ ⊗ T₁`, so integer arrays `a : Fin 3 → Fin 3 → ℤ` give *biquadratic forms*
`∑ a i j · mᵢ ⊗ mⱼ`, global sections of `M = 𝓗₀² ⊗ 𝓗₁²`. Three of them, `A, B, C`, together with
the coordinates `z₀, z₁` of the third factor, give the *triquadratic form*

`F = A z₀² + B z₀ z₁ + C z₁²`,

a global section of `𝒪(2, 2, 2) = (M ⊗ 𝓗₂) ⊗ 𝓗₂`.

On the chart `V_c = ⋂ᵢ prᵢ⁻¹ D₊(T_{c i})` the frame `T_{c 0}² ⊗ T_{c 1}² ⊗ T_{c 2} ⊗ T_{c 2}`
does not vanish, and the ratio of `F` to it is the dehomogenization of `F`: if `a, b, c` are the
ratios of `A, B, C` to the frame `T_{c 0}² ⊗ T_{c 1}²` of `M` (themselves the dehomogenized
biquadratic polynomials in the first two chart coordinates `x₀, x₁`), the ratio of `F` is
`a x₂^{e₀} + b x₂^{e₁} + c x₂^{e₂}` with `e_k = k` if `c 2 = 0` and `e_k = 2 - k` if `c 2 = 1`.

## Main definitions

* `AlgebraicGeometry.projectiveLineCube.biquadraticModule`, `triquadraticModule`: `M` and
  `(M ⊗ 𝓗₂) ⊗ 𝓗₂`.
* `AlgebraicGeometry.projectiveLineCube.biquadraticSection a`: `∑ a i j · mᵢ ⊗ mⱼ`.
* `AlgebraicGeometry.projectiveLineCube.triquadraticSection A B C`: `A z₀² + B z₀ z₁ + C z₁²`.
* `AlgebraicGeometry.projectiveLineCube.chartFrame c`: the nonvanishing frame on `V_c`.
* `AlgebraicGeometry.projectiveLineCube.biquadraticChartPolynomial a c`: the dehomogenization of
  a biquadratic form on the chart `(c 0, c 1)`.

## Main results

* `AlgebraicGeometry.projectiveLineCube.divBySection_coordinate_chartOpen`: on `V_c` the ratio
  `prᵢ^*T_b / prᵢ^*T_{c i}` is `1` or the `i`-th chart coordinate.
* `AlgebraicGeometry.projectiveLineCube.divBySection_biquadraticSection`: the local equation of a
  biquadratic form is its dehomogenization.
* `AlgebraicGeometry.projectiveLineCube.divBySection_triquadraticSection`: **the local equation
  of `A z₀² + B z₀ z₁ + C z₁²` on `V_c`.**

## Implementation notes

The products of global sections in `triquadraticSection` are
`Stacks.SheafOfModules.tensorSectionsAt` over `⊤`, bracketed as `(A ⊗ zₐ) ⊗ z_b`; this is the
form in which a binary quadratic form with coefficients in `M` is evaluated at the point
`(z₀ : z₁)` of the third factor.

## References

* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 0DSR](https://stacks.math.columbia.edu/tag/0DSR)
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

namespace projectiveLineCube

open _root_.Stacks.AlgebraicGeometry.cubeProduct Stacks.SheafOfModules

variable (S : Scheme.{u})

/-! ### The ratio of two coordinates -/

/-- The ratio `T_b / Tₐ` of two homogeneous coordinates of `ℙ¹_ℤ` on `D₊(Tₐ)`. -/
def _root_.Stacks.AlgebraicGeometry.projectiveLineCube.lineRatio (a b : Fin 2) : Γ(Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse.{u} 1, Stacks.AlgebraicGeometry.projectiveLineBasicOpen.{u} a) :=
  divBySection (X := (Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse.{u} 1).toRingedSpace)
    (Stacks.AlgebraicGeometry.projectiveSpaceAtUniverseTwistingSheaf.{u} 1 1) (Stacks.AlgebraicGeometry.Segre.coordinateSection.{u} 1 a)
    (Stacks.AlgebraicGeometry.projectiveLineBasicOpen_le_nonvanishingOpen a)
    ((Stacks.AlgebraicGeometry.Segre.coordinateSection.{u} 1 b).eval (op (Stacks.AlgebraicGeometry.projectiveLineBasicOpen.{u} a)))

/-- The ratio `Tₐ / Tₐ` is `1`. -/
@[simp]
theorem _root_.Stacks.AlgebraicGeometry.projectiveLineCube.lineRatio_self (a : Fin 2) : Stacks.AlgebraicGeometry.projectiveLineCube.lineRatio.{u} a a = 1 :=
  Stacks.AlgebraicGeometry.divBySection_coordinateSection_self a

/-- The ratio of the other coordinate to `Tₐ` is the coordinate of the chart `D₊(Tₐ)`. -/
theorem _root_.Stacks.AlgebraicGeometry.projectiveLineCube.lineRatio_rev (a : Fin 2) : Stacks.AlgebraicGeometry.projectiveLineCube.lineRatio.{u} a a.rev = Stacks.AlgebraicGeometry.projectiveLineBasicOpenCoordinate a :=
  (Stacks.AlgebraicGeometry.projectiveLineBasicOpenCoordinate_eq_divBySection a).symm

/-- An open contained in `prᵢ⁻¹ D₊(Tₐ)` is contained in the nonvanishing locus of `prᵢ^*Tₐ`. -/
theorem _root_.Stacks.AlgebraicGeometry.projectiveLineCube.le_nonvanishingOpen_coordinate {i : Fin 3} {a : Fin 2} {V : (Stacks.AlgebraicGeometry.projectiveLineCube S).Opens}
    (hV : V ≤ Stacks.AlgebraicGeometry.cubeProduct.proj S _ i ⁻¹ᵁ Stacks.AlgebraicGeometry.projectiveLineBasicOpen.{u} a) :
    V ≤ nonvanishingOpen (X := (Stacks.AlgebraicGeometry.projectiveLineCube S).toRingedSpace) (Stacks.AlgebraicGeometry.projectiveLineCube.lineBundle S i)
      (Stacks.AlgebraicGeometry.projectiveLineCube.coordinate S i a) := by
  rwa [Stacks.AlgebraicGeometry.projectiveLineCube.nonvanishingOpen_coordinate]

/-- **The ratio of two pulled-back coordinates is the pullback of their ratio.** -/
theorem _root_.Stacks.AlgebraicGeometry.projectiveLineCube.divBySection_coordinate {i : Fin 3} (a b : Fin 2) {V : (Stacks.AlgebraicGeometry.projectiveLineCube S).Opens}
    (hV : V ≤ Stacks.AlgebraicGeometry.cubeProduct.proj S _ i ⁻¹ᵁ Stacks.AlgebraicGeometry.projectiveLineBasicOpen.{u} a) :
    divBySection (X := (Stacks.AlgebraicGeometry.projectiveLineCube S).toRingedSpace) (Stacks.AlgebraicGeometry.projectiveLineCube.lineBundle S i) (Stacks.AlgebraicGeometry.projectiveLineCube.coordinate S i a)
        (Stacks.AlgebraicGeometry.projectiveLineCube.le_nonvanishingOpen_coordinate S hV) ((Stacks.AlgebraicGeometry.projectiveLineCube.coordinate S i b).eval (op V)) =
      (Stacks.AlgebraicGeometry.cubeProduct.proj S _ i).appLE (Stacks.AlgebraicGeometry.projectiveLineBasicOpen.{u} a) V hV (Stacks.AlgebraicGeometry.projectiveLineCube.lineRatio a b) := by
  have hV' : V ≤ Stacks.AlgebraicGeometry.cubeProduct.proj S _ i ⁻¹ᵁ nonvanishingOpen
      (X := (Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse.{u} 1).toRingedSpace)
      (Stacks.AlgebraicGeometry.projectiveSpaceAtUniverseTwistingSheaf.{u} 1 1) (Stacks.AlgebraicGeometry.Segre.coordinateSection.{u} 1 a) :=
    hV.trans fun x hx => Stacks.AlgebraicGeometry.projectiveLineBasicOpen_le_nonvanishingOpen a hx
  refine (divBySection_modulePullbackSection (Stacks.AlgebraicGeometry.cubeProduct.proj S _ i)
    (Stacks.AlgebraicGeometry.projectiveSpaceAtUniverseTwistingSheaf.{u} 1 1) (Stacks.AlgebraicGeometry.Segre.coordinateSection.{u} 1 a)
    (Stacks.AlgebraicGeometry.Segre.coordinateSection.{u} 1 b) hV').trans ?_
  have h := Stacks.AlgebraicGeometry.projectiveLineBasicOpen_le_nonvanishingOpen.{u} a
  have h1 := map_divBySection (X := (Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse.{u} 1).toRingedSpace)
    (Stacks.AlgebraicGeometry.projectiveSpaceAtUniverseTwistingSheaf.{u} 1 1) (Stacks.AlgebraicGeometry.Segre.coordinateSection.{u} 1 a) h le_rfl
    ((Stacks.AlgebraicGeometry.Segre.coordinateSection.{u} 1 b).eval (op (nonvanishingOpen
      (X := (Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse.{u} 1).toRingedSpace)
      (Stacks.AlgebraicGeometry.projectiveSpaceAtUniverseTwistingSheaf.{u} 1 1) (Stacks.AlgebraicGeometry.Segre.coordinateSection.{u} 1 a))))
  have h2 := secRestr_sections_eval (X := (Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse.{u} 1).toRingedSpace)
    (Stacks.AlgebraicGeometry.projectiveSpaceAtUniverseTwistingSheaf.{u} 1 1) (Stacks.AlgebraicGeometry.Segre.coordinateSection.{u} 1 b) h
  have h3 := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (Scheme.Hom.map_appLE (Stacks.AlgebraicGeometry.cubeProduct.proj S _ i) hV (homOfLE h).op)) (divBySection
      (X := (Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse.{u} 1).toRingedSpace)
      (Stacks.AlgebraicGeometry.projectiveSpaceAtUniverseTwistingSheaf.{u} 1 1) (Stacks.AlgebraicGeometry.Segre.coordinateSection.{u} 1 a) le_rfl
      ((Stacks.AlgebraicGeometry.Segre.coordinateSection.{u} 1 b).eval (op (nonvanishingOpen
        (X := (Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse.{u} 1).toRingedSpace)
        (Stacks.AlgebraicGeometry.projectiveSpaceAtUniverseTwistingSheaf.{u} 1 1) (Stacks.AlgebraicGeometry.Segre.coordinateSection.{u} 1 a)))))
  refine h3.symm.trans ?_
  simp only [CommRingCat.comp_apply]
  rw [h1, h2]
  rfl

/-- On the chart `V_c`, the ratio `prᵢ^*T_b / prᵢ^*T_{c i}` is `1` for `b = c i` and the `i`-th
chart coordinate otherwise. -/
theorem _root_.Stacks.AlgebraicGeometry.projectiveLineCube.divBySection_coordinate_chartOpen (c : Fin 3 → Fin 2) (i : Fin 3) (b : Fin 2) :
    divBySection (X := (Stacks.AlgebraicGeometry.projectiveLineCube S).toRingedSpace) (Stacks.AlgebraicGeometry.projectiveLineCube.lineBundle S i)
        (Stacks.AlgebraicGeometry.projectiveLineCube.coordinate S i (c i)) (Stacks.AlgebraicGeometry.projectiveLineCube.le_nonvanishingOpen_coordinate S (Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen_le S c i))
        ((Stacks.AlgebraicGeometry.projectiveLineCube.coordinate S i b).eval (op (Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen S c))) =
      if b = c i then 1 else Stacks.AlgebraicGeometry.projectiveLineCube.chartCoordinate S c i := by
  rw [Stacks.AlgebraicGeometry.projectiveLineCube.divBySection_coordinate S (c i) b (Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen_le S c i)]
  split_ifs with h
  · subst h
    rw [Stacks.AlgebraicGeometry.projectiveLineCube.lineRatio_self, map_one]
  · obtain rfl : b = (c i).rev := by
      revert h
      generalize c i = a
      fin_cases a <;> fin_cases b <;> simp
    rw [Stacks.AlgebraicGeometry.projectiveLineCube.lineRatio_rev]
    rfl

/-- `divBySection_coordinate_chartOpen` with the denominator index given up to equality. -/
theorem _root_.Stacks.AlgebraicGeometry.projectiveLineCube.divBySection_coordinate_chartOpen_of_eq (c : Fin 3 → Fin 2) (i : Fin 3) (a b : Fin 2)
    (ha : a = c i)
    (hV : Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen S c ≤ nonvanishingOpen (X := (Stacks.AlgebraicGeometry.projectiveLineCube S).toRingedSpace)
      (Stacks.AlgebraicGeometry.projectiveLineCube.lineBundle S i) (Stacks.AlgebraicGeometry.projectiveLineCube.coordinate S i a)) :
    divBySection (X := (Stacks.AlgebraicGeometry.projectiveLineCube S).toRingedSpace) (Stacks.AlgebraicGeometry.projectiveLineCube.lineBundle S i)
        (Stacks.AlgebraicGeometry.projectiveLineCube.coordinate S i a) hV ((Stacks.AlgebraicGeometry.projectiveLineCube.coordinate S i b).eval (op (Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen S c))) =
      if b = c i then 1 else Stacks.AlgebraicGeometry.projectiveLineCube.chartCoordinate S c i := by
  subst ha
  exact Stacks.AlgebraicGeometry.projectiveLineCube.divBySection_coordinate_chartOpen S c i b

/-! ### Quadratic monomials and triquadratic forms -/

/-- `𝓗ᵢ ⊗ 𝓗ᵢ`. -/
abbrev _root_.Stacks.AlgebraicGeometry.projectiveLineCube.lineBundleSq (i : Fin 3) : (Stacks.AlgebraicGeometry.projectiveLineCube S).Modules :=
  Stacks.AlgebraicGeometry.Scheme.Modules.tensorObj (Stacks.AlgebraicGeometry.projectiveLineCube.lineBundle S i) (Stacks.AlgebraicGeometry.projectiveLineCube.lineBundle S i)

/-- `M = 𝓗₀² ⊗ 𝓗₁²`, the module of biquadratic forms in the first two factors. -/
abbrev _root_.Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticModule : (Stacks.AlgebraicGeometry.projectiveLineCube S).Modules :=
  Stacks.AlgebraicGeometry.Scheme.Modules.tensorObj (Stacks.AlgebraicGeometry.projectiveLineCube.lineBundleSq S 0) (Stacks.AlgebraicGeometry.projectiveLineCube.lineBundleSq S 1)

/-- `M ⊗ 𝓗₂`. -/
abbrev _root_.Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticLinearModule : (Stacks.AlgebraicGeometry.projectiveLineCube S).Modules :=
  Stacks.AlgebraicGeometry.Scheme.Modules.tensorObj (Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticModule S) (Stacks.AlgebraicGeometry.projectiveLineCube.lineBundle S 2)

/-- `𝒪(2, 2, 2) = (M ⊗ 𝓗₂) ⊗ 𝓗₂`, the module of triquadratic forms. -/
abbrev _root_.Stacks.AlgebraicGeometry.projectiveLineCube.triquadraticModule : (Stacks.AlgebraicGeometry.projectiveLineCube S).Modules :=
  Stacks.AlgebraicGeometry.Scheme.Modules.tensorObj (Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticLinearModule S) (Stacks.AlgebraicGeometry.projectiveLineCube.lineBundle S 2)

/-- `𝓗ᵢ ⊗ 𝓗ᵢ` is invertible. -/
instance _root_.Stacks.AlgebraicGeometry.projectiveLineCube.isInvertible_lineBundleSq (i : Fin 3) :
    IsInvertible (Stacks.AlgebraicGeometry.projectiveLineCube S).toRingedSpace.presheaf
      (Stacks.structureSheafRing (Stacks.AlgebraicGeometry.projectiveLineCube S).toRingedSpace).property (Stacks.AlgebraicGeometry.projectiveLineCube.lineBundleSq S i) :=
  tensorProduct_isInvertible _ _ _ _

/-- `M = 𝓗₀² ⊗ 𝓗₁²` is invertible. -/
instance _root_.Stacks.AlgebraicGeometry.projectiveLineCube.isInvertible_biquadraticModule :
    IsInvertible (Stacks.AlgebraicGeometry.projectiveLineCube S).toRingedSpace.presheaf
      (Stacks.structureSheafRing (Stacks.AlgebraicGeometry.projectiveLineCube S).toRingedSpace).property (Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticModule S) :=
  tensorProduct_isInvertible _ _ _ _

/-- `M ⊗ 𝓗₂` is invertible. -/
instance _root_.Stacks.AlgebraicGeometry.projectiveLineCube.isInvertible_biquadraticLinearModule :
    IsInvertible (Stacks.AlgebraicGeometry.projectiveLineCube S).toRingedSpace.presheaf
      (Stacks.structureSheafRing (Stacks.AlgebraicGeometry.projectiveLineCube S).toRingedSpace).property
      (Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticLinearModule S) :=
  tensorProduct_isInvertible _ _ _ _

/-- `𝒪(2, 2, 2) = (M ⊗ 𝓗₂) ⊗ 𝓗₂` is invertible. -/
instance _root_.Stacks.AlgebraicGeometry.projectiveLineCube.isInvertible_triquadraticModule :
    IsInvertible (Stacks.AlgebraicGeometry.projectiveLineCube S).toRingedSpace.presheaf
      (Stacks.structureSheafRing (Stacks.AlgebraicGeometry.projectiveLineCube S).toRingedSpace).property (Stacks.AlgebraicGeometry.projectiveLineCube.triquadraticModule S) :=
  tensorProduct_isInvertible _ _ _ _

/-- `𝒪(2, 2, 2)` is invertible as a sheaf of modules over the scheme `S × ℙ¹ × ℙ¹ × ℙ¹`. -/
instance _root_.Stacks.AlgebraicGeometry.projectiveLineCube.isInvertible_triquadraticModule_algebraicGeometry :
    Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible (Stacks.AlgebraicGeometry.projectiveLineCube S).sheaf.obj
      (Stacks.AlgebraicGeometry.projectiveLineCube S).ringCatSheaf.property (Stacks.AlgebraicGeometry.projectiveLineCube.triquadraticModule S) :=
  (isInvertible_iff_algebraicGeometry _ _ _).mp (Stacks.AlgebraicGeometry.projectiveLineCube.isInvertible_triquadraticModule S)

/-- The first coordinate index of the quadratic monomials `T₀T₀, T₀T₁, T₁T₁`. -/
def _root_.Stacks.AlgebraicGeometry.projectiveLineCube.quadraticFirst : Fin 3 → Fin 2 := ![0, 0, 1]

/-- The second coordinate index of the quadratic monomials `T₀T₀, T₀T₁, T₁T₁`. -/
def _root_.Stacks.AlgebraicGeometry.projectiveLineCube.quadraticSecond : Fin 3 → Fin 2 := ![0, 1, 1]

/-- The quadratic monomial `T₀T₀`, `T₀T₁` or `T₁T₁` (for `k = 0, 1, 2`) in the coordinates of
the `i`-th factor, a global section of `𝓗ᵢ ⊗ 𝓗ᵢ`. -/
def _root_.Stacks.AlgebraicGeometry.projectiveLineCube.quadraticMonomial (i : Fin 3) (k : Fin 3) : (Stacks.AlgebraicGeometry.projectiveLineCube.lineBundleSq S i).sections :=
  Stacks.AlgebraicGeometry.tensorSections (Stacks.AlgebraicGeometry.projectiveLineCube.lineBundle S i) (Stacks.AlgebraicGeometry.projectiveLineCube.lineBundle S i) (Stacks.AlgebraicGeometry.projectiveLineCube.coordinate S i (Stacks.AlgebraicGeometry.projectiveLineCube.quadraticFirst k))
    (Stacks.AlgebraicGeometry.projectiveLineCube.coordinate S i (Stacks.AlgebraicGeometry.projectiveLineCube.quadraticSecond k))

/-- The biquadratic monomial `m_i ⊗ m_j` in the first two factors, a global section of `M`. -/
def _root_.Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticMonomial (i j : Fin 3) : (Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticModule S).sections :=
  Stacks.AlgebraicGeometry.tensorSections (Stacks.AlgebraicGeometry.projectiveLineCube.lineBundleSq S 0) (Stacks.AlgebraicGeometry.projectiveLineCube.lineBundleSq S 1) (Stacks.AlgebraicGeometry.projectiveLineCube.quadraticMonomial S 0 i)
    (Stacks.AlgebraicGeometry.projectiveLineCube.quadraticMonomial S 1 j)

/-- The biquadratic form `∑ a i j · m_i ⊗ m_j` with integer coefficients, a global section of
`M = 𝓗₀² ⊗ 𝓗₁²`. -/
def _root_.Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticSection (a : Fin 3 → Fin 3 → ℤ) : Γ(Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticModule S, ⊤) :=
  ∑ i, ∑ j, a i j • (Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticMonomial S i j).eval (op ⊤)

/-- The `a`-th homogeneous coordinate `pr₂^*Tₐ` of the third factor, as an element of
`Γ(𝓗₂, ⊤)`. -/
abbrev _root_.Stacks.AlgebraicGeometry.projectiveLineCube.thirdCoordinate (a : Fin 2) : Γ(Stacks.AlgebraicGeometry.projectiveLineCube.lineBundle S 2, ⊤) := (Stacks.AlgebraicGeometry.projectiveLineCube.coordinate S 2 a).eval (op ⊤)

/-- **The triquadratic form `A z₀² + B z₀ z₁ + C z₁²`** attached to three biquadratic forms
`A, B, C` (global sections of `M = 𝓗₀² ⊗ 𝓗₁²`), with `z₀, z₁` the coordinates of the third
factor: a global section of `𝒪(2, 2, 2) = (M ⊗ 𝓗₂) ⊗ 𝓗₂`. -/
def _root_.Stacks.AlgebraicGeometry.projectiveLineCube.triquadraticSection (A B C : Γ(Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticModule S, ⊤)) : Γ(Stacks.AlgebraicGeometry.projectiveLineCube.triquadraticModule S, ⊤) :=
  tensorSectionsAt (Stacks.AlgebraicGeometry.projectiveLineCube S).sheaf.obj (Stacks.AlgebraicGeometry.projectiveLineCube S).ringCatSheaf.property
      (op ⊤) _ _ (tensorSectionsAt (Stacks.AlgebraicGeometry.projectiveLineCube S).sheaf.obj
        (Stacks.AlgebraicGeometry.projectiveLineCube S).ringCatSheaf.property (op ⊤) _ _ A (Stacks.AlgebraicGeometry.projectiveLineCube.thirdCoordinate S 0))
      (Stacks.AlgebraicGeometry.projectiveLineCube.thirdCoordinate S 0) +
    tensorSectionsAt (Stacks.AlgebraicGeometry.projectiveLineCube S).sheaf.obj (Stacks.AlgebraicGeometry.projectiveLineCube S).ringCatSheaf.property
      (op ⊤) _ _ (tensorSectionsAt (Stacks.AlgebraicGeometry.projectiveLineCube S).sheaf.obj
        (Stacks.AlgebraicGeometry.projectiveLineCube S).ringCatSheaf.property (op ⊤) _ _ B (Stacks.AlgebraicGeometry.projectiveLineCube.thirdCoordinate S 0))
      (Stacks.AlgebraicGeometry.projectiveLineCube.thirdCoordinate S 1) +
    tensorSectionsAt (Stacks.AlgebraicGeometry.projectiveLineCube S).sheaf.obj (Stacks.AlgebraicGeometry.projectiveLineCube S).ringCatSheaf.property
      (op ⊤) _ _ (tensorSectionsAt (Stacks.AlgebraicGeometry.projectiveLineCube S).sheaf.obj
        (Stacks.AlgebraicGeometry.projectiveLineCube S).ringCatSheaf.property (op ⊤) _ _ C (Stacks.AlgebraicGeometry.projectiveLineCube.thirdCoordinate S 1))
      (Stacks.AlgebraicGeometry.projectiveLineCube.thirdCoordinate S 1)

/-! ### The local equation on a chart -/

/-- The index of the square `Tₐ ⊗ Tₐ` among the quadratic monomials. -/
def _root_.Stacks.AlgebraicGeometry.projectiveLineCube.frameIndex : Fin 2 → Fin 3 := ![0, 2]

/-- The first coordinate index of the square `Tₐ ⊗ Tₐ` is `a`. -/
theorem _root_.Stacks.AlgebraicGeometry.projectiveLineCube.quadraticFirst_frameIndex (a : Fin 2) : Stacks.AlgebraicGeometry.projectiveLineCube.quadraticFirst (Stacks.AlgebraicGeometry.projectiveLineCube.frameIndex a) = a := by
  fin_cases a <;> rfl

/-- The second coordinate index of the square `Tₐ ⊗ Tₐ` is `a`. -/
theorem _root_.Stacks.AlgebraicGeometry.projectiveLineCube.quadraticSecond_frameIndex (a : Fin 2) : Stacks.AlgebraicGeometry.projectiveLineCube.quadraticSecond (Stacks.AlgebraicGeometry.projectiveLineCube.frameIndex a) = a := by
  fin_cases a <;> rfl

/-- The frame `T_{c 0}² ⊗ T_{c 1}²` of `M` on the chart `V_c`. -/
def _root_.Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticFrame (c : Fin 3 → Fin 2) : (Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticModule S).sections :=
  Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticMonomial S (Stacks.AlgebraicGeometry.projectiveLineCube.frameIndex (c 0)) (Stacks.AlgebraicGeometry.projectiveLineCube.frameIndex (c 1))

/-- The frame `(T_{c 0}² ⊗ T_{c 1}² ⊗ T_{c 2}) ⊗ T_{c 2}` of `𝒪(2, 2, 2)` on the chart `V_c`. -/
def _root_.Stacks.AlgebraicGeometry.projectiveLineCube.chartFrame (c : Fin 3 → Fin 2) : (Stacks.AlgebraicGeometry.projectiveLineCube.triquadraticModule S).sections :=
  Stacks.AlgebraicGeometry.tensorSections (Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticLinearModule S) (Stacks.AlgebraicGeometry.projectiveLineCube.lineBundle S 2)
    (Stacks.AlgebraicGeometry.tensorSections (Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticModule S) (Stacks.AlgebraicGeometry.projectiveLineCube.lineBundle S 2) (Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticFrame S c)
      (Stacks.AlgebraicGeometry.projectiveLineCube.coordinate S 2 (c 2))) (Stacks.AlgebraicGeometry.projectiveLineCube.coordinate S 2 (c 2))

/-- The coordinate `prᵢ^*Tₐ` does not vanish on the chart `V_c` when `a = c i`. -/
private theorem _root_.Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen_le_nonvanishingOpen_coordinate_of_eq (c : Fin 3 → Fin 2) (i : Fin 3)
    {a : Fin 2} (ha : a = c i) :
    Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen S c ≤ nonvanishingOpen (X := (Stacks.AlgebraicGeometry.projectiveLineCube S).toRingedSpace)
      (Stacks.AlgebraicGeometry.projectiveLineCube.lineBundle S i) (Stacks.AlgebraicGeometry.projectiveLineCube.coordinate S i a) := by
  subst ha
  exact Stacks.AlgebraicGeometry.projectiveLineCube.le_nonvanishingOpen_coordinate S (Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen_le S c i)

/-- The square `T_{c i} ⊗ T_{c i}` does not vanish on the chart `V_c`. -/
theorem _root_.Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen_le_nonvanishingOpen_quadraticMonomial (c : Fin 3 → Fin 2) (i : Fin 3) :
    Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen S c ≤ nonvanishingOpen (X := (Stacks.AlgebraicGeometry.projectiveLineCube S).toRingedSpace)
      (Stacks.AlgebraicGeometry.projectiveLineCube.lineBundleSq S i) (Stacks.AlgebraicGeometry.projectiveLineCube.quadraticMonomial S i (Stacks.AlgebraicGeometry.projectiveLineCube.frameIndex (c i))) :=
  le_nonvanishingOpen_tensorSections (Stacks.AlgebraicGeometry.projectiveLineCube.lineBundle S i) (Stacks.AlgebraicGeometry.projectiveLineCube.lineBundle S i) _ _
    (Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen_le_nonvanishingOpen_coordinate_of_eq S c i (Stacks.AlgebraicGeometry.projectiveLineCube.quadraticFirst_frameIndex (c i)))
    (Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen_le_nonvanishingOpen_coordinate_of_eq S c i (Stacks.AlgebraicGeometry.projectiveLineCube.quadraticSecond_frameIndex (c i)))

/-- The frame `T_{c 0}² ⊗ T_{c 1}²` of `M` does not vanish on the chart `V_c`. -/
theorem _root_.Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen_le_nonvanishingOpen_biquadraticFrame (c : Fin 3 → Fin 2) :
    Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen S c ≤ nonvanishingOpen (X := (Stacks.AlgebraicGeometry.projectiveLineCube S).toRingedSpace)
      (Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticModule S) (Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticFrame S c) :=
  le_nonvanishingOpen_tensorSections (Stacks.AlgebraicGeometry.projectiveLineCube.lineBundleSq S 0) (Stacks.AlgebraicGeometry.projectiveLineCube.lineBundleSq S 1) _ _
    (Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen_le_nonvanishingOpen_quadraticMonomial S c 0)
    (Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen_le_nonvanishingOpen_quadraticMonomial S c 1)

/-- The section `T_{c 0}² ⊗ T_{c 1}² ⊗ T_{c 2}` of `M ⊗ 𝓗₂` does not vanish on the chart `V_c`. -/
theorem _root_.Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen_le_nonvanishingOpen_biquadraticLinearFrame (c : Fin 3 → Fin 2) :
    Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen S c ≤ nonvanishingOpen (X := (Stacks.AlgebraicGeometry.projectiveLineCube S).toRingedSpace)
      (Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticLinearModule S) (Stacks.AlgebraicGeometry.tensorSections (Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticModule S) (Stacks.AlgebraicGeometry.projectiveLineCube.lineBundle S 2)
        (Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticFrame S c) (Stacks.AlgebraicGeometry.projectiveLineCube.coordinate S 2 (c 2))) :=
  le_nonvanishingOpen_tensorSections (Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticModule S) (Stacks.AlgebraicGeometry.projectiveLineCube.lineBundle S 2) _ _
    (Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen_le_nonvanishingOpen_biquadraticFrame S c)
    (Stacks.AlgebraicGeometry.projectiveLineCube.le_nonvanishingOpen_coordinate S (Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen_le S c 2))

/-- **The frame does not vanish on its chart.** -/
theorem _root_.Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen_le_nonvanishingOpen_chartFrame (c : Fin 3 → Fin 2) :
    Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen S c ≤ nonvanishingOpen (X := (Stacks.AlgebraicGeometry.projectiveLineCube S).toRingedSpace)
      (Stacks.AlgebraicGeometry.projectiveLineCube.triquadraticModule S) (Stacks.AlgebraicGeometry.projectiveLineCube.chartFrame S c) :=
  le_nonvanishingOpen_tensorSections (Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticLinearModule S) (Stacks.AlgebraicGeometry.projectiveLineCube.lineBundle S 2) _ _
    (Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen_le_nonvanishingOpen_biquadraticLinearFrame S c)
    (Stacks.AlgebraicGeometry.projectiveLineCube.le_nonvanishingOpen_coordinate S (Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen_le S c 2))

/-- The exponent of the chart coordinate in the dehomogenization of the quadratic monomial `k`
on the chart `D₊(Tₐ)`: `k` if `a = 0` and `2 - k` if `a = 1`. -/
def _root_.Stacks.AlgebraicGeometry.projectiveLineCube.dehomExponent (a : Fin 2) (k : Fin 3) : ℕ := if a = 0 then k else 2 - k

/-- The product of the two factors, each `1` or `x` according as the corresponding coordinate
index of the quadratic monomial `k` is `a`, is `x ^ dehomExponent a k`. -/
theorem _root_.Stacks.AlgebraicGeometry.projectiveLineCube.ite_mul_ite_eq_pow_dehomExponent {A : Type*} [Monoid A] (x : A) (a : Fin 2) (k : Fin 3) :
    ((if Stacks.AlgebraicGeometry.projectiveLineCube.quadraticFirst k = a then 1 else x) * if Stacks.AlgebraicGeometry.projectiveLineCube.quadraticSecond k = a then 1 else x) =
      x ^ Stacks.AlgebraicGeometry.projectiveLineCube.dehomExponent a k := by
  fin_cases a <;> fin_cases k <;> simp [Stacks.AlgebraicGeometry.projectiveLineCube.quadraticFirst, Stacks.AlgebraicGeometry.projectiveLineCube.quadraticSecond, Stacks.AlgebraicGeometry.projectiveLineCube.dehomExponent, pow_two]

/-- **The ratio of a quadratic monomial to the square of the chart coordinate.** -/
theorem _root_.Stacks.AlgebraicGeometry.projectiveLineCube.divBySection_quadraticMonomial (c : Fin 3 → Fin 2) (i k : Fin 3) :
    divBySection (X := (Stacks.AlgebraicGeometry.projectiveLineCube S).toRingedSpace) (Stacks.AlgebraicGeometry.projectiveLineCube.lineBundleSq S i)
        (Stacks.AlgebraicGeometry.projectiveLineCube.quadraticMonomial S i (Stacks.AlgebraicGeometry.projectiveLineCube.frameIndex (c i)))
        (Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen_le_nonvanishingOpen_quadraticMonomial S c i)
        ((Stacks.AlgebraicGeometry.projectiveLineCube.quadraticMonomial S i k).eval (op (Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen S c))) =
      Stacks.AlgebraicGeometry.projectiveLineCube.chartCoordinate S c i ^ Stacks.AlgebraicGeometry.projectiveLineCube.dehomExponent (c i) k := by
  refine (divBySection_tensorSections (Stacks.AlgebraicGeometry.projectiveLineCube.lineBundle S i) (Stacks.AlgebraicGeometry.projectiveLineCube.lineBundle S i) _ _ _ _
    (Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen_le_nonvanishingOpen_coordinate_of_eq S c i (Stacks.AlgebraicGeometry.projectiveLineCube.quadraticFirst_frameIndex _))
    (Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen_le_nonvanishingOpen_coordinate_of_eq S c i (Stacks.AlgebraicGeometry.projectiveLineCube.quadraticSecond_frameIndex _))).trans ?_
  rw [Stacks.AlgebraicGeometry.projectiveLineCube.divBySection_coordinate_chartOpen_of_eq S c i _ _ (Stacks.AlgebraicGeometry.projectiveLineCube.quadraticFirst_frameIndex (c i)),
    Stacks.AlgebraicGeometry.projectiveLineCube.divBySection_coordinate_chartOpen_of_eq S c i _ _ (Stacks.AlgebraicGeometry.projectiveLineCube.quadraticSecond_frameIndex (c i))]
  exact Stacks.AlgebraicGeometry.projectiveLineCube.ite_mul_ite_eq_pow_dehomExponent _ _ _

/-- The ratio of a biquadratic monomial to the frame of `M`. -/
theorem _root_.Stacks.AlgebraicGeometry.projectiveLineCube.divBySection_biquadraticMonomial (c : Fin 3 → Fin 2) (i j : Fin 3) :
    divBySection (X := (Stacks.AlgebraicGeometry.projectiveLineCube S).toRingedSpace) (Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticModule S)
        (Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticFrame S c) (Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen_le_nonvanishingOpen_biquadraticFrame S c)
        ((Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticMonomial S i j).eval (op (Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen S c))) =
      Stacks.AlgebraicGeometry.projectiveLineCube.chartCoordinate S c 0 ^ Stacks.AlgebraicGeometry.projectiveLineCube.dehomExponent (c 0) i *
        Stacks.AlgebraicGeometry.projectiveLineCube.chartCoordinate S c 1 ^ Stacks.AlgebraicGeometry.projectiveLineCube.dehomExponent (c 1) j := by
  refine (divBySection_tensorSections (Stacks.AlgebraicGeometry.projectiveLineCube.lineBundleSq S 0) (Stacks.AlgebraicGeometry.projectiveLineCube.lineBundleSq S 1) _ _ _ _
    (Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen_le_nonvanishingOpen_quadraticMonomial S c 0)
    (Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen_le_nonvanishingOpen_quadraticMonomial S c 1)).trans ?_
  rw [Stacks.AlgebraicGeometry.projectiveLineCube.divBySection_quadraticMonomial, Stacks.AlgebraicGeometry.projectiveLineCube.divBySection_quadraticMonomial]

/-- The dehomogenization of the biquadratic form with coefficients `a` on the chart `(c₀, c₁)`
of `ℙ¹ × ℙ¹`: the integer polynomial `∑ a i j x₀^{e(c₀, i)} x₁^{e(c₁, j)}` in the first two of
three variables. -/
def _root_.Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticChartPolynomial (a : Fin 3 → Fin 3 → ℤ) (c : Fin 3 → Fin 2) :
    MvPolynomial (Fin 3) ℤ :=
  ∑ i, ∑ j, MvPolynomial.C (a i j) * (MvPolynomial.X 0 ^ Stacks.AlgebraicGeometry.projectiveLineCube.dehomExponent (c 0) i *
    MvPolynomial.X 1 ^ Stacks.AlgebraicGeometry.projectiveLineCube.dehomExponent (c 1) j)

/-- **The local equation of a biquadratic form on a chart is its dehomogenization.** -/
theorem _root_.Stacks.AlgebraicGeometry.projectiveLineCube.divBySection_biquadraticSection (a : Fin 3 → Fin 3 → ℤ) (c : Fin 3 → Fin 2) :
    divBySection (X := (Stacks.AlgebraicGeometry.projectiveLineCube S).toRingedSpace) (Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticModule S)
        (Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticFrame S c) (Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen_le_nonvanishingOpen_biquadraticFrame S c)
        ((Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticModule S).presheaf.map (homOfLE le_top).op (Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticSection S a)) =
      MvPolynomial.eval₂ (Int.castRingHom _) (Stacks.AlgebraicGeometry.projectiveLineCube.chartCoordinate S c)
        (Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticChartPolynomial a c) := by
  have hres : (Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticModule S).presheaf.map (homOfLE le_top).op (Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticSection S a) =
      ∑ i, ∑ j, a i j • (Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticMonomial S i j).eval (op (Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen S c)) :=
    (map_sum (ConcreteCategory.hom ((Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticModule S).presheaf.map
      (homOfLE le_top).op)) _ _).trans (Finset.sum_congr rfl fun i _ =>
        (map_sum (ConcreteCategory.hom ((Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticModule S).presheaf.map
          (homOfLE le_top).op)) _ _).trans (Finset.sum_congr rfl fun j _ =>
        (map_zsmul (ConcreteCategory.hom ((Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticModule S).presheaf.map
          (homOfLE le_top).op)) _ _).trans
          (congrArg _ (PresheafOfModules.sections_property (Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticMonomial S i j)
            (homOfLE le_top).op))))
  rw [hres]
  refine (divBySection_sum (X := (Stacks.AlgebraicGeometry.projectiveLineCube S).toRingedSpace) (Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticModule S)
    (Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticFrame S c) (Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen_le_nonvanishingOpen_biquadraticFrame S c) _
    Finset.univ).trans ?_
  simp only [Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticChartPolynomial, MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (divBySection_sum (X := (Stacks.AlgebraicGeometry.projectiveLineCube S).toRingedSpace) (Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticModule S)
    (Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticFrame S c) (Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen_le_nonvanishingOpen_biquadraticFrame S c) _
    Finset.univ).trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  refine (divBySection_zsmul (X := (Stacks.AlgebraicGeometry.projectiveLineCube S).toRingedSpace) (Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticModule S)
    (Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticFrame S c) (Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen_le_nonvanishingOpen_biquadraticFrame S c) (a i j)
    _).trans ?_
  rw [zsmul_eq_mul, Stacks.AlgebraicGeometry.projectiveLineCube.divBySection_biquadraticMonomial, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_C]
  simp [MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X]

/-- The ratio of `m ⊗ z_α ⊗ z_β` to the frame `(T_{c 0}² ⊗ T_{c 1}² ⊗ T_{c 2}) ⊗ T_{c 2}`. -/
theorem _root_.Stacks.AlgebraicGeometry.projectiveLineCube.divBySection_tensorSectionsAt_chartFrame (c : Fin 3 → Fin 2)
    (m : Γ(Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticModule S, Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen S c)) (α β : Fin 2) :
    divBySection (X := (Stacks.AlgebraicGeometry.projectiveLineCube S).toRingedSpace) (Stacks.AlgebraicGeometry.projectiveLineCube.triquadraticModule S)
        (Stacks.AlgebraicGeometry.projectiveLineCube.chartFrame S c) (Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen_le_nonvanishingOpen_chartFrame S c)
        (tensorSectionsAt (Stacks.AlgebraicGeometry.projectiveLineCube S).sheaf.obj
          (Stacks.AlgebraicGeometry.projectiveLineCube S).ringCatSheaf.property (op (Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen S c)) _ _
          (tensorSectionsAt (Stacks.AlgebraicGeometry.projectiveLineCube S).sheaf.obj
            (Stacks.AlgebraicGeometry.projectiveLineCube S).ringCatSheaf.property (op (Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen S c)) _ _ m
            ((Stacks.AlgebraicGeometry.projectiveLineCube.coordinate S 2 α).eval (op (Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen S c))))
          ((Stacks.AlgebraicGeometry.projectiveLineCube.coordinate S 2 β).eval (op (Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen S c)))) =
      divBySection (X := (Stacks.AlgebraicGeometry.projectiveLineCube S).toRingedSpace) (Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticModule S)
          (Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticFrame S c) (Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen_le_nonvanishingOpen_biquadraticFrame S c) m *
        ((if α = c 2 then 1 else Stacks.AlgebraicGeometry.projectiveLineCube.chartCoordinate S c 2) *
          if β = c 2 then 1 else Stacks.AlgebraicGeometry.projectiveLineCube.chartCoordinate S c 2) := by
  refine (divBySection_tensorSectionsAt (Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticLinearModule S) (Stacks.AlgebraicGeometry.projectiveLineCube.lineBundle S 2) _ _
    (Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen_le_nonvanishingOpen_biquadraticLinearFrame S c)
    (Stacks.AlgebraicGeometry.projectiveLineCube.le_nonvanishingOpen_coordinate S (Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen_le S c 2)) _ _).trans ?_
  refine (congrArg₂ (· * ·) (divBySection_tensorSectionsAt (Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticModule S) (Stacks.AlgebraicGeometry.projectiveLineCube.lineBundle S 2)
    _ _ (Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen_le_nonvanishingOpen_biquadraticFrame S c)
    (Stacks.AlgebraicGeometry.projectiveLineCube.le_nonvanishingOpen_coordinate S (Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen_le S c 2)) m _)
    (Stacks.AlgebraicGeometry.projectiveLineCube.divBySection_coordinate_chartOpen S c 2 β)).trans ?_
  rw [Stacks.AlgebraicGeometry.projectiveLineCube.divBySection_coordinate_chartOpen S c 2 α, mul_assoc]

/-- **The local equation of `A z₀² + B z₀ z₁ + C z₁²` on a chart**: on `V_c` its ratio to the
frame is `a + b x₂^{e(c₂, 1)} + c x₂^{e(c₂, 2)}` read in the chart coordinate `x₂` of the third
factor, where `a, b, c` are the ratios of `A, B, C` to the frame of `M` (and the exponent of
`x₂` in front of `a` is `e(c₂, 0)`). -/
theorem _root_.Stacks.AlgebraicGeometry.projectiveLineCube.divBySection_triquadraticSection (A B C : Γ(Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticModule S, ⊤))
    (c : Fin 3 → Fin 2) :
    divBySection (X := (Stacks.AlgebraicGeometry.projectiveLineCube S).toRingedSpace) (Stacks.AlgebraicGeometry.projectiveLineCube.triquadraticModule S)
        (Stacks.AlgebraicGeometry.projectiveLineCube.chartFrame S c) (Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen_le_nonvanishingOpen_chartFrame S c)
        ((Stacks.AlgebraicGeometry.projectiveLineCube.triquadraticModule S).presheaf.map (homOfLE le_top).op
          (Stacks.AlgebraicGeometry.projectiveLineCube.triquadraticSection S A B C)) =
      divBySection (X := (Stacks.AlgebraicGeometry.projectiveLineCube S).toRingedSpace) (Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticModule S)
          (Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticFrame S c) (Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen_le_nonvanishingOpen_biquadraticFrame S c)
          ((Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticModule S).presheaf.map (homOfLE le_top).op A) *
          Stacks.AlgebraicGeometry.projectiveLineCube.chartCoordinate S c 2 ^ Stacks.AlgebraicGeometry.projectiveLineCube.dehomExponent (c 2) 0 +
        divBySection (X := (Stacks.AlgebraicGeometry.projectiveLineCube S).toRingedSpace) (Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticModule S)
          (Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticFrame S c) (Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen_le_nonvanishingOpen_biquadraticFrame S c)
          ((Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticModule S).presheaf.map (homOfLE le_top).op B) *
          Stacks.AlgebraicGeometry.projectiveLineCube.chartCoordinate S c 2 ^ Stacks.AlgebraicGeometry.projectiveLineCube.dehomExponent (c 2) 1 +
        divBySection (X := (Stacks.AlgebraicGeometry.projectiveLineCube S).toRingedSpace) (Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticModule S)
          (Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticFrame S c) (Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen_le_nonvanishingOpen_biquadraticFrame S c)
          ((Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticModule S).presheaf.map (homOfLE le_top).op C) *
          Stacks.AlgebraicGeometry.projectiveLineCube.chartCoordinate S c 2 ^ Stacks.AlgebraicGeometry.projectiveLineCube.dehomExponent (c 2) 2 := by
  have hres : ∀ (D : Γ(Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticModule S, ⊤)) (α β : Fin 2),
      (Stacks.AlgebraicGeometry.projectiveLineCube.triquadraticModule S).presheaf.map (homOfLE le_top).op
        (tensorSectionsAt (Stacks.AlgebraicGeometry.projectiveLineCube S).sheaf.obj
          (Stacks.AlgebraicGeometry.projectiveLineCube S).ringCatSheaf.property (op ⊤) _ _
          (tensorSectionsAt (Stacks.AlgebraicGeometry.projectiveLineCube S).sheaf.obj
            (Stacks.AlgebraicGeometry.projectiveLineCube S).ringCatSheaf.property (op ⊤) _ _ D (Stacks.AlgebraicGeometry.projectiveLineCube.thirdCoordinate S α))
          (Stacks.AlgebraicGeometry.projectiveLineCube.thirdCoordinate S β)) =
      tensorSectionsAt (Stacks.AlgebraicGeometry.projectiveLineCube S).sheaf.obj
          (Stacks.AlgebraicGeometry.projectiveLineCube S).ringCatSheaf.property (op (Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen S c))
          (Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticLinearModule S) (Stacks.AlgebraicGeometry.projectiveLineCube.lineBundle S 2)
          (tensorSectionsAt (Stacks.AlgebraicGeometry.projectiveLineCube S).sheaf.obj
            (Stacks.AlgebraicGeometry.projectiveLineCube S).ringCatSheaf.property (op (Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen S c))
            (Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticModule S) (Stacks.AlgebraicGeometry.projectiveLineCube.lineBundle S 2)
            ((Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticModule S).presheaf.map (homOfLE le_top).op D)
            ((Stacks.AlgebraicGeometry.projectiveLineCube.coordinate S 2 α).eval (op (Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen S c))))
          ((Stacks.AlgebraicGeometry.projectiveLineCube.coordinate S 2 β).eval (op (Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen S c))) := by
    intro D α β
    refine (Stacks.SectionProduct.map_tensorSectionsAt (Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticLinearModule S)
      (Stacks.AlgebraicGeometry.projectiveLineCube.lineBundle S 2) (homOfLE le_top) _ _).trans ?_
    exact congrArg₂ (fun x y => tensorSectionsAt (Stacks.AlgebraicGeometry.projectiveLineCube S).sheaf.obj
        (Stacks.AlgebraicGeometry.projectiveLineCube S).ringCatSheaf.property (op (Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen S c))
        (Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticLinearModule S) (Stacks.AlgebraicGeometry.projectiveLineCube.lineBundle S 2) x y)
      ((Stacks.SectionProduct.map_tensorSectionsAt (Stacks.AlgebraicGeometry.projectiveLineCube.biquadraticModule S) (Stacks.AlgebraicGeometry.projectiveLineCube.lineBundle S 2)
        (homOfLE le_top) _ _).trans (congrArg _
          (PresheafOfModules.sections_property (Stacks.AlgebraicGeometry.projectiveLineCube.coordinate S 2 α) (homOfLE le_top).op)))
      (PresheafOfModules.sections_property (Stacks.AlgebraicGeometry.projectiveLineCube.coordinate S 2 β) (homOfLE le_top).op)
  have hsplit := (map_add (ConcreteCategory.hom ((Stacks.AlgebraicGeometry.projectiveLineCube.triquadraticModule S).presheaf.map
    (homOfLE le_top).op)) _ _).trans (congrArg₂ (· + ·)
      ((map_add (ConcreteCategory.hom ((Stacks.AlgebraicGeometry.projectiveLineCube.triquadraticModule S).presheaf.map
        (homOfLE le_top).op)) _ _).trans (congrArg₂ (· + ·) (hres A 0 0) (hres B 0 1)))
      (hres C 1 1))
  refine (congrArg (divBySection (X := (Stacks.AlgebraicGeometry.projectiveLineCube S).toRingedSpace)
    (Stacks.AlgebraicGeometry.projectiveLineCube.triquadraticModule S) (Stacks.AlgebraicGeometry.projectiveLineCube.chartFrame S c) (Stacks.AlgebraicGeometry.projectiveLineCube.chartOpen_le_nonvanishingOpen_chartFrame S c))
      hsplit).trans ?_
  refine (divBySection_add (X := (Stacks.AlgebraicGeometry.projectiveLineCube S).toRingedSpace) _ _ _ _ _).trans ?_
  refine congrArg₂ (· + ·) ((divBySection_add (X := (Stacks.AlgebraicGeometry.projectiveLineCube S).toRingedSpace)
    _ _ _ _ _).trans (congrArg₂ (· + ·) ?_ ?_)) ?_
  · exact (Stacks.AlgebraicGeometry.projectiveLineCube.divBySection_tensorSectionsAt_chartFrame S c _ 0 0).trans
      (congrArg _ (Stacks.AlgebraicGeometry.projectiveLineCube.ite_mul_ite_eq_pow_dehomExponent _ (c 2) 0))
  · exact (Stacks.AlgebraicGeometry.projectiveLineCube.divBySection_tensorSectionsAt_chartFrame S c _ 0 1).trans
      (congrArg _ (Stacks.AlgebraicGeometry.projectiveLineCube.ite_mul_ite_eq_pow_dehomExponent _ (c 2) 1))
  · exact (Stacks.AlgebraicGeometry.projectiveLineCube.divBySection_tensorSectionsAt_chartFrame S c _ 1 1).trans
      (congrArg _ (Stacks.AlgebraicGeometry.projectiveLineCube.ite_mul_ite_eq_pow_dehomExponent _ (c 2) 2))

end projectiveLineCube

end AlgebraicGeometry
