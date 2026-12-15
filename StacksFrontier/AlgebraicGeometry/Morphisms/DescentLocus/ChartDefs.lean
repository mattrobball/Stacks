module

public import StacksFrontier.AlgebraicGeometry.Morphisms.DescentLocus.Stage
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.RankBaseOpen
public import StacksFrontier.AlgebraicGeometry.Modules.AlternatingCechModuleComplex

/-!
# Local charts for the descent locus

The definitions shared by the construction of local charts for the descent problem of
[Stacks, Tag 0BDP] and by the assembly of those charts into the descent locus.

## Main definitions

* `AlgebraicGeometry.DescentLocus.fibreH0`: the dimension of the global sections of `E` on the
  fibre of `f` over a point.
* `AlgebraicGeometry.DescentLocus.HasChart`: a local chart of the descent locus at a prime of a
  Noetherian stage.
-/

@[expose] public noncomputable section

namespace Stacks
open _root_.CategoryTheory _root_.CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.DescentLocus
open scoped _root_.AlgebraicGeometry

/-- The dimension of the global sections of `E` on the fibre of `f` over `s`. -/
def fibreH0 {X S : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ S) (E : X.Modules) (s : S) : ℕ :=
  @Module.finrank (S.residueField s)
    Γ((AlgebraicGeometry.Scheme.Modules.pullback (pullback.fst f (S.fromSpecResidueField s))).obj E, ⊤) _ _
    (Stacks.Cech.sectionsModule (A := S.residueField s)
      (pullback.snd f (S.fromSpecResidueField s))
      ((AlgebraicGeometry.Scheme.Modules.pullback (pullback.fst f (S.fromSpecResidueField s))).obj E) ⊤)

/-- **A local chart of the descent locus** at the prime `p` of the Noetherian stage `St`: a basic
open `D(g) ∋ p` of `Spec A₀`, a rank `r` and an immersion of finite presentation `Z ⟶ Spec A₀`
such that over `D(g)` the fibre dimension of the sections of `E` is at most `r`, with equality
over `p`; the rank of a free pullback of `E` to a field point over `p` is `r`; and a test morphism
landing over `D(g)` and in the rank-`r` base open satisfies the descent condition exactly when it
factors through `Z`. -/
def HasChart {X S : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ S) (E : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E] [AlgebraicGeometry.UniversallyClosed f]
    {V : S.Opens} {hV : AlgebraicGeometry.IsAffineOpen V} (St : NoetherianStage f E hV)
    (p : PrimeSpectrum St.A₀) : Prop :=
  ∃ (g : St.A₀) (_ : p ∈ PrimeSpectrum.basicOpen g) (r : ℕ) (Z : Over (AlgebraicGeometry.Spec (.of St.A₀))),
    AlgebraicGeometry.IsImmersion Z.hom ∧ FinitePresentation Z.hom ∧
    (∀ x : AlgebraicGeometry.Spec Γ(S, V), AlgebraicGeometry.Spec.map (CommRingCat.ofHom St.φ) x ∈ PrimeSpectrum.basicOpen g →
      fibreH0 f E (hV.fromSpec x) ≤ r) ∧
    (∀ x : AlgebraicGeometry.Spec Γ(S, V), AlgebraicGeometry.Spec.map (CommRingCat.ofHom St.φ) x = p →
      fibreH0 f E (hV.fromSpec x) = r) ∧
    (∀ (K : Type u) [Field K] (k : AlgebraicGeometry.Spec (.of K) ⟶ AlgebraicGeometry.Spec Γ(S, V)) (m : ℕ),
      (k ≫ AlgebraicGeometry.Spec.map (CommRingCat.ofHom St.φ)) (IsLocalRing.closedPoint K) = p →
      Nonempty ((AlgebraicGeometry.Scheme.Modules.pullback (pullback.fst f (k ≫ hV.fromSpec))).obj E ≅
        SheafOfModules.free (ULift.{u} (Fin m))) → m = r) ∧
    ∀ {T : AlgebraicGeometry.Scheme.{u}} (h : T ⟶ AlgebraicGeometry.Spec Γ(S, V)),
      Set.range (h ≫ AlgebraicGeometry.Spec.map (CommRingCat.ofHom St.φ)) ⊆
        (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum St.A₀)) →
      Set.range (h ≫ hV.fromSpec) ⊆ Scheme.Modules.rankBaseOpen f E r →
      ((∃ l : T ⟶ Z.left, l ≫ Z.hom = h ≫ AlgebraicGeometry.Spec.map (CommRingCat.ofHom St.φ)) ↔
        DescendsFromBase f E (h ≫ hV.fromSpec))

end AlgebraicGeometry.DescentLocus
end Stacks
