module

public import StacksCore.Tactic.StacksAttribute
public import StacksFrontier.RingTheory.DeRham.Basic

/-!
# Connections, their extension to differential forms, and integrability

Let `A → B` be a map of commutative rings, let `π : Ω[B⁄A] → Ω` be a map of `B`-modules — in the
applications a surjection along which the de Rham differential descends, as in Tag 07HY — and let
`M` be a `B`-module.  A *connection* on `M` relative to `π` is an additive map
`∇ : M → M ⊗[B] Ω` subject to the Leibniz rule

`∇ (b • m) = b • ∇ m + m ⊗ π (d b)`,

where `d = KaehlerDifferential.D A B`.  A connection is additive but never `B`-linear, which is
why it is bundled as an `AddMonoidHom` together with its Leibniz property.

Once the de Rham differential descends to a family `dΩ : ⋀^p Ω → ⋀^{p+1} Ω`, a connection extends
in every degree to a map

`M ⊗[B] ⋀^p Ω → M ⊗[B] ⋀^{p+1} Ω`, `m ⊗ ω ↦ (∇ m) ∧ ω + m ⊗ dΩ ω`,

the wedge being taken on the `Ω`-factor of `∇ m` by left exterior multiplication.  The extension
exists because the displayed formula is balanced: the Leibniz rules for `∇` and for `dΩ` cancel
each other when a scalar `b : B` is moved across the tensor sign.  Since `dΩ` is `A`-linear and
not `B`-linear, the terms are viewed as `A`-modules by restriction of scalars along `A → B`,
matching `Stacks.DeRham.DifferentialDescent.TgtA`.

Finally, the connection is *integrable* when its composite with its own degree-one extension
vanishes.  This is the vanishing of the curvature, and it is exactly the hypothesis under which
the extensions form a complex.

## Main definitions

* `Crystalline.Connection` — a connection on a module relative to a map `Ω[B⁄A] →ₗ[B] Ω`.
* `Crystalline.leftWedge` — left exterior multiplication by a one-form, as a bilinear map.
* `Crystalline.ExtendedConnection` — a descended de Rham differential together with the extension
  of a connection to all degrees, and the formula for it on pure tensors.
* `Crystalline.extendedConnection` — the canonical such extension.
* `Crystalline.Connection.IsIntegrable` — vanishing of the curvature of a connection.

## Main results

* `Crystalline.Connection.leibniz` — the Leibniz rule for a connection.
* `Crystalline.span_range_ιMulti_eq_top`, `Crystalline.span_range_smul_ιMulti_eq_top` — the wedges
  of a spanning family span the exterior powers, over the ring of scalars and already over a base
  ring of it.
* `Crystalline.Connection.isIntegrable_iff_comp_eq_zero` — integrability as the vanishing of the
  displayed composite.

## References

* [Stacks Project, Tag 07I0](https://stacks.math.columbia.edu/tag/07I0)
-/

@[expose] public section

namespace Crystalline

/-! ### Wedges in the exterior algebra -/

section Wedges

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A wedge of length one is the vector itself, read in the exterior algebra. -/
public lemma _root_.Stacks.Crystalline.coe_ιMulti_one (x : M) :
    (exteriorPower.ιMulti R 1 (fun _ ↦ x) : ExteriorAlgebra R M) = ExteriorAlgebra.ι R x := by
  rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]
  simp

/-- Splitting off the first entry of a wedge multiplies by it, read in the exterior algebra. -/
public lemma _root_.Stacks.Crystalline.coe_ιMulti_succ (p : ℕ) (f : Fin (p + 1) → M) :
    (exteriorPower.ιMulti R (p + 1) f : ExteriorAlgebra R M) =
      ExteriorAlgebra.ι R (f 0) *
        (exteriorPower.ιMulti R p (fun i ↦ f i.succ) : ExteriorAlgebra R M) := by
  rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]
  have hf : (fun i : Fin (p + 1) ↦ ExteriorAlgebra.ι R (f i)) =
      Fin.cons (ExteriorAlgebra.ι R (f 0)) (fun i ↦ ExteriorAlgebra.ι R (f i.succ)) := by
    funext i
    cases i using Fin.cases <;> simp
  rw [hf, List.ofFn_cons, List.prod_cons, ← ExteriorAlgebra.ιMulti_apply,
    exteriorPower.ιMulti_apply_coe]

end Wedges

section LeftWedge

variable {B Omega : Type*} [CommRing B] [AddCommGroup Omega] [Module B Omega]

/-- Left exterior multiplication by a one-form, as a bilinear map. -/
public noncomputable def _root_.Stacks.Crystalline.leftWedge (p : ℕ) :
    Omega →ₗ[B] (⋀[B]^p Omega) →ₗ[B] (⋀[B]^(p + 1) Omega) :=
  LinearMap.mk₂ B
    (fun x y ↦ ⟨ExteriorAlgebra.ι B x * (y : ExteriorAlgebra B Omega), by
      rw [add_comm]
      exact SetLike.mul_mem_graded
        (show ExteriorAlgebra.ι B x ∈ ⋀[B]^1 Omega by
          simpa only [pow_one] using LinearMap.mem_range_self (ExteriorAlgebra.ι B) x)
        y.property⟩)
    (fun x₁ x₂ y ↦ Subtype.ext (by push_cast; rw [map_add, add_mul]))
    (fun c x y ↦ Subtype.ext (by push_cast; rw [map_smul, smul_mul_assoc]))
    (fun x y₁ y₂ ↦ Subtype.ext (by push_cast; rw [mul_add]))
    (fun c x y ↦ Subtype.ext (by push_cast; rw [mul_smul_comm]))

/-- Left exterior multiplication agrees with multiplication in the exterior algebra. -/
@[simp, ega "III 1.1.7"]
public theorem _root_.Stacks.Crystalline.leftWedge_coe (p : ℕ) (x : Omega) (y : ⋀[B]^p Omega) :
    (Stacks.Crystalline.leftWedge p x y : ExteriorAlgebra B Omega) =
      ExteriorAlgebra.ι B x * (y : ExteriorAlgebra B Omega) :=
  rfl

/-- Left exterior multiplication by `a` turns the wedge `v₁ ∧ ⋯ ∧ v_p` into `a ∧ v₁ ∧ ⋯ ∧ v_p`. -/
public theorem _root_.Stacks.Crystalline.leftWedge_ιMulti (p : ℕ) (a : Omega) (v : Fin p → Omega) :
    Stacks.Crystalline.leftWedge p a (exteriorPower.ιMulti B p v) =
      exteriorPower.ιMulti B (p + 1) (Fin.cons a v) := by
  apply Subtype.ext
  rw [Stacks.Crystalline.leftWedge_coe, exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_succ_apply, Fin.cons_zero]
  rfl

end LeftWedge

/-! ### Spanning sets of the exterior powers -/

section Span

/-- The wedges `D c₁ ∧ ⋯ ∧ D c_p` of values of a map `D : S → M` whose range spans `M` over `S`
span the `p`-th exterior power `⋀[S]^p M` over `S`. -/
public lemma _root_.Stacks.Crystalline.span_range_ιMulti_eq_top {S M : Type*} [CommRing S] [AddCommGroup M] [Module S M]
    (D : S → M) (hD : Submodule.span S (Set.range D) = ⊤) (p : ℕ) :
    Submodule.span S (Set.range fun c : Fin p → S ↦
      exteriorPower.ιMulti S p fun i ↦ D (c i)) = ⊤ := by
  have himg : exteriorPower.ιMulti S p '' {a : Fin p → M | Set.range a ⊆ Set.range D} =
      Set.range fun c : Fin p → S ↦ exteriorPower.ιMulti S p fun i ↦ D (c i) := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨a, ha, rfl⟩
      choose c hc using fun i ↦ ha (Set.mem_range_self i)
      exact ⟨c, congrArg _ (funext hc)⟩
    · rintro _ ⟨c, rfl⟩
      exact ⟨_, Set.range_subset_iff.2 fun i ↦ ⟨c i, rfl⟩, rfl⟩
  rw [← himg, exteriorPower.ιMulti_span_of_span S p M hD]

open Pointwise in
/-- The elements `c₀ · (D c₁ ∧ ⋯ ∧ D c_p)` span `⋀[S]^p M` already as a module over a base ring
`R` of `S`, not merely over `S`: they are `S • {D c₁ ∧ ⋯ ∧ D c_p}`, and multiplying an
`S`-spanning set by all of `S` produces an `R`-spanning set. -/
public lemma _root_.Stacks.Crystalline.span_range_smul_ιMulti_eq_top {R S M : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]
    (D : S → M) (hD : Submodule.span S (Set.range D) = ⊤) (p : ℕ) :
    Submodule.span R (Set.range fun c : Fin (p + 1) → S ↦
      c 0 • exteriorPower.ιMulti S p fun i ↦ D (c i.succ)) = ⊤ := by
  have hset : (Set.univ : Set S) • (Set.range fun c : Fin p → S ↦
        exteriorPower.ιMulti S p fun i ↦ D (c i)) =
      Set.range fun c : Fin (p + 1) → S ↦
        c 0 • exteriorPower.ιMulti S p fun i ↦ D (c i.succ) := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x, -, _, ⟨c, rfl⟩, rfl⟩
      exact ⟨Fin.cons x c, by simp⟩
    · rintro _ ⟨c, rfl⟩
      exact Set.smul_mem_smul (Set.mem_univ _) ⟨fun i ↦ c i.succ, rfl⟩
  rw [← hset, Submodule.span_smul_of_span_eq_top Submodule.span_univ,
    Stacks.Crystalline.span_range_ιMulti_eq_top D hD, Submodule.restrictScalars_top]

end Span

/-! ### The de Rham differentials, read on the exterior powers -/

section Differentials

open Stacks.DeRham.DifferentialDescent

universe u

section Source

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- The de Rham differential of `B` over `A` carried by `S`, read as an additive map between the
exterior powers themselves rather than between their `RestrictScalars` synonyms
`Stacks.DeRham.DifferentialDescent.SrcA`.  Spelling the synonyms out is what keeps a goal
mentioning the differential type-correct: `SrcA A B q` and `⋀[B]^q Ω[B⁄A]` are equal only after
unfolding `RestrictScalars`. -/
public noncomputable def _root_.Stacks.Crystalline.sourceDifferential (S : SourceDeRham A B) (q : ℕ) :
    (⋀[B]^q (Ω[B⁄A])) →+ (⋀[B]^(q + 1) (Ω[B⁄A])) where
  toFun y := RestrictScalars.addEquiv A B _ (S.d q ((RestrictScalars.addEquiv A B _).symm y))
  map_zero' := by simp
  map_add' x y := by simp

/-- The defining rule of the de Rham differential, on the generators
`b₀ · (d b₁ ∧ ⋯ ∧ d b_q)`. -/
public lemma _root_.Stacks.Crystalline.sourceDifferential_srcGen (S : SourceDeRham A B) (q : ℕ) (f : Fin (q + 1) → B) :
    Stacks.Crystalline.sourceDifferential S q (srcGen q f) = srcGenRes q f := S.gen q f

/-- The de Rham differential of `B` over `A` is a complex. -/
public lemma _root_.Stacks.Crystalline.sourceDifferential_comp_self (S : SourceDeRham A B) (q : ℕ)
    (x : ⋀[B]^q (Ω[B⁄A])) :
    Stacks.Crystalline.sourceDifferential S (q + 1) (Stacks.Crystalline.sourceDifferential S q x) = 0 := by
  have h := LinearMap.congr_fun (S.complex q)
    ((RestrictScalars.addEquiv A B (⋀[B]^q (Ω[B⁄A]))).symm x)
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h
  exact h

end Source

section Target

variable {A B Omega : Type u} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup Omega] [Module B Omega]

/-- A candidate family of descended differentials, read as an additive map between the exterior
powers themselves rather than between their `RestrictScalars` synonyms
`Stacks.DeRham.DifferentialDescent.TgtA`. -/
public noncomputable def _root_.Stacks.Crystalline.descendedDifferential
    (dΩ : ∀ p, TgtA A B Omega p →ₗ[A] TgtA A B Omega (p + 1)) (p : ℕ) :
    (⋀[B]^p Omega) →+ (⋀[B]^(p + 1) Omega) where
  toFun ω := RestrictScalars.addEquiv A B _ (dΩ p ((RestrictScalars.addEquiv A B _).symm ω))
  map_zero' := by simp
  map_add' x y := by simp

/-- `descendedDifferential dΩ p` applies `dΩ p` to a form, read through the `RestrictScalars`
synonyms on both sides. -/
public lemma _root_.Stacks.Crystalline.descendedDifferential_apply
    (dΩ : ∀ p, TgtA A B Omega p →ₗ[A] TgtA A B Omega (p + 1)) (p : ℕ) (ω : ⋀[B]^p Omega) :
    Stacks.Crystalline.descendedDifferential dΩ p ω = RestrictScalars.addEquiv A B _ (dΩ p ω) := rfl

/-- The squares of Tag 07HY, read on the exterior powers: a candidate family of descended
differentials commutes with `⋀^p π` precisely when it agrees with the de Rham differential of
`B` over `A` after applying `⋀^p π`. -/
public lemma _root_.Stacks.Crystalline.descendedDifferential_commutes (S : SourceDeRham A B) (π : Ω[B⁄A] →ₗ[B] Omega)
    (dΩ : ∀ p, TgtA A B Omega p →ₗ[A] TgtA A B Omega (p + 1)) (hcomm : S.Commutes π dΩ)
    (p : ℕ) (x : ⋀[B]^p (Ω[B⁄A])) :
    Stacks.Crystalline.descendedDifferential dΩ p (exteriorPower.map p π x) =
      exteriorPower.map (p + 1) π (Stacks.Crystalline.sourceDifferential S p x) :=
  hcomm p x

end Target

end Differentials

/-! ### Connections -/

section Defs

open scoped TensorProduct

/-- An additive connection on a `B`-module `M` relative to a map from the Kähler
differentials of `B` over `A` to a `B`-module `Ω`. -/
@[stacks 07I0 "connection"]
public structure _root_.Stacks.Crystalline.Connection
    (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    {Omega : Type*} [AddCommGroup Omega] [Module B Omega]
    (pi : Ω[B⁄A] →ₗ[B] Omega)
    (M : Type*) [AddCommGroup M] [Module B M] where
  /-- The underlying additive map of a connection. -/
  toAddMonoidHom : M →+ (M ⊗[B] Omega)
  /-- The Leibniz rule for a connection. -/
  leibniz' : ∀ (b : B) (m : M),
    toAddMonoidHom (b • m) =
      b • toAddMonoidHom m + m ⊗ₜ[B] pi (KaehlerDifferential.D A B b)

namespace Connection

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  {Omega : Type*} [AddCommGroup Omega] [Module B Omega]
  {pi : Ω[B⁄A] →ₗ[B] Omega}
  {M : Type*} [AddCommGroup M] [Module B M]

/-- A connection coerces to its underlying function. -/
public instance _root_.Stacks.Crystalline.Connection.instCoeFunForallTensorProduct : CoeFun (Stacks.Crystalline.Connection A B pi M) (fun _ ↦ M → M ⊗[B] Omega) where
  coe nabla := nabla.toAddMonoidHom

/-- Connections preserve zero. -/
@[simp]
public theorem _root_.Stacks.Crystalline.Connection.map_zero (nabla : Stacks.Crystalline.Connection A B pi M) : nabla 0 = 0 :=
  nabla.toAddMonoidHom.map_zero

/-- Connections preserve addition. -/
@[simp]
public theorem _root_.Stacks.Crystalline.Connection.map_add (nabla : Stacks.Crystalline.Connection A B pi M) (m n : M) :
    nabla (m + n) = nabla m + nabla n :=
  nabla.toAddMonoidHom.map_add m n

/-- The Leibniz rule for a connection. -/
public theorem _root_.Stacks.Crystalline.Connection.leibniz (nabla : Stacks.Crystalline.Connection A B pi M) (b : B) (m : M) :
    nabla (b • m) =
      b • nabla m + m ⊗ₜ[B] pi (KaehlerDifferential.D A B b) :=
  nabla.leibniz' b m

/-- Two connections are equal if they agree on every element. -/
@[ext]
public theorem _root_.Stacks.Crystalline.Connection.ext {nabla nabla' : Stacks.Crystalline.Connection A B pi M}
    (h : ∀ m, nabla m = nabla' m) : nabla = nabla' := by
  cases nabla; cases nabla'; congr 1; exact AddMonoidHom.ext h

end Connection

end Defs

/-! ### Extending a connection to differential forms -/

section Extended

open scoped TensorProduct

open Stacks.DeRham.DifferentialDescent

universe u v

variable {A B Omega : Type u} {M : Type v}
  [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup Omega] [Module B Omega]
  [AddCommGroup M] [Module B M]

/-- The values of the descended differential `d = π ∘ D` span the target `Omega` over `B`, since
the universal derivation spans `Ω[B⁄A]` and `π` is surjective. -/
public theorem _root_.Stacks.Crystalline.targetD_span (π : Ω[B⁄A] →ₗ[B] Omega)
    (hπ : Function.Surjective π) :
    Submodule.span B (Set.range (SourceDeRham.targetD π)) = ⊤ := by
  have heq : Set.range (SourceDeRham.targetD π) =
      π '' Set.range (KaehlerDifferential.D A B) := Set.range_comp _ _
  rw [heq, ← Submodule.map_span, KaehlerDifferential.span_range_derivation,
    Submodule.map_top, LinearMap.range_eq_top.mpr hπ]

open Pointwise in
private theorem _root_.Stacks.Crystalline.targetFormGenerators_span
    (π : Ω[B⁄A] →ₗ[B] Omega) (hπ : Function.Surjective π) (p : ℕ)
    [Module A Omega] [IsScalarTower A B Omega] :
    Submodule.span A
      (Set.range fun b : Fin (p + 1) → B =>
        b 0 • exteriorPower.ιMulti B p fun i => SourceDeRham.targetD π (b i.succ)) = ⊤ :=
  Stacks.Crystalline.span_range_smul_ιMulti_eq_top (R := A) (SourceDeRham.targetD π) (Stacks.Crystalline.targetD_span π hπ) p

private theorem _root_.Stacks.Crystalline.descendedDifferential_leibniz
    (π : Ω[B⁄A] →ₗ[B] Omega) (dΩ : ∀ p, TgtA A B Omega p →ₗ[A] TgtA A B Omega (p + 1))
    (hπ : Function.Surjective π) (hrule : SourceDeRham.SatisfiesRule π dΩ) (p : ℕ)
    [Module A Omega] [IsScalarTower A B Omega] (b : B)
    (ω : ⋀[B]^p Omega) :
    Stacks.Crystalline.descendedDifferential dΩ p (b • ω) =
      b • Stacks.Crystalline.descendedDifferential dΩ p ω + Stacks.Crystalline.leftWedge p (SourceDeRham.targetD π b) ω := by
  let e := RestrictScalars.addEquiv A B (⋀[B]^(p + 1) Omega)
  let ei := RestrictScalars.addEquiv A B (⋀[B]^p Omega)
  let _ : Module B (RestrictScalars A B (⋀[B]^p Omega)) :=
    RestrictScalars.moduleOrig A B (⋀[B]^p Omega)
  let _ : Module B (RestrictScalars A B (⋀[B]^(p + 1) Omega)) :=
    RestrictScalars.moduleOrig A B (⋀[B]^(p + 1) Omega)
  change e (dΩ p (ei.symm (b • ω))) = b • e (dΩ p (ei.symm ω)) +
    Stacks.Crystalline.leftWedge p (SourceDeRham.targetD π b) ω
  classical
  have hmem : ω ∈ Submodule.span A
      (Set.range fun c : Fin (p + 1) → B =>
        c 0 • exteriorPower.ιMulti B p fun i => SourceDeRham.targetD π (c i.succ)) := by
    rw [Stacks.Crystalline.targetFormGenerators_span π hπ p]
    exact Submodule.mem_top
  induction hmem using Submodule.span_induction with
  | mem v hv =>
      obtain ⟨c, rfl⟩ := hv
      let c' : Fin (p + 1) → B := Fin.cons (b * c 0) (fun i => c i.succ)
      have hmul : b • SourceDeRham.tgtGen π p c = SourceDeRham.tgtGen π p c' := by
        simp [SourceDeRham.tgtGen, c', mul_smul]
      have hmul' : ei.symm (b • SourceDeRham.tgtGen π p c) =
          ei.symm (SourceDeRham.tgtGen π p c') := by
        apply ei.injective
        exact hmul
      change e (dΩ p (ei.symm (b • SourceDeRham.tgtGen π p c))) =
        b • e (dΩ p (ei.symm (SourceDeRham.tgtGen π p c))) +
          Stacks.Crystalline.leftWedge p (SourceDeRham.targetD π b) (SourceDeRham.tgtGen π p c)
      rw [hmul', show ei.symm (SourceDeRham.tgtGen π p c') =
        SourceDeRham.tgtGen π p c' from rfl,
        show ei.symm (SourceDeRham.tgtGen π p c) =
          SourceDeRham.tgtGen π p c from rfl]
      rw [hrule p c', hrule p c]
      change SourceDeRham.tgtGenRes π p c' =
        b • SourceDeRham.tgtGenRes π p c +
          Stacks.Crystalline.leftWedge p (SourceDeRham.targetD π b) (SourceDeRham.tgtGen π p c)
      apply Subtype.ext
      simp only [SourceDeRham.tgtGenRes, SourceDeRham.tgtGen]
      rw [Submodule.coe_add, Submodule.coe_smul, Stacks.Crystalline.leftWedge_coe]
      rw [Stacks.Crystalline.coe_ιMulti_succ, Stacks.Crystalline.coe_ιMulti_succ]
      simp only [c', Fin.cons_zero, Fin.cons_succ]
      simp only [SourceDeRham.targetD]
      have hd : π (KaehlerDifferential.D A B (b * c 0)) =
          b • π (KaehlerDifferential.D A B (c 0)) +
            c 0 • π (KaehlerDifferential.D A B b) := by
        rw [Derivation.leibniz]
        simp only [map_add, map_smul]
      rw [hd]
      simp only [map_add, map_smul]
      rw [Submodule.coe_smul]
      rw [Algebra.mul_smul_comm (c 0)
        (ExteriorAlgebra.ι B (π (KaehlerDifferential.D A B b))) _]
      simp only [add_mul, smul_mul_assoc]
  | zero => simp
  | add v w hv hw ihv ihw =>
      simp only [map_add, smul_add, ihv, ihw, add_assoc]
      abel
  | smul a v hv ih =>
      have hswap : b • (a • v) = algebraMap A B a • (b • v) := by
        rw [IsScalarTower.algebraMap_smul B a (b • v)]
        exact (smul_comm a b v).symm
      have hin : ei.symm (b • (a • v)) = a • ei.symm (b • v) := by
        rw [hswap, RestrictScalars.addEquiv_symm_map_algebraMap_smul]
      have hvsmul : ei.symm (a • v) = a • ei.symm v := by
        rw [show a • v = algebraMap A B a • v from (IsScalarTower.algebraMap_smul B a v).symm,
          RestrictScalars.addEquiv_symm_map_algebraMap_smul]
      rw [hin, map_smul, RestrictScalars.addEquiv_map_smul, ih]
      rw [hvsmul, smul_add, smul_smul]
      have hleft : Stacks.Crystalline.leftWedge p (SourceDeRham.targetD π b) (a • v) =
          algebraMap A B a • Stacks.Crystalline.leftWedge p (SourceDeRham.targetD π b) v := by
        rw [show a • v = algebraMap A B a • v from
          (IsScalarTower.algebraMap_smul B a v).symm, map_smul]
      rw [hleft, map_smul, RestrictScalars.addEquiv_map_smul, smul_smul,
        mul_comm (algebraMap A B a) b]

/-- The biadditive map `(m, ω) ↦ (∇ m) ∧ ω + m ⊗ dΩ ω` whose lift is the extension of a
connection to degree `p`. -/
public noncomputable def _root_.Stacks.Crystalline.connectionFormPair
    (π : Ω[B⁄A] →ₗ[B] Omega)
    (dΩ : ∀ p, TgtA A B Omega p →ₗ[A] TgtA A B Omega (p + 1))
    (nabla : Stacks.Crystalline.Connection A B π M) (p : ℕ) :
    M →+ (⋀[B]^p Omega →+ (M ⊗[B] (⋀[B]^(p + 1) Omega))) where
  toFun m := {
    toFun := fun ω =>
      TensorProduct.map LinearMap.id ((Stacks.Crystalline.leftWedge p).flip ω) (nabla m) +
        m ⊗ₜ[B] Stacks.Crystalline.descendedDifferential dΩ p ω
    map_zero' := by simp
    map_add' := by
      intro ω η
      simp [TensorProduct.map_add_right, TensorProduct.tmul_add]
      abel
  }
  map_zero' := by ext ω; simp
  map_add' := by
    intro m n
    ext ω
    change TensorProduct.map LinearMap.id ((Stacks.Crystalline.leftWedge p).flip ω) (nabla (m + n)) +
        (m + n) ⊗ₜ[B] Stacks.Crystalline.descendedDifferential dΩ p ω =
      (TensorProduct.map LinearMap.id ((Stacks.Crystalline.leftWedge p).flip ω) (nabla m) +
          m ⊗ₜ[B] Stacks.Crystalline.descendedDifferential dΩ p ω) +
        (TensorProduct.map LinearMap.id ((Stacks.Crystalline.leftWedge p).flip ω) (nabla n) +
          n ⊗ₜ[B] Stacks.Crystalline.descendedDifferential dΩ p ω)
    rw [nabla.map_add, TensorProduct.add_tmul]
    simp only [map_add]
    abel

/-- `connectionFormPair` is balanced over `B`: moving a scalar across the tensor sign is absorbed
by the Leibniz rules for the connection and for the descended differential. -/
public theorem _root_.Stacks.Crystalline.connectionFormPair_balance
    (π : Ω[B⁄A] →ₗ[B] Omega)
    (dΩ : ∀ p, TgtA A B Omega p →ₗ[A] TgtA A B Omega (p + 1))
    (hπ : Function.Surjective π) (hrule : SourceDeRham.SatisfiesRule π dΩ)
    (nabla : Stacks.Crystalline.Connection A B π M) (p : ℕ)
    (m : M) (ω : ⋀[B]^p Omega) (b : B) :
    Stacks.Crystalline.connectionFormPair π dΩ nabla p (b • m) ω =
      Stacks.Crystalline.connectionFormPair π dΩ nabla p m (b • ω) := by
  let _ : Module A Omega := Module.compHom Omega (algebraMap A B)
  let _ : IsScalarTower A B Omega := ⟨fun a c x => by
    rw [Algebra.smul_def, mul_smul]
    rfl⟩
  let _ : Module B (RestrictScalars A B (⋀[B]^p Omega)) :=
    RestrictScalars.moduleOrig A B (⋀[B]^p Omega)
  let _ : Module B (RestrictScalars A B (⋀[B]^(p + 1) Omega)) :=
    RestrictScalars.moduleOrig A B (⋀[B]^(p + 1) Omega)
  change TensorProduct.map LinearMap.id ((Stacks.Crystalline.leftWedge p).flip ω) (nabla (b • m)) +
        (b • m) ⊗ₜ[B] Stacks.Crystalline.descendedDifferential dΩ p ω =
      TensorProduct.map LinearMap.id ((Stacks.Crystalline.leftWedge p).flip (b • ω)) (nabla m) +
        m ⊗ₜ[B] Stacks.Crystalline.descendedDifferential dΩ p (b • ω)
  rw [nabla.leibniz]
  have hd := Stacks.Crystalline.descendedDifferential_leibniz π dΩ hπ hrule p b ω
  simp only [map_add, map_smul, TensorProduct.map_tmul, LinearMap.id_apply]
  rw [show TensorProduct.map LinearMap.id (b • (Stacks.Crystalline.leftWedge p).flip ω) =
    b • TensorProduct.map LinearMap.id ((Stacks.Crystalline.leftWedge p).flip ω) from
      TensorProduct.map_smul_right b LinearMap.id ((Stacks.Crystalline.leftWedge p).flip ω),
    LinearMap.smul_apply]
  rw [hd]
  simp only [TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  rw [show ((Stacks.Crystalline.leftWedge p).flip ω) (π (KaehlerDifferential.D A B b)) =
    Stacks.Crystalline.leftWedge p (SourceDeRham.targetD π b) ω from rfl]
  abel

/-- `connectionFormPair` is homogeneous for scalars coming from the base ring `A`. -/
public theorem _root_.Stacks.Crystalline.connectionFormPair_algebraMap_smul
    (π : Ω[B⁄A] →ₗ[B] Omega)
    (dΩ : ∀ p, TgtA A B Omega p →ₗ[A] TgtA A B Omega (p + 1))
    (nabla : Stacks.Crystalline.Connection A B π M) (p : ℕ)
    (m : M) (ω : ⋀[B]^p Omega) (a : A) :
    Stacks.Crystalline.connectionFormPair π dΩ nabla p m (algebraMap A B a • ω) =
      algebraMap A B a • Stacks.Crystalline.connectionFormPair π dΩ nabla p m ω := by
  let _ : Module B (RestrictScalars A B (⋀[B]^p Omega)) :=
    RestrictScalars.moduleOrig A B (⋀[B]^p Omega)
  let _ : Module B (RestrictScalars A B (⋀[B]^(p + 1) Omega)) :=
    RestrictScalars.moduleOrig A B (⋀[B]^(p + 1) Omega)
  change TensorProduct.map LinearMap.id ((Stacks.Crystalline.leftWedge p).flip (algebraMap A B a • ω))
        (nabla m) + m ⊗ₜ[B] Stacks.Crystalline.descendedDifferential dΩ p (algebraMap A B a • ω) =
      algebraMap A B a •
        (TensorProduct.map LinearMap.id ((Stacks.Crystalline.leftWedge p).flip ω) (nabla m) +
          m ⊗ₜ[B] Stacks.Crystalline.descendedDifferential dΩ p ω)
  rw [show (Stacks.Crystalline.leftWedge p).flip (algebraMap A B a • ω) =
      algebraMap A B a • (Stacks.Crystalline.leftWedge p).flip ω from map_smul _ _ _,
    TensorProduct.map_smul_right, LinearMap.smul_apply]
  have hd : Stacks.Crystalline.descendedDifferential dΩ p (algebraMap A B a • ω) =
      algebraMap A B a • Stacks.Crystalline.descendedDifferential dΩ p ω := by
    change RestrictScalars.addEquiv A B _ (dΩ p ((RestrictScalars.addEquiv A B
        (⋀[B]^p Omega)).symm (algebraMap A B a • ω))) =
      algebraMap A B a • RestrictScalars.addEquiv A B _
        (dΩ p ((RestrictScalars.addEquiv A B (⋀[B]^p Omega)).symm ω))
    rw [RestrictScalars.addEquiv_symm_map_algebraMap_smul, map_smul,
      RestrictScalars.addEquiv_map_smul]
  rw [hd, TensorProduct.tmul_smul, ← smul_add]

/-- The extension of a connection to degree `p`, as an additive map. -/
public noncomputable def _root_.Stacks.Crystalline.connectionFormAddMap
    (π : Ω[B⁄A] →ₗ[B] Omega)
    (dΩ : ∀ p, TgtA A B Omega p →ₗ[A] TgtA A B Omega (p + 1))
    (hπ : Function.Surjective π) (hrule : SourceDeRham.SatisfiesRule π dΩ)
    (nabla : Stacks.Crystalline.Connection A B π M) (p : ℕ) :
    M ⊗[B] (⋀[B]^p Omega) →+ M ⊗[B] (⋀[B]^(p + 1) Omega) :=
  TensorProduct.liftAddHom (Stacks.Crystalline.connectionFormPair π dΩ nabla p)
    (by
      intro b m ω
      exact Stacks.Crystalline.connectionFormPair_balance π dΩ hπ hrule nabla p m ω b)

private theorem _root_.Stacks.Crystalline.connectionFormAddMap_tmul
    (π : Ω[B⁄A] →ₗ[B] Omega)
    (dΩ : ∀ p, TgtA A B Omega p →ₗ[A] TgtA A B Omega (p + 1))
    (hπ : Function.Surjective π) (hrule : SourceDeRham.SatisfiesRule π dΩ)
    (nabla : Stacks.Crystalline.Connection A B π M) (p : ℕ)
    (m : M) (ω : ⋀[B]^p Omega) :
    Stacks.Crystalline.connectionFormAddMap π dΩ hπ hrule nabla p (m ⊗ₜ[B] ω) =
      Stacks.Crystalline.connectionFormPair π dΩ nabla p m ω := rfl

private theorem _root_.Stacks.Crystalline.connectionFormAddMap_algebraMap_smul
    (π : Ω[B⁄A] →ₗ[B] Omega)
    (dΩ : ∀ p, TgtA A B Omega p →ₗ[A] TgtA A B Omega (p + 1))
    (hπ : Function.Surjective π) (hrule : SourceDeRham.SatisfiesRule π dΩ)
    (nabla : Stacks.Crystalline.Connection A B π M) (p : ℕ)
    (a : A) (x : M ⊗[B] (⋀[B]^p Omega)) :
    Stacks.Crystalline.connectionFormAddMap π dΩ hπ hrule nabla p (algebraMap A B a • x) =
      algebraMap A B a • Stacks.Crystalline.connectionFormAddMap π dΩ hπ hrule nabla p x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
      simp only [smul_add, map_add, hx, hy]
  | tmul m ω =>
      rw [TensorProduct.smul_tmul' (R := B) (R' := B) (algebraMap A B a) m ω]
      rw [TensorProduct.smul_tmul (R := B) (R' := B),
        Stacks.Crystalline.connectionFormAddMap_tmul, Stacks.Crystalline.connectionFormAddMap_tmul,
        Stacks.Crystalline.connectionFormPair_algebraMap_smul]

/-- The extension of a connection to degree `p`, as an `A`-linear map between the
`RestrictScalars` synonyms. -/
public noncomputable def _root_.Stacks.Crystalline.connectionFormLinearMap
    (π : Ω[B⁄A] →ₗ[B] Omega)
    (dΩ : ∀ p, TgtA A B Omega p →ₗ[A] TgtA A B Omega (p + 1))
    (hπ : Function.Surjective π) (hrule : SourceDeRham.SatisfiesRule π dΩ)
    (nabla : Stacks.Crystalline.Connection A B π M) (p : ℕ) :
    RestrictScalars A B (M ⊗[B] (⋀[B]^p Omega)) →ₗ[A]
      RestrictScalars A B (M ⊗[B] (⋀[B]^(p + 1) Omega)) where
  toFun x := (RestrictScalars.addEquiv A B _).symm
    (Stacks.Crystalline.connectionFormAddMap π dΩ hπ hrule nabla p (RestrictScalars.addEquiv A B _ x))
  map_add' x y := by simp [Stacks.Crystalline.connectionFormAddMap]
  map_smul' a x := by
    apply (RestrictScalars.addEquiv A B _).injective
    simp only [RestrictScalars.addEquiv_map_smul]
    exact Stacks.Crystalline.connectionFormAddMap_algebraMap_smul π dΩ hπ hrule nabla p a
      (RestrictScalars.addEquiv A B _ x)

/-- An extension of a connection to differential forms. The field `toLinearMap p` is the map
from degree `p` to degree `p + 1`; `map_tmul` records its defining formula. -/
public structure _root_.Stacks.Crystalline.ExtendedConnection
    (S : SourceDeRham A B) (π : Ω[B⁄A] →ₗ[B] Omega)
    (nabla : Stacks.Crystalline.Connection A B π M) where
  /-- The de Rham differential descended to the exterior powers of `Omega`. -/
  deRhamDifferential : ∀ p, TgtA A B Omega p →ₗ[A] TgtA A B Omega (p + 1)
  /-- The descended differential makes the defining squares commute. -/
  commutes : S.Commutes π deRhamDifferential
  /-- The extension of the connection in every degree. -/
  toLinearMap : ∀ p, RestrictScalars A B (M ⊗[B] (⋀[B]^p Omega)) →ₗ[A]
    RestrictScalars A B (M ⊗[B] (⋀[B]^(p + 1) Omega))
  /-- The extended connection on a pure tensor. -/
  map_tmul : ∀ (p : ℕ) (m : M) (omega : ⋀[B]^p Omega),
    RestrictScalars.addEquiv A B _ (toLinearMap p (m ⊗ₜ[B] omega)) =
      TensorProduct.map LinearMap.id ((Stacks.Crystalline.leftWedge p).flip omega) (nabla m) +
        m ⊗ₜ[B]
          RestrictScalars.addEquiv A B _ (deRhamDifferential p omega)

/-- A connection extends to the tensor products with all exterior powers of `Omega`. On a pure
tensor its value is the wedge of the connection term with the form, plus the coefficient tensored
with the descended de Rham differential of the form.

`S` is not de Rham data: `Stacks.DeRham.DifferentialDescent.sourceDeRham` constructs the de Rham
complex of `B` over `A` ([Stacks, Tag 0FKF]) and
`Stacks.DeRham.DifferentialDescent.SourceDeRham.eq_sourceDeRham` proves it is the only term of
`SourceDeRham A B`, so `S` names that complex; its square-zero property is derived from the
defining rule on generators by `Stacks.DeRham.DifferentialDescent.comp_eq_zero_of_gen`.  The
quotient `π : Ω[B⁄A] → Omega` with `hπ` and `hgen` is the setting [Stacks, Tag 07I0] itself
fixes, by reference to [Stacks, Tag 07HY]. -/
@[stacks 07I0 "extended_connection. The extension of a connection to M ⊗ ⋀^p Omega in every \
degree, with the displayed formula on pure tensors. The de Rham differentials of B over A are \
constructed, in Stacks.DeRham.DifferentialDescent.sourceDeRham, and \
SourceDeRham.eq_sourceDeRham proves that term is the only one of SourceDeRham A B, so the binder \
S names the de Rham complex of 0FKF; its complex property d ∘ d = 0 follows from the defining \
rule on generators by comp_eq_zero_of_gen. The binders π, hπ, hgen are the quotient of the \
differentials that the tag itself fixes, by reference to 07HY"]
public noncomputable def _root_.Stacks.Crystalline.extendedConnection
    (S : SourceDeRham A B) (π : Ω[B⁄A] →ₗ[B] Omega)
    (hπ : Function.Surjective π) (hgen : S.GenerationHypothesis π)
    (nabla : Stacks.Crystalline.Connection A B π M) : Stacks.Crystalline.ExtendedConnection S π nabla := by
  let dΩ := Classical.choose (Stacks.exists_unique_quotient_deRhamDifferential S π hπ hgen)
  have hdΩ := Classical.choose_spec (Stacks.exists_unique_quotient_deRhamDifferential S π hπ hgen)
  rcases hdΩ with ⟨hcomm, hrule, _⟩
  exact {
    deRhamDifferential := dΩ
    commutes := hcomm
    toLinearMap := fun p => Stacks.Crystalline.connectionFormLinearMap π dΩ hπ hrule nabla p
    map_tmul := by
      intro p m omega
      change Stacks.Crystalline.connectionFormAddMap π dΩ hπ hrule nabla p (m ⊗ₜ[B] omega) = _
      rw [Stacks.Crystalline.connectionFormAddMap_tmul]
      rfl
  }

end Extended

/-! ### Integrable connections -/

section Integrable

open scoped TensorProduct

namespace Connection

open Stacks.DeRham.DifferentialDescent

universe u v

variable {A B Omega : Type u} {M : Type v}
  [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup Omega] [Module B Omega]
  [AddCommGroup M] [Module B M]

/-- A connection is integrable if its composite with its canonical extension from one-forms to
two-forms is zero.

As in `Crystalline.extendedConnection`, `S` is not de Rham data: it can only be
`Stacks.DeRham.DifferentialDescent.sourceDeRham A B`, the de Rham complex of [Stacks, Tag 0FKF],
by `Stacks.DeRham.DifferentialDescent.SourceDeRham.eq_sourceDeRham`. -/
@[stacks 07I0 "integrable_connection. Vanishing of the composite M → M ⊗ Ω^1 → M ⊗ Ω^2 of a \
connection with its own degree-one extension. As for extended_connection, the de Rham \
differentials are constructed in Stacks.DeRham.DifferentialDescent.sourceDeRham and \
SourceDeRham.eq_sourceDeRham proves the binder S admits that term alone"]
public noncomputable def _root_.Stacks.Crystalline.Connection.IsIntegrable
    (S : SourceDeRham A B) (pi : Ω[B⁄A] →ₗ[B] Omega)
    (hpi : Function.Surjective pi) (hgen : S.GenerationHypothesis pi)
    (nabla : Stacks.Crystalline.Connection A B pi M) : Prop :=
  let extended := Stacks.Crystalline.extendedConnection S pi hpi hgen nabla
  ∀ m : M,
    extended.toLinearMap 1
      (TensorProduct.map LinearMap.id
        (exteriorPower.oneEquiv B Omega).symm.toLinearMap (nabla m)) = 0

/-- Integrability is equivalent to the vanishing of the displayed composite from the
connection to its canonical degree-one extension. -/
public theorem _root_.Stacks.Crystalline.Connection.isIntegrable_iff_comp_eq_zero
    (S : SourceDeRham A B) (pi : Ω[B⁄A] →ₗ[B] Omega)
    (hpi : Function.Surjective pi) (hgen : S.GenerationHypothesis pi)
    (nabla : Stacks.Crystalline.Connection A B pi M) :
    Stacks.Crystalline.Connection.IsIntegrable S pi hpi hgen nabla ↔
      ∀ m : M,
        (Stacks.Crystalline.extendedConnection S pi hpi hgen nabla).toLinearMap 1
          (TensorProduct.map LinearMap.id
            (exteriorPower.oneEquiv B Omega).symm.toLinearMap (nabla m)) = 0 :=
  Iff.rfl

/-- The curvature composite of an integrable connection vanishes on every section. -/
public theorem _root_.Stacks.Crystalline.Connection.IsIntegrable.comp_eq_zero
    {S : SourceDeRham A B} {pi : Ω[B⁄A] →ₗ[B] Omega}
    {hpi : Function.Surjective pi} {hgen : S.GenerationHypothesis pi}
    {nabla : Stacks.Crystalline.Connection A B pi M}
    (h : Stacks.Crystalline.Connection.IsIntegrable S pi hpi hgen nabla) (m : M) :
    (Stacks.Crystalline.extendedConnection S pi hpi hgen nabla).toLinearMap 1
      (TensorProduct.map LinearMap.id
        (exteriorPower.oneEquiv B Omega).symm.toLinearMap (nabla m)) = 0 :=
  (Stacks.Crystalline.Connection.isIntegrable_iff_comp_eq_zero S pi hpi hgen nabla).mp h m

/-- A connection whose canonical curvature composite vanishes is integrable. -/
public theorem _root_.Stacks.Crystalline.Connection.isIntegrable_of_comp_eq_zero
    {S : SourceDeRham A B} {pi : Ω[B⁄A] →ₗ[B] Omega}
    {hpi : Function.Surjective pi} {hgen : S.GenerationHypothesis pi}
    {nabla : Stacks.Crystalline.Connection A B pi M}
    (h : ∀ m : M,
      (Stacks.Crystalline.extendedConnection S pi hpi hgen nabla).toLinearMap 1
        (TensorProduct.map LinearMap.id
          (exteriorPower.oneEquiv B Omega).symm.toLinearMap (nabla m)) = 0) :
    Stacks.Crystalline.Connection.IsIntegrable S pi hpi hgen nabla :=
  (Stacks.Crystalline.Connection.isIntegrable_iff_comp_eq_zero S pi hpi hgen nabla).mpr h

end Connection

end Integrable

end Crystalline

end
