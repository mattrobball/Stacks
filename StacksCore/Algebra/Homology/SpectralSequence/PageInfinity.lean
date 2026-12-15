module

public import Mathlib.Order.Int.LeastGreatest
public import StacksCore.Algebra.Homology.SpectralSequence.EdgeStep

/-!
# The infinity page of a spectral sequence

Port of `Mathlib/Algebra/Homology/SpectralSequence/PageInfinity.lean` from mathlib#25848
(Joël Riou, head 2f4d873c95, not yet merged; Copyright (c) 2024 Joël Riou, released under the
Apache 2.0 license); delete when the pin includes it. Names, statements and namespace are
upstream's; proofs may differ (the upstream `set_option` workarounds are not used).
**Everything in this file is temporary and is expected to be deleted** when the pin includes
mathlib#25848.

For `E : SpectralSequence C c r₀` and a position `pq`, `E.HasPageInfinityAt pq` says that from
some page on all differentials into `pq` vanish and from some page on all differentials out of
`pq` vanish; `E.rToMin pq`, `E.rFromMin pq` are the least such pages and `E.rMin pq` their
maximum, from which the object at `pq` is constant. The infinity page `E.pageInfinity pq : C` is
`(E.page (E.rMin pq)).X pq` in that case and `0` otherwise, and
`E.pageInfinityIso pq r : E.pageInfinity pq ≅ (E.page r).X pq` for every page `r` with
`E.HasEdgeMonoAtFrom pq r` and `E.HasEdgeEpiAtFrom pq r` (`rToMin pq ≤ r`, `rFromMin pq ≤ r`),
through the composites `edgeMonoSteps`/`edgeEpiSteps` of the one-step edge maps of `EdgeStep`;
`edgeMono pq r : E_∞ ⟶ E_r` and `edgeEpi pq r : E_r ⟶ E_∞` are the edge maps to and from the
infinity page, `Hom.mapPageInfinity` the functoriality, and the last section gives the edge
classes of a first quadrant cohomological spectral sequence.

In Stacks' terms (011O, `StacksCore.Algebra.Homology.SpectralSequence.Tower`): `pageInfinity pq` is
the limit `E_∞ = Z_∞/B_∞` whenever the towers `B_r ⊆ Z_r` at `pq` stabilise, and is `0`
otherwise, where Stacks' `E_∞` may still exist; the general `Z_∞/B_∞` without stabilisation is
not given a separate definition.

Everything in upstream's file is ported except the root-level `Set.has_min_of_ℤ`, replaced by
Mathlib's `Int.exists_least_of_bdd` (hence the import `Mathlib.Order.Int.LeastGreatest`).
Other divergences: `attribute [local instance] epi_comp` is dropped (`epi_comp` is an instance
at the pin); the deprecated `dif_pos`/`dif_neg` become `dite_eq_left`/`dite_eq_right`; the lemma
`rMin_LE` is new (it gives the proof stored in `pageInfinityIso` the syntactic type
`E.rMin pq ≤ r`, which `simp` needs to apply the `edgeIsoSteps` projections); the four lemmas
upstream proves under `set_option backward.defeqAttrib.useBackward true`
(`edgeMono_edgeMonoSteps`, `pageInfinityIso_hom_edgeMonoSteps'` and their duals) are re-proved
by a case split, with `edgeMono_eq_pageInfinityIso_hom`/`edgeEpi_eq_pageInfinityIso_inv` proved
directly and placed before the primed lemmas; the two `change`-based `2 → 3` instances use
`hasEdgeMonoAtFrom_of_GE`/`hasEdgeEpiAtFrom_of_GE`, and the `change`-based `have` in
`Hom.isIso_mapPageInfinity_of_isIso_hom` is dropped (`IsIso (φ.f i)` is an instance at the pin).
-/

@[expose] public section

namespace Stacks
namespace CategoryTheory
open scoped _root_.CategoryTheory

open _root_.CategoryTheory.Category ZeroObject

variable {C : Type*} [Category* C] [CategoryTheory.Abelian C]
  {ι : Type*} {c : ℤ → ComplexShape ι} {r₀ : ℤ}

namespace SpectralSequence
open scoped _root_.CategoryTheory.SpectralSequence

variable (E : CategoryTheory.SpectralSequence C c r₀)

/-- A spectral sequence `E` has an infinity page at the position `pq` if, from some page on,
all the differentials into `pq` vanish and, from some (possibly different) page on, all the
differentials out of `pq` vanish. Upstream: mathlib#25848. -/
class HasPageInfinityAt (pq : ι) : Prop where
  /-- from some page on, all the differentials into `pq` vanish -/
  nonempty_hasEdgeMonoSet : ((hasEdgeMonoSet E pq)).Nonempty
  /-- from some page on, all the differentials out of `pq` vanish -/
  nonempty_hasEdgeEpiSet : ((hasEdgeEpiSet E pq)).Nonempty

section

variable (pq : ι) [(CategoryTheory.SpectralSequence.HasPageInfinityAt E pq)]

/-- The set of pages from which all differentials into `pq` vanish is nonempty. -/
lemma nonempty_hasEdgeMonoSet :
    ((hasEdgeMonoSet E pq)).Nonempty :=
  HasPageInfinityAt.nonempty_hasEdgeMonoSet

/-- The set of pages from which all differentials out of `pq` vanish is nonempty. -/
lemma nonempty_hasEdgeEpiSet :
    ((hasEdgeEpiSet E pq)).Nonempty :=
  HasPageInfinityAt.nonempty_hasEdgeEpiSet

/-- The page chosen by `Int.exists_least_of_bdd` in a nonempty set bounded below by `r₀` is the
least element of the set. -/
private lemma choose_least_spec (S : Set ℤ) (hS : ∀ r ∈ S, r₀ ≤ r) (h : S.Nonempty) :
    (Int.exists_least_of_bdd (P := (· ∈ S)) ⟨r₀, hS⟩ h).choose ∈ S ∧
      ∀ r ∈ S, (Int.exists_least_of_bdd (P := (· ∈ S)) ⟨r₀, hS⟩ h).choose ≤ r :=
  (Int.exists_least_of_bdd (P := (· ∈ S)) ⟨r₀, hS⟩ h).choose_spec

/-- The least page from which all the differentials into `pq` vanish. -/
noncomputable def rToMin : ℤ :=
  (Int.exists_least_of_bdd (P := (· ∈ (hasEdgeMonoSet E pq))) ⟨r₀, fun _ hx ↦ hx.1⟩
    ((CategoryTheory.SpectralSequence.nonempty_hasEdgeMonoSet E pq))).choose

/-- `E.rToMin pq` belongs to `E.hasEdgeMonoSet pq`. -/
lemma rToMin_mem : (CategoryTheory.SpectralSequence.rToMin E pq) ∈ (hasEdgeMonoSet E pq) :=
  (choose_least_spec ((hasEdgeMonoSet E pq)) (fun _ hx ↦ hx.1) ((CategoryTheory.SpectralSequence.nonempty_hasEdgeMonoSet E pq))).1

/-- `E.rToMin pq` is the least element of `E.hasEdgeMonoSet pq`. -/
lemma rToMin_LE (r : ℤ) (hr : r ∈ (hasEdgeMonoSet E pq)) :
    (CategoryTheory.SpectralSequence.rToMin E pq) ≤ r :=
  (choose_least_spec ((hasEdgeMonoSet E pq)) (fun _ hx ↦ hx.1) ((CategoryTheory.SpectralSequence.nonempty_hasEdgeMonoSet E pq))).2 r hr

/-- `E.rToMin pq` is at least the starting page `r₀`. -/
lemma LE_rToMin :
    r₀ ≤ (CategoryTheory.SpectralSequence.rToMin E pq) :=
  ((CategoryTheory.SpectralSequence.rToMin_mem E pq)).1

/-- The least page from which all the differentials out of `pq` vanish. -/
noncomputable def rFromMin : ℤ :=
  (Int.exists_least_of_bdd (P := (· ∈ (hasEdgeEpiSet E pq))) ⟨r₀, fun _ hx ↦ hx.1⟩
    ((CategoryTheory.SpectralSequence.nonempty_hasEdgeEpiSet E pq))).choose

/-- `E.rFromMin pq` belongs to `E.hasEdgeEpiSet pq`. -/
lemma rFromMin_mem : (CategoryTheory.SpectralSequence.rFromMin E pq) ∈ (hasEdgeEpiSet E pq) :=
  (choose_least_spec ((hasEdgeEpiSet E pq)) (fun _ hx ↦ hx.1) ((CategoryTheory.SpectralSequence.nonempty_hasEdgeEpiSet E pq))).1

/-- `E.rFromMin pq` is the least element of `E.hasEdgeEpiSet pq`. -/
lemma rFromMin_LE (r : ℤ) (hr : r ∈ (hasEdgeEpiSet E pq)) :
    (CategoryTheory.SpectralSequence.rFromMin E pq) ≤ r :=
  (choose_least_spec ((hasEdgeEpiSet E pq)) (fun _ hx ↦ hx.1) ((CategoryTheory.SpectralSequence.nonempty_hasEdgeEpiSet E pq))).2 r hr

/-- `E.rFromMin pq` is at least the starting page `r₀`. -/
lemma LE_rFromMin :
    r₀ ≤ (CategoryTheory.SpectralSequence.rFromMin E pq) :=
  ((CategoryTheory.SpectralSequence.rFromMin_mem E pq)).1

/-- The least page from which the object at `pq` is stable: all differentials into and out
of `pq` vanish from `E.rMin pq` on. -/
noncomputable def rMin : ℤ := max ((CategoryTheory.SpectralSequence.rToMin E pq)) ((CategoryTheory.SpectralSequence.rFromMin E pq))

/-- `E.rFromMin pq ≤ E.rMin pq`. -/
lemma rFromMin_LE_rMin : (CategoryTheory.SpectralSequence.rFromMin E pq) ≤ (CategoryTheory.SpectralSequence.rMin E pq) := le_max_right _ _

/-- `E.rToMin pq ≤ E.rMin pq`. -/
lemma rToMin_LE_rMin : (CategoryTheory.SpectralSequence.rToMin E pq) ≤ (CategoryTheory.SpectralSequence.rMin E pq) := le_max_left _ _

/-- `E.rMin pq` is at least the starting page `r₀`. -/
lemma LE_rMin :
    r₀ ≤ (CategoryTheory.SpectralSequence.rMin E pq) :=
  ((CategoryTheory.SpectralSequence.LE_rFromMin E pq)).trans ((CategoryTheory.SpectralSequence.rFromMin_LE_rMin E pq))

end

/-- The differentials into `pq'` vanish on every page `r ≥ E.rToMin pq'`. -/
lemma d_to_eq_zero (r : ℤ) (pq pq' : ι) [(CategoryTheory.SpectralSequence.HasPageInfinityAt E pq')]
    (hr : (CategoryTheory.SpectralSequence.rToMin E pq') ≤ r) :
    (E.page r (by have := (CategoryTheory.SpectralSequence.LE_rToMin E pq'); lia)).d pq pq' = 0 := by
  have := ((CategoryTheory.SpectralSequence.rToMin_mem E pq')).2 _ hr
  simp

/-- The differentials out of `pq` vanish on every page `r ≥ E.rFromMin pq`. -/
lemma d_from_eq_zero (r : ℤ) (pq pq' : ι) [(CategoryTheory.SpectralSequence.HasPageInfinityAt E pq)]
    (hr : (CategoryTheory.SpectralSequence.rFromMin E pq) ≤ r) :
    (E.page r (by have := (CategoryTheory.SpectralSequence.LE_rFromMin E pq); lia)).d pq pq' = 0 := by
  have := ((CategoryTheory.SpectralSequence.rFromMin_mem E pq)).2 _ hr
  simp

/-- `E.HasEdgeMonoAt pq r` holds for every page `r ≥ E.rToMin pq`. -/
lemma hasEdgeMonoAt_of_rToMin_LE (pq : ι) [(CategoryTheory.SpectralSequence.HasPageInfinityAt E pq)] (r : ℤ)
    (hr : (CategoryTheory.SpectralSequence.rToMin E pq) ≤ r) :
    (HasEdgeMonoAt E pq r) where
  le := ((CategoryTheory.SpectralSequence.LE_rToMin E pq)).trans hr
  zero pq' := (CategoryTheory.SpectralSequence.d_to_eq_zero E r pq' pq hr)

/-- `E.HasEdgeEpiAt pq r` holds for every page `r ≥ E.rFromMin pq`. -/
lemma hasEdgeEpiAt_of_rFromMin_LE (pq : ι) [(CategoryTheory.SpectralSequence.HasPageInfinityAt E pq)] (r : ℤ)
    (hr : (CategoryTheory.SpectralSequence.rFromMin E pq) ≤ r) :
    (HasEdgeEpiAt E pq r) where
  le := ((CategoryTheory.SpectralSequence.LE_rFromMin E pq)).trans hr
  zero pq' := (CategoryTheory.SpectralSequence.d_from_eq_zero E r pq pq' hr)

section

variable (pq : ι) (r : ℤ) [(CategoryTheory.SpectralSequence.HasPageInfinityAt E pq)]

/-- All the differentials into `pq` vanish from the page `r` on, i.e. `E.rToMin pq ≤ r`. -/
class HasEdgeMonoAtFrom : Prop where
  /-- `E.rToMin pq ≤ r` -/
  le : (CategoryTheory.SpectralSequence.rToMin E pq) ≤ r

/-- `E.HasEdgeMonoAtFrom pq (E.rToMin pq)`. -/
instance : (CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E pq ((CategoryTheory.SpectralSequence.rToMin E pq))) where
  le := by rfl

/-- `E.HasEdgeMonoAtFrom pq (E.rMin pq)`. -/
instance : (CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E pq ((CategoryTheory.SpectralSequence.rMin E pq))) where
  le := (CategoryTheory.SpectralSequence.rToMin_LE_rMin E pq)

/-- Constructor for `HasEdgeMonoAtFrom`. -/
lemma HasEdgeMonoAtFrom.mk' (h : ∀ (k : ℕ), (HasEdgeMonoAt E pq (r + k)))
    (hr : r₀ ≤ r := by lia) :
    (CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E pq r) where
  le := (CategoryTheory.SpectralSequence.rToMin_LE E _ _ ⟨hr, fun r' hr' ↦ by
    obtain ⟨k, rfl⟩ := Int.le.dest hr'
    infer_instance⟩)

variable [(CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E pq r)]

/-- `E.rToMin pq ≤ r` when `E.HasEdgeMonoAtFrom pq r`. -/
lemma LE_of_hasEdgeMonoAtFrom : (CategoryTheory.SpectralSequence.rToMin E pq) ≤ r := by apply HasEdgeMonoAtFrom.le

include E pq in
/-- `r₀ ≤ r` when `E.HasEdgeMonoAtFrom pq r`. -/
lemma le₀_of_hasEdgeMonoAtFrom : r₀ ≤ r :=
  ((CategoryTheory.SpectralSequence.LE_rToMin E pq)).trans ((CategoryTheory.SpectralSequence.LE_of_hasEdgeMonoAtFrom E pq r))

/-- `r ∈ E.hasEdgeMonoSet pq` when `E.HasEdgeMonoAtFrom pq r`. -/
lemma mem_hasEdgeMonoSet : r ∈ (hasEdgeMonoSet E pq) :=
  ⟨((CategoryTheory.SpectralSequence.LE_rToMin E pq)).trans HasEdgeMonoAtFrom.le, fun _ hrr' ↦
    ⟨((CategoryTheory.SpectralSequence.le₀_of_hasEdgeMonoAtFrom E pq r)).trans hrr',
      fun _ ↦  (CategoryTheory.SpectralSequence.d_to_eq_zero E _ _ _ (((CategoryTheory.SpectralSequence.LE_of_hasEdgeMonoAtFrom E pq r)).trans hrr'))⟩⟩

/-- `HasEdgeMonoAtFrom` is stable under increasing the page. -/
lemma hasEdgeMonoAtFrom_of_GE (r' : ℤ) (_ : r ≤ r' := by lia) :
    (CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E pq r') where
  le := by have := (CategoryTheory.SpectralSequence.LE_of_hasEdgeMonoAtFrom E pq r); lia

/-- `E.HasEdgeMonoAtFrom pq (max r r')` when `E.HasEdgeMonoAtFrom pq r`. -/
instance (r' : ℤ) :
    (CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E pq (max r r')) :=
  (CategoryTheory.SpectralSequence.hasEdgeMonoAtFrom_of_GE E pq r _ (le_max_left _ _))

/-- `E.HasEdgeMonoAtFrom pq (max r' r)` when `E.HasEdgeMonoAtFrom pq r`. -/
instance (r' : ℤ) :
    (CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E pq (max r' r)) :=
  (CategoryTheory.SpectralSequence.hasEdgeMonoAtFrom_of_GE E pq r _ (le_max_right _ _))

/-- `E.HasEdgeMonoAt pq r` when `E.HasEdgeMonoAtFrom pq r`. -/
instance : (HasEdgeMonoAt E pq r) where
  le := (CategoryTheory.SpectralSequence.le₀_of_hasEdgeMonoAtFrom E pq r)
  zero pq' := (CategoryTheory.SpectralSequence.d_to_eq_zero E r pq' pq ((CategoryTheory.SpectralSequence.LE_of_hasEdgeMonoAtFrom E pq r)))

/-- `E.HasEdgeMonoAtFrom pq (r + k)` when `E.HasEdgeMonoAtFrom pq r`. -/
instance (k : ℕ) : (CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E pq (r + k)) where
  le := by have := (CategoryTheory.SpectralSequence.LE_of_hasEdgeMonoAtFrom E pq r); lia

/-- `E.HasEdgeMonoAtFrom pq 3` when `E.HasEdgeMonoAtFrom pq 2`. -/
instance [(CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E pq 2)] : (CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E pq 3) :=
  (CategoryTheory.SpectralSequence.hasEdgeMonoAtFrom_of_GE E pq 2 3)

/-- Auxiliary definition for `edgeMonoSteps`. -/
noncomputable def edgeMonoSteps' (k : ℕ) :
    (E.page (r + k) (by have := (CategoryTheory.SpectralSequence.le₀_of_hasEdgeMonoAtFrom E pq r); lia)).X pq ⟶
      (E.page r ((CategoryTheory.SpectralSequence.le₀_of_hasEdgeMonoAtFrom E pq r))).X pq := by
  induction k with
  | zero => exact (E.pageXIsoOfEq pq _ _ (by simp)
      (by have := (CategoryTheory.SpectralSequence.le₀_of_hasEdgeMonoAtFrom E pq r); lia)).hom
  | succ k hk => exact (edgeMonoStep E pq (r + k) (r + ((k + 1) : ℕ))) ≫ hk

/-- `edgeMonoSteps'` at `k = 0`. -/
@[simp]
lemma edgeMonoSteps'_zero :
    (CategoryTheory.SpectralSequence.edgeMonoSteps' E pq r 0) = (E.pageXIsoOfEq pq _ _ (by simp)
      (by have := (CategoryTheory.SpectralSequence.le₀_of_hasEdgeMonoAtFrom E pq r); lia)).hom := rfl

/-- `edgeMonoSteps'` at `k + 1`. -/
@[simp]
lemma edgeMonoSteps'_succ (k : ℕ) :
    (CategoryTheory.SpectralSequence.edgeMonoSteps' E pq r (k + 1)) =
      (edgeMonoStep E pq (r + k) (r + ((k + 1) : ℕ))) ≫ (CategoryTheory.SpectralSequence.edgeMonoSteps' E pq r k) := rfl

/-- `edgeMonoSteps'` is a monomorphism. -/
instance (k : ℕ) : CategoryTheory.Mono ((CategoryTheory.SpectralSequence.edgeMonoSteps' E pq r k)) := by
  induction k with
  | zero => rw [edgeMonoSteps'_zero]; infer_instance
  | succ => rw [edgeMonoSteps'_succ]; infer_instance

/-- The composition of the edge monomorphisms `E_{r'} ⟶ E_{r'-1} ⟶ ⋯ ⟶ E_r` at `pq`, for
`r ≤ r'` and `E.HasEdgeMonoAtFrom pq r`. -/
noncomputable def edgeMonoSteps (r' : ℤ) (h : r ≤ r' := by lia) :
    (E.page r' (by have := (CategoryTheory.SpectralSequence.le₀_of_hasEdgeMonoAtFrom E pq r); lia)).X pq ⟶
      (E.page r ((CategoryTheory.SpectralSequence.le₀_of_hasEdgeMonoAtFrom E pq r))).X pq :=
  (E.pageXIsoOfEq pq _ _ (by
    obtain ⟨k, rfl⟩ := Int.le.dest h
    simp) (by have := (CategoryTheory.SpectralSequence.le₀_of_hasEdgeMonoAtFrom E pq r); lia)).inv ≫
      (CategoryTheory.SpectralSequence.edgeMonoSteps' E pq r (Int.toNat (r' - r)))

/-- `edgeMonoSteps` is a monomorphism. -/
instance (r' : ℤ) (h : r ≤ r') :
    CategoryTheory.Mono ((CategoryTheory.SpectralSequence.edgeMonoSteps E pq r r' h)) := by
  dsimp [edgeMonoSteps]
  infer_instance

/-- `edgeMonoSteps` in terms of `edgeMonoSteps'`, for `r' = r + k`. -/
lemma edgeMonoSteps_eq (r' : ℤ) (k : ℕ) (h : r + k = r' := by lia) :
    (CategoryTheory.SpectralSequence.edgeMonoSteps E pq r r' (by lia)) =
      (E.pageXIsoOfEq pq _ _ h (by
        have := (CategoryTheory.SpectralSequence.le₀_of_hasEdgeMonoAtFrom E pq r); lia)).inv ≫ (CategoryTheory.SpectralSequence.edgeMonoSteps' E pq r k) := by
  obtain rfl : k = Int.toNat (r' - r) := by lia
  rfl

/-- `edgeMonoSteps` identifies to `edgeMonoSteps'`. -/
lemma edgeMonoSteps_eq_edgeMonoSteps' (k : ℕ) :
    (CategoryTheory.SpectralSequence.edgeMonoSteps E pq r (r + k) (by lia)) =
      (CategoryTheory.SpectralSequence.edgeMonoSteps' E pq r k) := by
  simp [(CategoryTheory.SpectralSequence.edgeMonoSteps_eq E pq r (r + k) k rfl), CategoryTheory.SpectralSequence.pageXIsoOfEq]

/-- `edgeMonoSteps` from `r` to `r` is the identity. -/
@[simp]
lemma edgeMonoSteps_eq_id :
    (CategoryTheory.SpectralSequence.edgeMonoSteps E pq r r (by rfl)) = 𝟙 _ := by
  rw [(CategoryTheory.SpectralSequence.edgeMonoSteps_eq E pq r r 0 (by simp)), edgeMonoSteps'_zero, CategoryTheory.Iso.inv_hom_id]

/-- `edgeMonoSteps` from `r` to `r' = r` is `pageXIsoOfEq`. -/
lemma edgeMonoSteps_eq_of_eq (r' : ℤ) (h : r = r' := by lia) :
    (CategoryTheory.SpectralSequence.edgeMonoSteps E pq r r' (by lia)) =
    (E.pageXIsoOfEq pq r r' h ((CategoryTheory.SpectralSequence.le₀_of_hasEdgeMonoAtFrom E pq r))).inv := by
  subst h
  simp [CategoryTheory.SpectralSequence.pageXIsoOfEq]

/-- Reindexing `edgeMonoSteps` along an equality `r' = r''`. -/
lemma edgeMonoSteps_eq_pageXIsoOfEq_inv_comp_edgeMonoSteps
    (r' r'' : ℤ) (h₁ : r ≤ r' := by lia) (h₂ : r' = r'' := by lia) :
    (CategoryTheory.SpectralSequence.edgeMonoSteps E pq r r'' (by lia)) =
      (E.pageXIsoOfEq pq r' r'' h₂ (by
        have := (CategoryTheory.SpectralSequence.le₀_of_hasEdgeMonoAtFrom E pq r)
        lia)).inv ≫ (CategoryTheory.SpectralSequence.edgeMonoSteps E pq r r' h₁) := by
  subst h₂
  simp [CategoryTheory.SpectralSequence.pageXIsoOfEq]

/-- `edgeMonoSteps` splits off its last `edgeMonoStep`. -/
@[reassoc]
lemma edgeMonoSteps_eq_edgeMonoStep_comp_edgeMonoSteps
    (r' r'' : ℤ) (h₁ : r ≤ r' := by lia) (h₂ : r' + 1 = r'' := by lia)
    [(HasEdgeMonoAt E pq r')] :
    (CategoryTheory.SpectralSequence.edgeMonoSteps E pq r r'' (by lia)) =
      (edgeMonoStep E pq r' r'' h₂) ≫ (CategoryTheory.SpectralSequence.edgeMonoSteps E pq r r' h₁) := by
  obtain ⟨k, rfl⟩ := Int.le.dest h₁
  obtain rfl : r'' = r + ((k + 1) : ℕ) := by lia
  rw [(CategoryTheory.SpectralSequence.edgeMonoSteps_eq_edgeMonoSteps' E),
    (CategoryTheory.SpectralSequence.edgeMonoSteps_eq_edgeMonoSteps' E), (CategoryTheory.SpectralSequence.edgeMonoSteps'_succ E)]

/-- `edgeMonoSteps` from `r` to `r + 1` is `edgeMonoStep`. -/
lemma edgeMonoSteps_eq_edgeMonoStep
    (r' : ℤ) (h : r + 1 = r' := by lia) :
    (CategoryTheory.SpectralSequence.edgeMonoSteps E pq r r' (by lia)) =
    (edgeMonoStep E pq r r' h) := by
  rw [(edgeMonoSteps_eq_edgeMonoStep_comp_edgeMonoSteps E pq r r r' (by rfl) h),
    (CategoryTheory.SpectralSequence.edgeMonoSteps_eq_id E), comp_id]

/-- `edgeMonoSteps` is transitive. -/
@[reassoc (attr := simp)]
lemma edgeMonoSteps_comp (r' r'' : ℤ) [(CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E pq r')]
    (hr' : r ≤ r' := by lia) (hr'' : r' ≤ r'' := by lia) :
    (CategoryTheory.SpectralSequence.edgeMonoSteps E pq r' r'' hr'') ≫ (CategoryTheory.SpectralSequence.edgeMonoSteps E pq r r' hr') =
      (CategoryTheory.SpectralSequence.edgeMonoSteps E pq r r'' (hr'.trans hr'')) := by
  suffices ∀ (k : ℕ), (CategoryTheory.SpectralSequence.edgeMonoSteps E pq r' (r' + k) (by lia)) ≫
      (CategoryTheory.SpectralSequence.edgeMonoSteps E pq r r' hr') =
        (CategoryTheory.SpectralSequence.edgeMonoSteps E pq r (r' + k) (by lia)) by
    obtain ⟨k, rfl⟩ := Int.le.dest hr''
    apply this
  intro k
  induction k with
  | zero => rw [(CategoryTheory.SpectralSequence.edgeMonoSteps_eq_of_eq E pq r' (r' + Nat.zero) (by simp)),
      (edgeMonoSteps_eq_pageXIsoOfEq_inv_comp_edgeMonoSteps E pq r r' (r' + Nat.zero) hr' (by simp))]
  | succ k hk =>
    rw [(edgeMonoSteps_eq_edgeMonoStep_comp_edgeMonoSteps E pq r' (r' + k) (r' + k.succ)
      (by simp) (by lia)), assoc, hk,
      (edgeMonoSteps_eq_edgeMonoStep_comp_edgeMonoSteps E pq r (r' + k) (r' + k.succ) (by lia)
      (by lia))]

end

section

variable (pq : ι) (r : ℤ) [(CategoryTheory.SpectralSequence.HasPageInfinityAt E pq)]

/-- All the differentials out of `pq` vanish from the page `r` on, i.e. `E.rFromMin pq ≤ r`. -/
class HasEdgeEpiAtFrom : Prop where
  /-- `E.rFromMin pq ≤ r` -/
  le : (CategoryTheory.SpectralSequence.rFromMin E pq) ≤ r

/-- `E.HasEdgeEpiAtFrom pq (E.rFromMin pq)`. -/
instance : (CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E pq ((CategoryTheory.SpectralSequence.rFromMin E pq))) where
  le := by rfl

/-- `E.HasEdgeEpiAtFrom pq (E.rMin pq)`. -/
instance : (CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E pq ((CategoryTheory.SpectralSequence.rMin E pq))) where
  le := (CategoryTheory.SpectralSequence.rFromMin_LE_rMin E pq)

/-- Constructor for `HasEdgeEpiAtFrom`. -/
lemma HasEdgeEpiAtFrom.mk' (hr : ∀ (k : ℕ), (HasEdgeEpiAt E pq (r + k)))
    (hr : r₀ ≤ r := by lia) :
    (CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E pq r) where
  le := (CategoryTheory.SpectralSequence.rFromMin_LE E _ _ ⟨hr, fun r' hr' ↦ by
    obtain ⟨k, rfl⟩ := Int.le.dest hr'
    infer_instance⟩)

variable [(CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E pq r)]

/-- `E.rFromMin pq ≤ r` when `E.HasEdgeEpiAtFrom pq r`. -/
lemma LE_of_hasEdgeEpiAtFrom : (CategoryTheory.SpectralSequence.rFromMin E pq) ≤ r := by apply HasEdgeEpiAtFrom.le

include E pq in
/-- `r₀ ≤ r` when `E.HasEdgeEpiAtFrom pq r`. -/
lemma le₀_of_hasEdgeEpiAtFrom : r₀ ≤ r :=
  ((CategoryTheory.SpectralSequence.LE_rFromMin E pq)).trans ((CategoryTheory.SpectralSequence.LE_of_hasEdgeEpiAtFrom E pq r))

/-- `r ∈ E.hasEdgeEpiSet pq` when `E.HasEdgeEpiAtFrom pq r`. -/
lemma mem_hasEdgeEpiSet : r ∈ (hasEdgeEpiSet E pq) :=
  ⟨((CategoryTheory.SpectralSequence.LE_rFromMin E pq)).trans HasEdgeEpiAtFrom.le, fun _ hrr' ↦
    ⟨((CategoryTheory.SpectralSequence.le₀_of_hasEdgeEpiAtFrom E pq r)).trans hrr',
      fun _ ↦ (CategoryTheory.SpectralSequence.d_from_eq_zero E _ _ _ (((CategoryTheory.SpectralSequence.LE_of_hasEdgeEpiAtFrom E pq r)).trans hrr'))⟩⟩

/-- `HasEdgeEpiAtFrom` is stable under increasing the page. -/
lemma hasEdgeEpiAtFrom_of_GE (r' : ℤ) (_ : r ≤ r' := by lia) :
    (CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E pq r') where
  le := by have := (CategoryTheory.SpectralSequence.LE_of_hasEdgeEpiAtFrom E pq r); lia

/-- `E.HasEdgeEpiAtFrom pq (max r r')` when `E.HasEdgeEpiAtFrom pq r`. -/
instance (r' : ℤ) :
    (CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E pq (max r r')) :=
  (CategoryTheory.SpectralSequence.hasEdgeEpiAtFrom_of_GE E pq r _ (le_max_left _ _))

/-- `E.HasEdgeEpiAtFrom pq (max r' r)` when `E.HasEdgeEpiAtFrom pq r`. -/
instance (r' : ℤ) :
    (CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E pq (max r' r)) :=
  (CategoryTheory.SpectralSequence.hasEdgeEpiAtFrom_of_GE E pq r _ (le_max_right _ _))

/-- `E.HasEdgeEpiAt pq r` when `E.HasEdgeEpiAtFrom pq r`. -/
instance : (HasEdgeEpiAt E pq r) where
  le := (CategoryTheory.SpectralSequence.le₀_of_hasEdgeEpiAtFrom E pq r)
  zero pq' := (CategoryTheory.SpectralSequence.d_from_eq_zero E r pq pq' ((CategoryTheory.SpectralSequence.LE_of_hasEdgeEpiAtFrom E pq r)))

/-- `E.HasEdgeEpiAtFrom pq (r + k)` when `E.HasEdgeEpiAtFrom pq r`. -/
instance (k : ℕ) : (CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E pq (r + k)) where
  le := by have := (CategoryTheory.SpectralSequence.LE_of_hasEdgeEpiAtFrom E pq r); lia

/-- `E.HasEdgeEpiAtFrom pq 3` when `E.HasEdgeEpiAtFrom pq 2`. -/
instance [(CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E pq 2)] : (CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E pq 3) :=
  (CategoryTheory.SpectralSequence.hasEdgeEpiAtFrom_of_GE E pq 2 3)

/-- Auxiliary definition for `edgeEpiSteps`. -/
noncomputable def edgeEpiSteps' (k : ℕ) :
    (E.page r ((CategoryTheory.SpectralSequence.le₀_of_hasEdgeEpiAtFrom E pq r))).X pq ⟶ (E.page (r + k) (by
      have := (CategoryTheory.SpectralSequence.le₀_of_hasEdgeEpiAtFrom E pq r)
      lia)).X pq := by
  have := (CategoryTheory.SpectralSequence.le₀_of_hasEdgeEpiAtFrom E pq r)
  induction k with
  | zero => exact (E.pageXIsoOfEq pq _ _ (by simp)).inv
  | succ k hk =>
    exact hk ≫ (edgeEpiStep E pq (r + k) (r + ((k + 1) : ℕ)))

/-- `edgeEpiSteps'` at `k = 0`. -/
@[simp]
lemma edgeEpiSteps'_zero :
    (CategoryTheory.SpectralSequence.edgeEpiSteps' E pq r 0) = (E.pageXIsoOfEq pq _ _ (by simp) (by
      have := (CategoryTheory.SpectralSequence.le₀_of_hasEdgeEpiAtFrom E pq r)
      lia)).inv := rfl

/-- `edgeEpiSteps'` at `k + 1`. -/
@[simp]
lemma edgeEpiSteps'_succ (k : ℕ) :
    (CategoryTheory.SpectralSequence.edgeEpiSteps' E pq r (k + 1)) = (CategoryTheory.SpectralSequence.edgeEpiSteps' E pq r k) ≫
      (edgeEpiStep E pq (r + k) (r + ((k + 1) : ℕ))) := rfl

/-- `edgeEpiSteps'` is an epimorphism. -/
instance (k : ℕ) : CategoryTheory.Epi ((CategoryTheory.SpectralSequence.edgeEpiSteps' E pq r k)) := by
  induction k with
  | zero => rw [edgeEpiSteps'_zero]; infer_instance
  | succ => rw [edgeEpiSteps'_succ]; infer_instance

/-- The composition of the edge epimorphisms `E_r ⟶ E_{r+1} ⟶ ⋯ ⟶ E_{r'}` at `pq`, for
`r ≤ r'` and `E.HasEdgeEpiAtFrom pq r`. -/
noncomputable def edgeEpiSteps (r' : ℤ) (h : r ≤ r' := by lia) :
    (E.page r ((CategoryTheory.SpectralSequence.le₀_of_hasEdgeEpiAtFrom E pq r))).X pq ⟶
      (E.page r' (by have := (CategoryTheory.SpectralSequence.le₀_of_hasEdgeEpiAtFrom E pq r); lia)).X pq :=
  (CategoryTheory.SpectralSequence.edgeEpiSteps' E pq r (Int.toNat (r' - r))) ≫ (E.pageXIsoOfEq pq _ _ (by
    obtain ⟨k, rfl⟩ := Int.le.dest h
    simp) (by have := (CategoryTheory.SpectralSequence.le₀_of_hasEdgeEpiAtFrom E pq r); lia)).hom

/-- `edgeEpiSteps` is an epimorphism. -/
instance (r' : ℤ) (h : r ≤ r') :
    CategoryTheory.Epi ((CategoryTheory.SpectralSequence.edgeEpiSteps E pq r r' h)) := by
  dsimp [edgeEpiSteps]
  infer_instance

/-- `edgeEpiSteps` in terms of `edgeEpiSteps'`, for `r' = r + k`. -/
lemma edgeEpiSteps_eq (r' : ℤ) (k : ℕ) (h : r + k = r' := by lia) :
    (CategoryTheory.SpectralSequence.edgeEpiSteps E pq r r' (by lia)) =
      (CategoryTheory.SpectralSequence.edgeEpiSteps' E pq r k) ≫ (E.pageXIsoOfEq pq _ _ h (by
        have := (CategoryTheory.SpectralSequence.le₀_of_hasEdgeEpiAtFrom E pq r)
        lia)).hom := by
  obtain rfl : k = Int.toNat (r' - r) := by lia
  rfl

/-- `edgeEpiSteps` identifies to `edgeEpiSteps'`. -/
lemma edgeEpiSteps_eq_edgeEpiSteps' (k : ℕ) :
    (CategoryTheory.SpectralSequence.edgeEpiSteps E pq r (r + k)) =
      (CategoryTheory.SpectralSequence.edgeEpiSteps' E pq r k) := by
  simp [(CategoryTheory.SpectralSequence.edgeEpiSteps_eq E pq r (r + k) k rfl), CategoryTheory.SpectralSequence.pageXIsoOfEq]

/-- `edgeEpiSteps` from `r` to `r` is the identity. -/
@[simp]
lemma edgeEpiSteps_eq_id :
    (CategoryTheory.SpectralSequence.edgeEpiSteps E pq r r (by rfl)) = 𝟙 _ := by
  rw [(CategoryTheory.SpectralSequence.edgeEpiSteps_eq E pq r r 0), edgeEpiSteps'_zero, CategoryTheory.Iso.inv_hom_id]

/-- `edgeEpiSteps` from `r` to `r' = r` is `pageXIsoOfEq`. -/
lemma edgeEpiSteps_eq_of_eq (r' : ℤ) (h : r = r' := by lia) :
    (CategoryTheory.SpectralSequence.edgeEpiSteps E pq r r' (by lia)) =
    (E.pageXIsoOfEq pq r r' h ((CategoryTheory.SpectralSequence.le₀_of_hasEdgeEpiAtFrom E pq r))).hom := by
  subst h
  simp [CategoryTheory.SpectralSequence.pageXIsoOfEq]

/-- Reindexing `edgeEpiSteps` along an equality `r' = r''`. -/
@[reassoc]
lemma edgeEpiSteps_eq_edgeEpiSteps_comp_pageXIsoOfEq_hom
    (r' r'' : ℤ) (h₁ : r ≤ r' := by lia) (h₂ : r' = r'' := by lia) :
    (CategoryTheory.SpectralSequence.edgeEpiSteps E pq r r'' (by lia)) =
    (CategoryTheory.SpectralSequence.edgeEpiSteps E pq r r' h₁) ≫ (E.pageXIsoOfEq pq r' r'' h₂ (by
      have := (CategoryTheory.SpectralSequence.le₀_of_hasEdgeEpiAtFrom E pq r)
      lia)).hom := by
  subst h₂
  simp [CategoryTheory.SpectralSequence.pageXIsoOfEq]

/-- `edgeEpiSteps` splits off its last `edgeEpiStep`. -/
lemma edgeEpiSteps_eq_edgeEpiSteps_comp_edgeEpiStep
    (r' r'' : ℤ) (h₁ : r ≤ r' := by lia) (h₂ : r' + 1 = r'' := by lia)
    [(HasEdgeEpiAt E pq r')] :
    (CategoryTheory.SpectralSequence.edgeEpiSteps E pq r r'' (by lia)) =
      (CategoryTheory.SpectralSequence.edgeEpiSteps E pq r r' h₁) ≫ (edgeEpiStep E pq r' r'' h₂) := by
  obtain ⟨k, rfl⟩ := Int.le.dest h₁
  obtain rfl : r'' = r + ((k + 1) : ℕ) := by lia
  rw [(CategoryTheory.SpectralSequence.edgeEpiSteps_eq_edgeEpiSteps' E), (CategoryTheory.SpectralSequence.edgeEpiSteps_eq_edgeEpiSteps' E),
    (CategoryTheory.SpectralSequence.edgeEpiSteps'_succ E)]

/-- `edgeEpiSteps` from `r` to `r + 1` is `edgeEpiStep`. -/
lemma edgeEpiSteps_eq_edgeEpiStep (r' : ℤ) (h : r + 1 = r' := by lia) :
    (CategoryTheory.SpectralSequence.edgeEpiSteps E pq r r' (by lia)) =
      (edgeEpiStep E pq r r' h) := by
  rw [(edgeEpiSteps_eq_edgeEpiSteps_comp_edgeEpiStep E pq r r r' (by rfl) h),
    (CategoryTheory.SpectralSequence.edgeEpiSteps_eq_id E), id_comp]

/-- `edgeEpiSteps` is transitive. -/
@[reassoc (attr := simp)]
lemma edgeEpiSteps_comp (r' r'' : ℤ) [(CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E pq r')]
    (hr' : r ≤ r' := by lia) (hr'' : r' ≤ r'' := by lia) :
    (CategoryTheory.SpectralSequence.edgeEpiSteps E pq r r' hr') ≫ (CategoryTheory.SpectralSequence.edgeEpiSteps E pq r' r'' hr'') =
      (CategoryTheory.SpectralSequence.edgeEpiSteps E pq r r'' (hr'.trans hr'')) := by
  suffices ∀ (k : ℕ), (CategoryTheory.SpectralSequence.edgeEpiSteps E pq r r' hr') ≫
      (CategoryTheory.SpectralSequence.edgeEpiSteps E pq r' (r' + k)) = (CategoryTheory.SpectralSequence.edgeEpiSteps E pq r (r' + k)) by
    obtain ⟨k, rfl⟩ := Int.le.dest hr''
    apply this
  intro k
  induction k with
  | zero =>
    rw [(CategoryTheory.SpectralSequence.edgeEpiSteps_eq_of_eq E pq r' (r' + Nat.zero)),
      (edgeEpiSteps_eq_edgeEpiSteps_comp_pageXIsoOfEq_hom E pq r r' (r' + Nat.zero))]
  | succ k hk =>
    rw [(edgeEpiSteps_eq_edgeEpiSteps_comp_edgeEpiStep E pq r' (r' + k) (r' + k.succ)
      (by simp) (by lia)), reassoc_of% hk,
      (edgeEpiSteps_eq_edgeEpiSteps_comp_edgeEpiStep E pq r (r' + k) (r' + k.succ))]

end

/-- `edgeEpiSteps` followed by `edgeMonoSteps` is the identity. -/
@[reassoc (attr := simp)]
lemma edgeEpiSteps_edgeMonoSteps (pq : ι) (r r' : ℤ)
    [(CategoryTheory.SpectralSequence.HasPageInfinityAt E pq)] [(CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E pq r)] [(CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E pq r)]
    (hrr' : r ≤ r' := by lia) :
    (CategoryTheory.SpectralSequence.edgeEpiSteps E pq r r' hrr') ≫ (CategoryTheory.SpectralSequence.edgeMonoSteps E pq r r' hrr') = 𝟙 _ := by
  suffices ∀ (k : ℕ), (CategoryTheory.SpectralSequence.edgeEpiSteps E pq r (r + k)) ≫
      (CategoryTheory.SpectralSequence.edgeMonoSteps E pq r (r + k)) = 𝟙 _ by
    obtain ⟨k, rfl⟩ := Int.le.dest hrr'
    apply this
  intro k
  induction k with
  | zero =>
    rw [(CategoryTheory.SpectralSequence.edgeEpiSteps_eq_of_eq E pq r (r + Nat.zero)),
      (CategoryTheory.SpectralSequence.edgeMonoSteps_eq_of_eq E pq r (r + Nat.zero)), CategoryTheory.Iso.hom_inv_id]
  | succ k hk =>
    rw [(edgeEpiSteps_eq_edgeEpiSteps_comp_edgeEpiStep E pq r (r + k) (r + k.succ)),
      (edgeMonoSteps_eq_edgeMonoStep_comp_edgeMonoSteps E pq r (r + k) (r + k.succ)),
      assoc, (edgeEpiStep_edgeMonoStep_assoc E pq (r + k) (r + k.succ) (by lia)), hk]

/-- `edgeMonoSteps` followed by `edgeEpiSteps` is the identity. -/
@[reassoc (attr := simp)]
lemma edgeMonoSteps_edgeEpiSteps (pq : ι) (r r' : ℤ)
    [(CategoryTheory.SpectralSequence.HasPageInfinityAt E pq)] [(CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E pq r)] [(CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E pq r)]
    (hrr' : r ≤ r' := by lia) :
    (CategoryTheory.SpectralSequence.edgeMonoSteps E pq r r' hrr') ≫ (CategoryTheory.SpectralSequence.edgeEpiSteps E pq r r' hrr') = 𝟙 _ := by
  rw [← CategoryTheory.cancel_mono ((CategoryTheory.SpectralSequence.edgeMonoSteps E pq r r' hrr')), assoc,
    (CategoryTheory.SpectralSequence.edgeEpiSteps_edgeMonoSteps E pq r r' hrr'), comp_id, id_comp]

/-- When both `E.HasEdgeMonoAtFrom pq r` and `E.HasEdgeEpiAtFrom pq r` hold, the pages
`E_r` and `E_{r'}` at `pq` are isomorphic for `r ≤ r'`, via `edgeEpiSteps`/`edgeMonoSteps`. -/
@[simps]
noncomputable def edgeIsoSteps (pq : ι) (r r' : ℤ)
    [(CategoryTheory.SpectralSequence.HasPageInfinityAt E pq)] [(CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E pq r)] [(CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E pq r)]
    (hrr' : r ≤ r' := by lia) :
    (E.page r ((CategoryTheory.SpectralSequence.le₀_of_hasEdgeMonoAtFrom E pq r))).X pq ≅ (E.page r' (by
      have := (CategoryTheory.SpectralSequence.le₀_of_hasEdgeMonoAtFrom E pq r)
      lia)).X pq where
  hom := (CategoryTheory.SpectralSequence.edgeEpiSteps E pq r r' hrr')
  inv := (CategoryTheory.SpectralSequence.edgeMonoSteps E pq r r' hrr')

/-- The infinity page `E_∞^{pq}` of a spectral sequence at the position `pq`: the (stable) object
`(E.page (E.rMin pq)).X pq` when `E.HasPageInfinityAt pq`, and `0` otherwise. In the stabilising
case this is Stacks 011O's limit `E_∞ = Z_∞/B_∞`. -/
noncomputable def pageInfinity (pq : ι) : C := by
  by_cases (CategoryTheory.SpectralSequence.HasPageInfinityAt E) pq
  · exact (E.page ((CategoryTheory.SpectralSequence.rMin E pq)) ((CategoryTheory.SpectralSequence.LE_rMin E pq))).X pq
  · exact 0

section

variable (pq : ι) [(CategoryTheory.SpectralSequence.HasPageInfinityAt E pq)]

/-- Auxiliary definition for `pageInfinityIso`. -/
noncomputable def pageInfinityIso' :
    (CategoryTheory.SpectralSequence.pageInfinity E pq) ≅ (E.page ((CategoryTheory.SpectralSequence.rMin E pq)) ((CategoryTheory.SpectralSequence.LE_rMin E pq))).X pq :=
  CategoryTheory.eqToIso (dite_eq_left (by infer_instance))

/-- `E.rMin pq ≤ r` when both `E.HasEdgeMonoAtFrom pq r` and `E.HasEdgeEpiAtFrom pq r` hold.
Not in upstream (which inlines `max_le` in `pageInfinityIso`): stating it separately gives the
proof stored in `pageInfinityIso` the syntactic type `E.rMin pq ≤ r`, which `simp` needs to apply
the `edgeIsoSteps` projection lemmas. -/
lemma rMin_LE (r : ℤ) [(CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E pq r)] [(CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E pq r)] :
    (CategoryTheory.SpectralSequence.rMin E pq) ≤ r :=
  max_le ((CategoryTheory.SpectralSequence.LE_of_hasEdgeMonoAtFrom E pq r)) ((CategoryTheory.SpectralSequence.LE_of_hasEdgeEpiAtFrom E pq r))

/-- The infinity page at `pq` is isomorphic to `(E.page r).X pq` for every page `r` from which
all the differentials into and out of `pq` vanish. -/
noncomputable def pageInfinityIso
    (r : ℤ) [(CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E pq r)] [(CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E pq r)] :
    (CategoryTheory.SpectralSequence.pageInfinity E pq) ≅ (E.page r ((CategoryTheory.SpectralSequence.le₀_of_hasEdgeEpiAtFrom E pq r))).X pq :=
  (CategoryTheory.SpectralSequence.pageInfinityIso' E pq) ≪≫ (CategoryTheory.SpectralSequence.edgeIsoSteps E pq ((CategoryTheory.SpectralSequence.rMin E pq)) r ((CategoryTheory.SpectralSequence.rMin_LE E pq r)))

/-- `pageInfinityIso` is compatible with `edgeEpiSteps`. -/
@[reassoc (attr := simp)]
lemma pageInfinityIso_hom_edgeEpiSteps
    (r r' : ℤ) (h : r ≤ r') [(CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E pq r)] [(CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E pq r)]
    [(CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E pq r')] [(CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E pq r')] :
    ((pageInfinityIso E pq r)).hom ≫ (CategoryTheory.SpectralSequence.edgeEpiSteps E pq r r' h) =
      ((pageInfinityIso E pq r')).hom := by
  simp [pageInfinityIso]

/-- `pageInfinityIso` is compatible with `edgeEpiStep`. -/
lemma pageInfinityIso_hom_edgeEpiStep
    (r r' : ℤ) (h : r + 1 = r') [(CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E pq r)] [(CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E pq r)]
    [(CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E pq r')] [(CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E pq r')] :
    ((pageInfinityIso E pq r)).hom ≫ (edgeEpiStep E pq r r' h) =
      ((pageInfinityIso E pq r')).hom := by
  rw [← (CategoryTheory.SpectralSequence.edgeEpiSteps_eq_edgeEpiStep E pq r r' h), pageInfinityIso_hom_edgeEpiSteps]

/-- `edgeEpiSteps` is compatible with `pageInfinityIso`. -/
@[reassoc (attr := simp)]
lemma edgeEpiSteps_pageInfinityIso_inv
    (r r' : ℤ) (h : r ≤ r') [(CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E pq r)] [(CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E pq r)]
    [(CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E pq r')] [(CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E pq r')] :
    (CategoryTheory.SpectralSequence.edgeEpiSteps E pq r r' h) ≫ ((pageInfinityIso E pq r')).inv =
      ((pageInfinityIso E pq r)).inv := by
  simp [← CategoryTheory.cancel_epi ((pageInfinityIso E pq r)).hom,
    pageInfinityIso_hom_edgeEpiSteps_assoc, CategoryTheory.Iso.hom_inv_id]

/-- `edgeEpiStep` is compatible with `pageInfinityIso`. -/
@[reassoc (attr := simp)]
lemma edgeEpiStep_pageInfinityIso_inv
    (r r' : ℤ) (h : r + 1 = r') [(CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E pq r)] [(CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E pq r)]
    [(CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E pq r')] [(CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E pq r')] :
    (edgeEpiStep E pq r r' h) ≫ ((pageInfinityIso E pq r')).inv =
      ((pageInfinityIso E pq r)).inv := by
  rw [← (CategoryTheory.SpectralSequence.edgeEpiSteps_eq_edgeEpiStep E pq r r' h),
    edgeEpiSteps_pageInfinityIso_inv]

/-- `edgeMonoSteps` is compatible with `pageInfinityIso`. -/
@[reassoc (attr := simp)]
lemma edgeMonoSteps_pageInfinityIso_inv
    (r r' : ℤ) (h : r ≤ r') [(CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E pq r)] [(CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E pq r)]
    [(CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E pq r')] [(CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E pq r')] :
    (CategoryTheory.SpectralSequence.edgeMonoSteps E pq r r' h) ≫ ((pageInfinityIso E pq r)).inv =
      ((pageInfinityIso E pq r')).inv := by
  simp [pageInfinityIso]

/-- `edgeMonoStep` is compatible with `pageInfinityIso`. -/
@[reassoc (attr := simp)]
lemma edgeMonoStep_pageInfinityIso_inv
    (r r' : ℤ) (h : r + 1 = r') [(CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E pq r)] [(CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E pq r)]
    [(CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E pq r')] [(CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E pq r')] :
    (edgeMonoStep E pq r r' h) ≫ ((pageInfinityIso E pq r)).inv =
      ((pageInfinityIso E pq r')).inv := by
  rw [← (edgeMonoSteps_eq_edgeMonoStep E pq r r' h),
    edgeMonoSteps_pageInfinityIso_inv]

/-- `pageInfinityIso` is compatible with `edgeMonoSteps`. -/
@[reassoc (attr := simp)]
lemma pageInfinityIso_hom_edgeMonoSteps
    (r r' : ℤ) (h : r ≤ r') [(CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E pq r)] [(CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E pq r)]
    [(CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E pq r')] [(CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E pq r')] :
    ((pageInfinityIso E pq r')).hom ≫ (CategoryTheory.SpectralSequence.edgeMonoSteps E pq r r' h) =
      ((pageInfinityIso E pq r)).hom := by
  simp [← CategoryTheory.cancel_mono ((pageInfinityIso E pq r)).inv,
    assoc, edgeMonoSteps_pageInfinityIso_inv, CategoryTheory.Iso.hom_inv_id]

/-- `pageInfinityIso` is compatible with `edgeMonoStep`. -/
@[reassoc (attr := simp)]
lemma pageInfinityIso_hom_edgeMonoStep
    (r r' : ℤ) (h : r + 1 = r') [(CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E pq r)] [(CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E pq r)]
    [(CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E pq r')] [(CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E pq r')] :
    ((pageInfinityIso E pq r')).hom ≫ (edgeMonoStep E pq r r' h) =
      ((pageInfinityIso E pq r)).hom := by
  rw [← (edgeMonoSteps_eq_edgeMonoStep E pq r r' h),
    pageInfinityIso_hom_edgeMonoSteps]

/-- Every page from `E.rMin pq` on has all differentials out of `pq` vanishing. -/
private lemma hasEdgeEpiAtFrom_of_rMin_LE (r : ℤ) (h : (CategoryTheory.SpectralSequence.rMin E pq) ≤ r) :
    (CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E pq r) :=
  ⟨((CategoryTheory.SpectralSequence.rFromMin_LE_rMin E pq)).trans h⟩

/-- Every page from `E.rMin pq` on has all differentials into `pq` vanishing. -/
private lemma hasEdgeMonoAtFrom_of_rMin_LE (r : ℤ) (h : (CategoryTheory.SpectralSequence.rMin E pq) ≤ r) :
    (CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E pq r) :=
  ⟨((CategoryTheory.SpectralSequence.rToMin_LE_rMin E pq)).trans h⟩

/-- The edge monomorphism `E_∞^{pq} ⟶ E_r^{pq}`, for `E.HasEdgeMonoAtFrom pq r`. -/
noncomputable def edgeMono (r : ℤ) [(CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E pq r)] :
    (CategoryTheory.SpectralSequence.pageInfinity E pq) ⟶ (E.page r ((CategoryTheory.SpectralSequence.le₀_of_hasEdgeMonoAtFrom E pq r))).X pq :=
  if h : r ≤ (CategoryTheory.SpectralSequence.rMin E pq)
    then
      ((CategoryTheory.SpectralSequence.pageInfinityIso' E pq)).hom ≫ (CategoryTheory.SpectralSequence.edgeMonoSteps E pq r _ h)
    else
      have : (CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E pq r) := ⟨by
        have := (CategoryTheory.SpectralSequence.rFromMin_LE_rMin E pq)
        lia⟩
      ((pageInfinityIso E pq r)).hom

/-- `edgeMono` is a monomorphism. -/
instance (r : ℤ) [(CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E pq r)] :
    CategoryTheory.Mono ((CategoryTheory.SpectralSequence.edgeMono E pq r)) := by
  dsimp [edgeMono]
  split_ifs <;> infer_instance

/-- `edgeMono` is compatible with `edgeMonoSteps`. -/
@[reassoc (attr := simp)]
lemma edgeMono_edgeMonoSteps (r r' : ℤ) (h : r ≤ r' := by lia)
    [(CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E pq r)] [(CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E pq r')] :
    (CategoryTheory.SpectralSequence.edgeMono E pq r') ≫ (CategoryTheory.SpectralSequence.edgeMonoSteps E pq r r' h) =
      (CategoryTheory.SpectralSequence.edgeMono E pq r) := by
  by_cases hr : r ≤ (CategoryTheory.SpectralSequence.rMin E pq)
  · by_cases hr' : r' ≤ (CategoryTheory.SpectralSequence.rMin E pq)
    · simp [edgeMono, dite_eq_left hr, dite_eq_left hr', assoc, edgeMonoSteps_comp]
    · have := (CategoryTheory.SpectralSequence.hasEdgeEpiAtFrom_of_rMin_LE E pq r' (by lia))
      simp only [edgeMono, dite_eq_left hr, dite_eq_right hr', pageInfinityIso, CategoryTheory.Iso.trans_hom,
        edgeIsoSteps_hom, assoc]
      rw [← (CategoryTheory.SpectralSequence.edgeMonoSteps_comp E pq r ((CategoryTheory.SpectralSequence.rMin E pq)) r' hr (by lia)),
        (edgeEpiSteps_edgeMonoSteps_assoc E pq ((CategoryTheory.SpectralSequence.rMin E pq)) r' (by lia))]
  · have := (CategoryTheory.SpectralSequence.hasEdgeEpiAtFrom_of_rMin_LE E pq r (by lia))
    have := (CategoryTheory.SpectralSequence.hasEdgeEpiAtFrom_of_rMin_LE E pq r' (by lia))
    simp only [edgeMono, dite_eq_right hr, dite_eq_right (show ¬ r' ≤ (CategoryTheory.SpectralSequence.rMin E pq) by lia)]
    exact (pageInfinityIso_hom_edgeMonoSteps E pq r r' h)

/-- `edgeMono` is `pageInfinityIso` when both edge classes hold. -/
lemma edgeMono_eq_pageInfinityIso_hom (r : ℤ)
    [(CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E pq r)] [(CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E pq r)] :
    (CategoryTheory.SpectralSequence.edgeMono E pq r) = ((pageInfinityIso E pq r)).hom := by
  by_cases h : r ≤ (CategoryTheory.SpectralSequence.rMin E pq)
  · rw [← (pageInfinityIso_hom_edgeMonoSteps E pq r ((CategoryTheory.SpectralSequence.rMin E pq)) h)]
    simp [edgeMono, dite_eq_left h, pageInfinityIso, CategoryTheory.Iso.trans_hom, edgeIsoSteps_hom,
      edgeEpiSteps_eq_id, comp_id]
  · simp [edgeMono, dite_eq_right h]

-- priority less than that of pageInfinityIso_hom_edgeMonoSteps
/-- `(E.pageInfinityIso pq r').hom ≫ E.edgeMonoSteps pq r r' h = E.edgeMono pq r`. -/
@[reassoc (attr := simp 900)]
lemma pageInfinityIso_hom_edgeMonoSteps' (r r' : ℤ) (h : r ≤ r' := by lia)
    [(CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E pq r)] [(CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E pq r')] [(CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E pq r')] :
    ((pageInfinityIso E pq r')).hom ≫ (CategoryTheory.SpectralSequence.edgeMonoSteps E pq r r' h) = (CategoryTheory.SpectralSequence.edgeMono E pq r) := by
  rw [← (CategoryTheory.SpectralSequence.edgeMono_edgeMonoSteps E pq r r' h), (CategoryTheory.SpectralSequence.edgeMono_eq_pageInfinityIso_hom E pq r')]

/-- `(E.pageInfinityIso pq r').hom ≫ E.edgeMonoStep pq r r' h = E.edgeMono pq r`. -/
@[reassoc (attr := simp 900)]
lemma pageInfinityIso_hom_edgeMonoStep' (r r' : ℤ) (h : r + 1 = r' := by lia)
    [(CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E pq r)] [(CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E pq r')] [(CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E pq r')] :
    ((pageInfinityIso E pq r')).hom ≫ (edgeMonoStep E pq r r' h) = (CategoryTheory.SpectralSequence.edgeMono E pq r) := by
  have := (CategoryTheory.SpectralSequence.le₀_of_hasEdgeMonoAtFrom E pq r)
  rw [← (edgeMonoSteps_eq_edgeMonoStep E _ _ _), (CategoryTheory.SpectralSequence.pageInfinityIso_hom_edgeMonoSteps' E _ _ _)]

/-- The edge epimorphism `E_r^{pq} ⟶ E_∞^{pq}`, for `E.HasEdgeEpiAtFrom pq r`. -/
noncomputable def edgeEpi (r : ℤ) [(CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E pq r)] :
    (E.page r ((CategoryTheory.SpectralSequence.le₀_of_hasEdgeEpiAtFrom E pq r))).X pq ⟶ (CategoryTheory.SpectralSequence.pageInfinity E pq) :=
  if h : r ≤ (CategoryTheory.SpectralSequence.rMin E pq)
    then
      (CategoryTheory.SpectralSequence.edgeEpiSteps E pq r _ h) ≫ ((CategoryTheory.SpectralSequence.pageInfinityIso' E pq)).inv
    else
      have : (CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E pq r) := ⟨by
        have := (CategoryTheory.SpectralSequence.rToMin_LE_rMin E pq)
        lia⟩
      ((pageInfinityIso E pq r)).inv

/-- `edgeEpi` is an epimorphism. -/
instance (r : ℤ) [(CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E pq r)] :
    CategoryTheory.Epi ((CategoryTheory.SpectralSequence.edgeEpi E pq r)) := by
  dsimp [edgeEpi]
  split_ifs <;> infer_instance

/-- `edgeEpiSteps` is compatible with `edgeEpi`. -/
@[reassoc (attr := simp)]
lemma edgeEpiSteps_edgeEpi (r r' : ℤ) (h : r ≤ r')
    [(CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E pq r)] [(CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E pq r')] :
    (CategoryTheory.SpectralSequence.edgeEpiSteps E pq r r' h) ≫ (CategoryTheory.SpectralSequence.edgeEpi E pq r') = (CategoryTheory.SpectralSequence.edgeEpi E pq r) := by
  by_cases hr : r ≤ (CategoryTheory.SpectralSequence.rMin E pq)
  · by_cases hr' : r' ≤ (CategoryTheory.SpectralSequence.rMin E pq)
    · simp [edgeEpi, dite_eq_left hr, dite_eq_left hr', edgeEpiSteps_comp_assoc]
    · have := (CategoryTheory.SpectralSequence.hasEdgeMonoAtFrom_of_rMin_LE E pq r' (by lia))
      simp only [edgeEpi, dite_eq_left hr, dite_eq_right hr', pageInfinityIso, CategoryTheory.Iso.trans_inv,
        edgeIsoSteps_inv]
      rw [← (CategoryTheory.SpectralSequence.edgeEpiSteps_comp E pq r ((CategoryTheory.SpectralSequence.rMin E pq)) r' hr (by lia)), assoc,
        (edgeEpiSteps_edgeMonoSteps_assoc E pq ((CategoryTheory.SpectralSequence.rMin E pq)) r' (by lia))]
  · have := (CategoryTheory.SpectralSequence.hasEdgeMonoAtFrom_of_rMin_LE E pq r (by lia))
    have := (CategoryTheory.SpectralSequence.hasEdgeMonoAtFrom_of_rMin_LE E pq r' (by lia))
    simp only [edgeEpi, dite_eq_right hr, dite_eq_right (show ¬ r' ≤ (CategoryTheory.SpectralSequence.rMin E pq) by lia)]
    exact (edgeEpiSteps_pageInfinityIso_inv E pq r r' h)

/-- `edgeEpi` is `pageInfinityIso` when both edge classes hold. -/
lemma edgeEpi_eq_pageInfinityIso_inv (r : ℤ)
    [(CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E pq r)] [(CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E pq r)] :
    (CategoryTheory.SpectralSequence.edgeEpi E pq r) = ((pageInfinityIso E pq r)).inv := by
  by_cases h : r ≤ (CategoryTheory.SpectralSequence.rMin E pq)
  · rw [← (edgeEpiSteps_pageInfinityIso_inv E pq r ((CategoryTheory.SpectralSequence.rMin E pq)) h)]
    simp [edgeEpi, dite_eq_left h, pageInfinityIso, CategoryTheory.Iso.trans_inv, edgeIsoSteps_inv,
      edgeMonoSteps_eq_id, id_comp]
  · simp [edgeEpi, dite_eq_right h]

-- priority less than that of edgeEpiSteps_pageInfinityIso_inv
/-- `E.edgeEpiSteps pq r r' h ≫ (E.pageInfinityIso pq r').inv = E.edgeEpi pq r`. -/
@[reassoc (attr := simp 900)]
lemma edgeEpiSteps_pageInfinityIso_inv' (r r' : ℤ) (h : r ≤ r')
    [(CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E pq r)] [(CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E pq r')] [(CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E pq r')] :
    (CategoryTheory.SpectralSequence.edgeEpiSteps E pq r r' h) ≫ ((pageInfinityIso E pq r')).inv = (CategoryTheory.SpectralSequence.edgeEpi E pq r) := by
  rw [← (CategoryTheory.SpectralSequence.edgeEpiSteps_edgeEpi E pq r r' h), (CategoryTheory.SpectralSequence.edgeEpi_eq_pageInfinityIso_inv E pq r')]

/-- `E.edgeEpiStep pq r r' h ≫ (E.pageInfinityIso pq r').inv = E.edgeEpi pq r`. -/
@[reassoc (attr := simp 900)]
lemma edgeEpiStep_pageInfinityIso_inv' (r r' : ℤ) (h : r + 1 = r')
    [(CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E pq r)] [(CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E pq r')] [(CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E pq r')] :
    (edgeEpiStep E pq r r' h) ≫ ((pageInfinityIso E pq r')).inv =
    (CategoryTheory.SpectralSequence.edgeEpi E pq r) := by
  rw [← (CategoryTheory.SpectralSequence.edgeEpiSteps_eq_edgeEpiStep E _ _ _ h), edgeEpiSteps_pageInfinityIso_inv']

end

namespace Hom
open scoped _root_.CategoryTheory.SpectralSequence.Hom

variable {E}
variable {E' : CategoryTheory.SpectralSequence C c r₀} (f : E ⟶ E')

/-- The morphism induced on the infinity pages by a morphism of spectral sequences (zero when
either side has no infinity page at `pq`). -/
noncomputable def mapPageInfinity (pq : ι) :
    (CategoryTheory.SpectralSequence.pageInfinity E pq) ⟶ (CategoryTheory.SpectralSequence.pageInfinity E' pq) := by
  by_cases (CategoryTheory.SpectralSequence.HasPageInfinityAt E) pq
  · by_cases (CategoryTheory.SpectralSequence.HasPageInfinityAt E') pq
    · exact ((pageInfinityIso E pq _)).hom ≫ (f.hom (max ((CategoryTheory.SpectralSequence.rMin E pq)) ((CategoryTheory.SpectralSequence.rMin E' pq)))
        (((CategoryTheory.SpectralSequence.LE_rMin E pq)).trans (le_max_left _ _))).f pq ≫
        ((pageInfinityIso E' pq _)).inv
    · exact 0
  · exact 0

-- TODO: naturality of edgeEpiStep(s)

/-- Naturality of `edgeMonoStep`. -/
@[reassoc]
lemma edgeMonoStep_naturality (pq : ι) (r r' : ℤ) [(HasEdgeMonoAt E pq r)] [(HasEdgeMonoAt E' pq r)]
    (hrr' : r + 1 = r' := by lia) (hr : r₀ ≤ r := by lia) :
    (edgeMonoStep E pq r r' hrr') ≫ (f.hom r).f pq =
      (f.hom r').f pq ≫ (edgeMonoStep E' pq r r' hrr') := by
  rw [← CategoryTheory.cancel_epi (E.iso r r' pq hrr').hom, iso_hom_comp_edgeMonoStep_assoc _ _ _ _,
    ← CategoryTheory.cancel_epi ((E.page r).isoHomologyπ _ pq rfl (by simp)).hom,
    HomologicalComplex.isoHomologyπ_hom, HomologicalComplex.isoHomologyπ_hom_inv_id_assoc,
    ← CategoryTheory.SpectralSequence.Hom.comm_assoc f r r' pq hrr', iso_hom_comp_edgeMonoStep _ _ _ _,
    HomologicalComplex.homologyπ_naturality_assoc,
    HomologicalComplex.isoHomologyπ_hom_inv_id_assoc, HomologicalComplex.cyclesMap_i]

/-- Naturality of `edgeMonoSteps`. -/
@[reassoc]
lemma edgeMonoSteps_naturality (pq : ι) (r r' : ℤ)
    (hrr' : r ≤ r' := by lia) (hr₀ : r₀ ≤ r := by lia)
    [(CategoryTheory.SpectralSequence.HasPageInfinityAt E pq)] [(CategoryTheory.SpectralSequence.HasPageInfinityAt E' pq)]
    [(CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E pq r)] [(CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E' pq r)] :
    (CategoryTheory.SpectralSequence.edgeMonoSteps E pq r r' hrr') ≫ (f.hom r).f pq =
      (f.hom r').f pq ≫ (CategoryTheory.SpectralSequence.edgeMonoSteps E' pq r r' hrr') := by
  obtain ⟨k, hk⟩ := Int.le.dest hrr'
  revert r'
  induction k with
  | zero =>
    intro r' hrr' hr₀
    obtain rfl : r = r' := by omega
    simp
  | succ k hk =>
    intro r' hrr' hr₀
    rw [(edgeMonoSteps_eq_edgeMonoStep_comp_edgeMonoSteps E pq r (r + k) r'),
      assoc, hk (r + k) (by lia) rfl, edgeMonoStep_naturality_assoc _ _ _ _ _ (by lia),
      (edgeMonoSteps_eq_edgeMonoStep_comp_edgeMonoSteps E' pq r (r + k) r')]

/-- `mapPageInfinity` computed on any page `r` where both infinity pages are reached. -/
lemma mapPageInfinity_eq (pq : ι) (r : ℤ)
    [(CategoryTheory.SpectralSequence.HasPageInfinityAt E pq)] [(CategoryTheory.SpectralSequence.HasPageInfinityAt E' pq)]
    [(CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E pq r)] [(CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E pq r)]
    [(CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E' pq r)] [(CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E' pq r)] (hr : r₀ ≤ r := by lia) :
    mapPageInfinity f pq =
      ((pageInfinityIso E pq r)).hom ≫ (f.hom r).f pq ≫ ((pageInfinityIso E' pq r)).inv := by
  set r' := max ((CategoryTheory.SpectralSequence.rMin E pq)) ((CategoryTheory.SpectralSequence.rMin E' pq))
  have hrr' : r' ≤ r := max_le
    (max_le ((CategoryTheory.SpectralSequence.LE_of_hasEdgeMonoAtFrom E pq r)) ((CategoryTheory.SpectralSequence.LE_of_hasEdgeEpiAtFrom E pq r)))
    (max_le ((CategoryTheory.SpectralSequence.LE_of_hasEdgeMonoAtFrom E' pq r)) ((CategoryTheory.SpectralSequence.LE_of_hasEdgeEpiAtFrom E' pq r)))
  have : r₀ ≤ r' := ((CategoryTheory.SpectralSequence.LE_rMin E pq)).trans (le_max_left _ _)
  dsimp [mapPageInfinity]
  rw [dite_eq_left (by infer_instance), dite_eq_left (by infer_instance),
    ← (pageInfinityIso_hom_edgeEpiSteps E pq r' r hrr'),
    ← (edgeMonoSteps_pageInfinityIso_inv E' pq r' r hrr'), assoc,
    ← edgeMonoSteps_naturality_assoc _ _ _ _ ,
    edgeEpiSteps_edgeMonoSteps_assoc _ _ _ _]

/-- `mapPageInfinity f` is an isomorphism as soon as `f` is an isomorphism on some page. -/
lemma isIso_mapPageInfinity_of_isIso_hom (r : ℤ) (pq : ι) {hr : r₀ ≤ r}
    (hf : CategoryTheory.IsIso (f.hom r hr)) [(CategoryTheory.SpectralSequence.HasPageInfinityAt E pq)] [(CategoryTheory.SpectralSequence.HasPageInfinityAt E' pq)] :
    CategoryTheory.IsIso (mapPageInfinity f pq) := by
  let r' := max r (max ((CategoryTheory.SpectralSequence.rMin E pq)) ((CategoryTheory.SpectralSequence.rMin E' pq)))
  have hr' : r₀ ≤ r' := hr.trans (le_max_left _ _)
  rw [mapPageInfinity_eq f pq r']
  have := isIso_hom_of_GE f r r' (le_max_left _ _) hf
  infer_instance

end Hom

end SpectralSequence

namespace CohomologicalSpectralSequenceNat

section

variable (E : CategoryTheory.CohomologicalSpectralSequenceNat C r₀)

/-- In a first quadrant cohomological spectral sequence, the differentials out of `pq` vanish
on the page `r` as soon as `pq.2 + 2 ≤ r`. -/
lemma hasEdgeEpiAt
    (pq : ℕ × ℕ) (r : ℤ) (hpq : pq.2 + 2 ≤ r := by lia) (hr₀ : r₀ ≤ r := by lia) :
    (CategoryTheory.SpectralSequence.HasEdgeEpiAt E pq r) where
  zero pq' := by
    apply HomologicalComplex.shape
    intro h
    simp only [ComplexShape.spectralSequenceNat_rel_iff] at h
    lia

/-- In a first quadrant cohomological spectral sequence, the differentials into `pq` vanish
on the page `r` as soon as `pq.1 + 1 ≤ r`. -/
lemma hasEdgeMonoAt
    (pq : ℕ × ℕ) (r : ℤ) (hpq : pq.1 + 1 ≤ r := by lia) (hr₀ : r₀ ≤ r := by lia) :
    (CategoryTheory.SpectralSequence.HasEdgeMonoAt E pq r) where
  zero pq' := by
    apply HomologicalComplex.shape
    intro h
    simp only [ComplexShape.spectralSequenceNat_rel_iff] at h
    lia

/-- A first quadrant cohomological spectral sequence has an infinity page everywhere. -/
instance (pq : ℕ × ℕ) : (CategoryTheory.SpectralSequence.HasPageInfinityAt E pq) where
  nonempty_hasEdgeEpiSet :=
    ⟨max r₀ (pq.2 + 2), ⟨le_max_left _ _, fun _ hr ↦
      (hasEdgeEpiAt E _ _ ((le_max_right _ _).trans hr) ((le_max_left _ _).trans hr))⟩⟩
  nonempty_hasEdgeMonoSet :=
    ⟨max r₀ (pq.1 + 1), ⟨le_max_left _ _, fun _ hr ↦
      (hasEdgeMonoAt E _ _ ((le_max_right _ _).trans hr) ((le_max_left _ _).trans hr))⟩⟩

/-- `E.HasEdgeEpiAtFrom pq r` as soon as `pq.2 + 2 ≤ r`, in the first quadrant case. -/
lemma hasEdgeEpiAtFrom
    (pq : ℕ × ℕ) (r : ℤ) (hpq : pq.2 + 2 ≤ r := by lia) (hr₀ : r₀ ≤ r := by lia) :
    (CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E pq r) where
  le := (CategoryTheory.SpectralSequence.rFromMin_LE E _ _ ⟨hr₀, fun r' hrr' ↦ hasEdgeEpiAt _ _ _⟩)

/-- `E.HasEdgeMonoAtFrom pq r` as soon as `pq.1 + 1 ≤ r`, in the first quadrant case. -/
lemma hasEdgeMonoAtFrom
    (pq : ℕ × ℕ) (r : ℤ) (hpq : pq.1 + 1 ≤ r := by lia) (hr₀ : r₀ ≤ r := by lia) :
    (CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E pq r) where
  le := (CategoryTheory.SpectralSequence.rToMin_LE E _ _ ⟨hr₀, fun _ _ ↦ hasEdgeMonoAt _ _ _⟩)

end

section

variable (E : CategoryTheory.CohomologicalSpectralSequenceNat C 2)

/-- Edge epimorphisms from the bottom row of a first quadrant `E₂`-spectral sequence. -/
instance (p : ℕ) : (CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E ⟨p, 0⟩ 2) :=
  hasEdgeEpiAtFrom _ _ _

/-- Edge epimorphisms from the second row of a first quadrant `E₂`-spectral sequence. -/
instance (p : ℕ) : (CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E ⟨p, 1⟩ 3) :=
  hasEdgeEpiAtFrom _ _ _

/-- Edge monomorphisms into the first column of a first quadrant `E₂`-spectral sequence. -/
instance (q : ℕ) : (CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E ⟨0, q⟩ 2) :=
  hasEdgeMonoAtFrom _ _ _

/-- Edge monomorphisms into the second column of a first quadrant `E₂`-spectral sequence. -/
instance (q : ℕ) : (CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E ⟨1, q⟩ 2) :=
  hasEdgeMonoAtFrom _ _ _

/-- Edge monomorphisms into the third column of a first quadrant `E₂`-spectral sequence. -/
instance (q : ℕ) : (CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E ⟨2, q⟩ 3) :=
  hasEdgeMonoAtFrom _ _ _

end

section

variable (E : CategoryTheory.CohomologicalSpectralSequenceNat C 1)

/-- Edge epimorphisms from the bottom row of a first quadrant `E₁`-spectral sequence. -/
instance (p : ℕ) : (CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E ⟨p, 0⟩ 2) :=
  hasEdgeEpiAtFrom _ _ _

/-- Edge epimorphisms from the second row of a first quadrant `E₁`-spectral sequence. -/
instance (p : ℕ) : (CategoryTheory.SpectralSequence.HasEdgeEpiAtFrom E ⟨p, 1⟩ 3) :=
  hasEdgeEpiAtFrom _ _ _

/-- Edge monomorphisms into the first column of a first quadrant `E₁`-spectral sequence,
from the first page on. -/
instance (q : ℕ) : (CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E ⟨0, q⟩ 1) :=
  hasEdgeMonoAtFrom _ _ _

/-- Edge monomorphisms into the first column of a first quadrant `E₁`-spectral sequence. -/
instance (q : ℕ) : (CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E ⟨0, q⟩ 2) :=
  hasEdgeMonoAtFrom _ _ _

/-- Edge monomorphisms into the second column of a first quadrant `E₁`-spectral sequence. -/
instance (q : ℕ) : (CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E ⟨1, q⟩ 2) :=
  hasEdgeMonoAtFrom _ _ _

/-- Edge monomorphisms into the third column of a first quadrant `E₁`-spectral sequence. -/
instance (q : ℕ) : (CategoryTheory.SpectralSequence.HasEdgeMonoAtFrom E ⟨2, q⟩ 3) :=
  hasEdgeMonoAtFrom _ _ _

end

end CohomologicalSpectralSequenceNat

end CategoryTheory
end Stacks
