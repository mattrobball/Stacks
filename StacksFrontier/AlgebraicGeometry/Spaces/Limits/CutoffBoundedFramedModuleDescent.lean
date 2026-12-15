module

public import StacksFrontier.AlgebraicGeometry.Spaces.Limits.FramedModuleDescent
public import StacksFrontier.AlgebraicGeometry.Spaces.Limits.CutoffBoundedStageChartSystem

/-!
# A module with frames on base-changed charts descends to a stage of a system bounded by the cutoff

Let `X = lim Xᵢ` be the limit of a cofiltered system of quasi-compact quasi-separated algebraic
spaces with affine transition morphisms which is bounded by the cutoff
(`AlgebraicGeometry.Space.IsCutoffBoundedSystem`), and let `W k` be a finite family of étale charts
of a stage `X_j`, jointly surjective on points. Let `E` be an `𝒪_X`-module with frames over the
base changes `W k ×_{X_j} X`. Then at some later stage `X_s` there is an `𝒪_{X_s}`-module `M` with
frames of the same sizes over the base changes `W k ×_{X_j} X_s`, such that `E ≅ f_s^* M`.

## Main definitions

* `AlgebraicGeometry.Space.IsCutoffBoundedSystem.limMatrix`: the transition matrices of the frames
  of `E` on the base changes of the products of the charts.

## Main results

* `AlgebraicGeometry.Space.IsCutoffBoundedSystem.exists_common_stage`: a finite family of regular
  functions on base changes to the limit comes from one stage.
* `AlgebraicGeometry.Space.IsCutoffBoundedSystem.nonempty_iso_stageGlueModule`: the module glued at
  a stage from descended transition matrices pulls back to `E`.
* `AlgebraicGeometry.Space.IsCutoffBoundedSystem.exists_stage_model_of_frames`: a module with
  frames on the base changes of finitely many charts descends to a stage.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite Limits Cardinal Stacks.SheafOfModules.ChartFrames

universe u

namespace AlgebraicGeometry.Space.IsCutoffBoundedSystem

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (hZ : B.Contains (⊤_ Scheme.{u}))

variable {I : Type u} [Category.{u} I] [IsCofiltered I]
  (D : I ⥤ (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
  (hc : Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem B S hS D)
  (hD : ∀ i, Stacks.AlgebraicGeometry.IsAlgebraicSpace B S hS (D.obj i))
  (hAffine : ∀ {i j : I} (f : i ⟶ j), Stacks.AlgebraicGeometry.Space.IsAffineHom B S hS (D.map f))
  (hQc : ∀ i, Stacks.AlgebraicGeometry.Space.IsQuasiCompactSpace B S hS (D.obj i))
  (hQs : ∀ i, Stacks.AlgebraicGeometry.Space.IsAbsolutelyQuasiSeparated B S hS hZ (D.obj i))
  {j : I}

include hc hQc hQs in
/-- A finite family of regular functions on base changes to the limit comes from one stage. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.exists_common_stage {ι : Type} [Finite ι] (T : ι → Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (D.obj j))
    (hTqc : ∀ i, Stacks.AlgebraicGeometry.Space.IsQuasiCompactSpace B S hS (yoneda.obj (T i).obj.left))
    (hTqs : ∀ i, Stacks.AlgebraicGeometry.Space.IsAbsolutelyQuasiSeparated B S hS hZ (yoneda.obj (T i).obj.left))
    (y : ∀ i, Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj
      (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limChart B S hS D hc hD hAffine (T i)).obj.left, ⊤)) :
    ∃ (s : Over j) (x : ∀ i, Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj
        (Stacks.AlgebraicGeometry.Space.laterStageChart B S hS D hD hAffine (T i) s).obj.left, ⊤)),
      ∀ i, Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limToStage B S hS D hc hD hAffine (T i) s) (x i) = y i := by
  have := Fintype.ofFinite ι
  choose s₀ x₀ hx₀ using fun i ↦ Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.exists_gpb_limToStage_eq B S hS D hc hD hAffine
    (T i) hZ hQc hQs (hTqc i) (hTqs i) (y i)
  obtain ⟨c⟩ := IsCofiltered.cone_nonempty (Discrete.functor s₀)
  refine ⟨c.pt, fun i ↦ Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.stageToStage B S hS D hD hAffine (T i) (c.π.app ⟨i⟩)) (x₀ i),
    fun i ↦ ?_⟩
  rw [← Stacks.AlgebraicGeometry.Space.gpb_comp, Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limToStage_stageToStage]
  exact hx₀ i

include hc hQc hQs in
/-- A finite family of equations between regular functions on base changes to a stage, holding
on the base changes to the limit, holds at a later stage. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.exists_common_stage_eq {ι : Type} [Finite ι]
    (T : ι → Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (D.obj j))
    (hTqc : ∀ i, Stacks.AlgebraicGeometry.Space.IsQuasiCompactSpace B S hS (yoneda.obj (T i).obj.left))
    (hTqs : ∀ i, Stacks.AlgebraicGeometry.Space.IsAbsolutelyQuasiSeparated B S hS hZ (yoneda.obj (T i).obj.left)) {s : Over j}
    (x₁ x₂ : ∀ i, Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj
      (Stacks.AlgebraicGeometry.Space.laterStageChart B S hS D hD hAffine (T i) s).obj.left, ⊤))
    (h : ∀ i, Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limToStage B S hS D hc hD hAffine (T i) s) (x₁ i) =
      Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limToStage B S hS D hc hD hAffine (T i) s) (x₂ i)) :
    ∃ (s' : Over j) (d : s' ⟶ s), ∀ i,
      Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.stageToStage B S hS D hD hAffine (T i) d) (x₁ i) =
        Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.stageToStage B S hS D hD hAffine (T i) d) (x₂ i) := by
  classical
  have := Fintype.ofFinite ι
  choose s₀ d₀ hd₀ using fun i ↦ Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.exists_gpb_stageToStage_eq B S hS D hc hD hAffine
    (T i) hZ hQc hQs (hTqc i) (hTqs i) (x₁ i) (x₂ i) (h i)
  obtain ⟨c⟩ := IsCofiltered.cone_nonempty (WidePullbackShape.wideCospan s s₀ d₀)
  refine ⟨c.pt, c.π.app none, fun i ↦ ?_⟩
  have hw : c.π.app (some i) ≫ d₀ i = c.π.app none := c.w (WidePullbackShape.Hom.term i)
  rw [← hw, Stacks.AlgebraicGeometry.Space.stageToStage_comp, Stacks.AlgebraicGeometry.Space.gpb_comp, Stacks.AlgebraicGeometry.Space.gpb_comp, hd₀]

include hc hQc hQs in
/-- A finite family of matrices of regular functions on base changes to the limit comes from one
stage. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.exists_common_stage_matrix {K : Type} [Finite K] (n : K → ℕ)
    (T : K → K → Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (D.obj j))
    (hTqc : ∀ k l, Stacks.AlgebraicGeometry.Space.IsQuasiCompactSpace B S hS (yoneda.obj (T k l).obj.left))
    (hTqs : ∀ k l, Stacks.AlgebraicGeometry.Space.IsAbsolutelyQuasiSeparated B S hS hZ (yoneda.obj (T k l).obj.left))
    (y : ∀ k l, Fin (n k) → Fin (n l) → Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj
      (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limChart B S hS D hc hD hAffine (T k l)).obj.left, ⊤)) :
    ∃ (s : Over j) (x : ∀ k l, Fin (n k) → Fin (n l) → Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj
        (Stacks.AlgebraicGeometry.Space.laterStageChart B S hS D hD hAffine (T k l) s).obj.left, ⊤)),
      ∀ k l a b, Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limToStage B S hS D hc hD hAffine (T k l) s) (x k l a b) =
        y k l a b := by
  obtain ⟨s, x, hx⟩ := Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.exists_common_stage B S hS hZ D hc hD hAffine hQc hQs
    (ι := Σ p : K × K, Fin (n p.1) × Fin (n p.2)) (fun i ↦ T i.1.1 i.1.2)
    (fun i ↦ hTqc _ _) (fun i ↦ hTqs _ _) (fun i ↦ y i.1.1 i.1.2 i.2.1 i.2.2)
  exact ⟨s, fun k l a b ↦ x ⟨(k, l), (a, b)⟩, fun k l a b ↦ hx ⟨(k, l), (a, b)⟩⟩

include hc hQc hQs in
/-- A finite family of equations between regular functions on base changes to a stage, indexed
over a finite family of charts, holding on the base changes to the limit, holds at a later
stage. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.exists_common_stage_eq_family {ι : Type} [Finite ι] (κ : ι → Type)
    [∀ i, Finite (κ i)] (T : ι → Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (D.obj j))
    (hTqc : ∀ i, Stacks.AlgebraicGeometry.Space.IsQuasiCompactSpace B S hS (yoneda.obj (T i).obj.left))
    (hTqs : ∀ i, Stacks.AlgebraicGeometry.Space.IsAbsolutelyQuasiSeparated B S hS hZ (yoneda.obj (T i).obj.left)) {s : Over j}
    (x₁ x₂ : ∀ i, κ i → Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj
      (Stacks.AlgebraicGeometry.Space.laterStageChart B S hS D hD hAffine (T i) s).obj.left, ⊤))
    (h : ∀ i c, Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limToStage B S hS D hc hD hAffine (T i) s) (x₁ i c) =
      Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limToStage B S hS D hc hD hAffine (T i) s) (x₂ i c)) :
    ∃ (s' : Over j) (d : s' ⟶ s), ∀ i c,
      Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.stageToStage B S hS D hD hAffine (T i) d) (x₁ i c) =
        Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.stageToStage B S hS D hD hAffine (T i) d) (x₂ i c) := by
  obtain ⟨s', d, hd⟩ := Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.exists_common_stage_eq B S hS hZ D hc hD hAffine hQc hQs
    (ι := Σ i, κ i) (fun p ↦ T p.1) (fun p ↦ hTqc _) (fun p ↦ hTqs _)
    (fun p ↦ x₁ p.1 p.2) (fun p ↦ x₂ p.1 p.2) (fun p ↦ h p.1 p.2)
  exact ⟨s', d, fun i c ↦ hd ⟨i, c⟩⟩

include hc hQc hQs in
/-- A finite family of equations between regular functions on base changes to a stage, indexed
over a finite family of charts indexed by triples, holding on the base changes to the limit, holds
at a later stage. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.exists_common_stage_eq_triple {K : Type} [Finite K]
    (κ : K → K → K → Type) [∀ k l m, Finite (κ k l m)]
    (T : K → K → K → Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (D.obj j))
    (hTqc : ∀ k l m, Stacks.AlgebraicGeometry.Space.IsQuasiCompactSpace B S hS (yoneda.obj (T k l m).obj.left))
    (hTqs : ∀ k l m, Stacks.AlgebraicGeometry.Space.IsAbsolutelyQuasiSeparated B S hS hZ (yoneda.obj (T k l m).obj.left))
    {s : Over j} (x₁ x₂ : ∀ k l m, κ k l m → Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj
      (Stacks.AlgebraicGeometry.Space.laterStageChart B S hS D hD hAffine (T k l m) s).obj.left, ⊤))
    (h : ∀ k l m c, Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limToStage B S hS D hc hD hAffine (T k l m) s) (x₁ k l m c) =
      Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limToStage B S hS D hc hD hAffine (T k l m) s) (x₂ k l m c)) :
    ∃ (s' : Over j) (d : s' ⟶ s), ∀ k l m c,
      Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.stageToStage B S hS D hD hAffine (T k l m) d) (x₁ k l m c) =
        Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.stageToStage B S hS D hD hAffine (T k l m) d) (x₂ k l m c) := by
  obtain ⟨s', d, hd⟩ := Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.exists_common_stage_eq_family B S hS hZ D hc hD hAffine hQc
    hQs (fun p : K × K × K ↦ κ p.1 p.2.1 p.2.2) (fun p ↦ T p.1 p.2.1 p.2.2)
    (fun p ↦ hTqc _ _ _) (fun p ↦ hTqs _ _ _) (fun p ↦ x₁ p.1 p.2.1 p.2.2)
    (fun p ↦ x₂ p.1 p.2.1 p.2.2) (fun p ↦ h p.1 p.2.1 p.2.2)
  exact ⟨s', d, fun k l m c ↦ hd (k, l, m) c⟩

/-! ### The transition matrices of a module with frames on the base changes -/

section LimitMatrices

variable {K : Type} (W : K → Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj)
  (E : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limitAlgebraicSpace B S hS D hc hD hAffine).obj
    (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limitAlgebraicSpace B S hS D hc hD hAffine).property)
  {n : K → ℕ} {e : ∀ k, Fin (n k) → (Stacks.AlgebraicGeometry.Space.sval E).obj (op (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limChart B S hS D hc hD hAffine
      (W k)))}
  (he : ∀ k, IsFrame (Stacks.AlgebraicGeometry.Space.sval E) (e k))

/-- Base change to the limit. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.sbl :=
  Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limitProjection B S hS D hc hD hAffine j)
    (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.rep_limitProjection B S hS D hc hD hAffine j)

/-- The transition matrices of the frames of `E`, on the base changes of the products. -/
def _root_.Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limMatrix (k l : K) (a : Fin (n k)) (b : Fin (n l)) :
    Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj
      (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limChart B S hS D hc hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace
          B S hS D hD j).obj (W k) (W l))).obj.left, ⊤) :=
  Stacks.SheafOfModules.ChartFrames.trans he ((Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.sbl B S hS D hc hD hAffine).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodFst B S hS
      (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l)))
    ((Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.sbl B S hS D hc hD hAffine).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodSnd B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace
        B S hS D hD j).obj (W k) (W l))) a b

/-- Pulling back the transition coordinate `trans he α β a b` along `g` gives the transition
coordinate of `g ≫ α` and `g ≫ β`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.gpb_trans {T T' : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limitAlgebraicSpace B S hS D hc hD
    hAffine).obj}
    (g : T' ⟶ T) {k l : K}
    (α : T ⟶ Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limChart B S hS D hc hD hAffine (W k))
    (β : T ⟶ Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limChart B S hS D hc hD hAffine (W l)) (a : Fin (n k)) (b : Fin (n l)) :
    Stacks.AlgebraicGeometry.Space.gpb g.hom.left (Stacks.SheafOfModules.ChartFrames.trans he α β a b) = Stacks.SheafOfModules.ChartFrames.trans he (g ≫ α) (g ≫ β) a b :=
  trans_res he g α β a b

/-- Pulling back `limMatrix k l a b` along the base change of `g` is the transition coordinate of
the base changes of the composites of `g` with the projections. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.gpb_limMatrix {T : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj}
    {k l : K} (g : T ⟶
        Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l))
    (g₁ : T ⟶ W k) (g₂ : T ⟶ W l)
    (h₁ : g ≫ Stacks.AlgebraicGeometry.Space.SmallEtale.prodFst B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l) = g₁)
    (h₂ : g ≫ Stacks.AlgebraicGeometry.Space.SmallEtale.prodSnd B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l) = g₂)
    (a : Fin (n k)) (b : Fin (n l)) :
    Stacks.AlgebraicGeometry.Space.gpb ((Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.sbl B S hS D hc hD hAffine).map g).hom.left
        (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limMatrix B S hS D hc hD hAffine W E he k l a b) =
      Stacks.SheafOfModules.ChartFrames.trans he ((Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.sbl B S hS D hc hD hAffine).map g₁) ((Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.sbl B S hS D hc hD hAffine).map g₂) a b := by
  subst h₁ h₂
  rw [Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limMatrix, Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.gpb_trans, Functor.map_comp, Functor.map_comp]

/-- The pullback of the transition matrix `limMatrix k k` along the diagonal of `W k` is the
identity matrix. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limMatrix_diag (k : K) (a b : Fin (n k)) :
    Stacks.AlgebraicGeometry.Space.gpb ((Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.sbl B S hS D hc hD hAffine).map (Stacks.AlgebraicGeometry.Space.stageChartDiagonal B S hS D hD W k)).hom.left
        (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limMatrix B S hS D hc hD hAffine W E he k k a b) =
      if a = b then 1 else 0 := by
  rw [Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.gpb_limMatrix B S hS D hc hD hAffine W E he _ _ _ (Stacks.AlgebraicGeometry.Space.stageChartDiagonal_fst B S hS D hD W k)
    (Stacks.AlgebraicGeometry.Space.stageChartDiagonal_snd B S hS D hD W k), CategoryTheory.Functor.map_id]
  exact trans_self he _ a b

/-- The transition matrices satisfy the cocycle condition on the base changes of the triple
products of the charts. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limMatrix_cocycle (k l m : K) (a : Fin (n k)) (b : Fin (n m)) :
    ∑ x, Stacks.AlgebraicGeometry.Space.gpb ((Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.sbl B S hS D hc hD hAffine).map (Stacks.AlgebraicGeometry.Space.tripPair₁₂ B S hS D hD W k l
        m)).hom.left
        (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limMatrix B S hS D hc hD hAffine W E he k l a x) *
      Stacks.AlgebraicGeometry.Space.gpb ((Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.sbl B S hS D hc hD hAffine).map
        (Stacks.AlgebraicGeometry.Space.SmallEtale.prodSnd B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj
            B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W l) (W m)))).hom.left
        (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limMatrix B S hS D hc hD hAffine W E he l m x b) =
    Stacks.AlgebraicGeometry.Space.gpb ((Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.sbl B S hS D hc hD hAffine).map (Stacks.AlgebraicGeometry.Space.tripPair₁₃ B S hS D hD W k l m)).hom.left
        (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limMatrix B S hS D hc hD hAffine W E he k m a b) := by
  rw [Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.gpb_limMatrix B S hS D hc hD hAffine W E he _ _ _ (Stacks.AlgebraicGeometry.Space.tripPair₁₃_fst B S hS D hD W k l m)
    (Stacks.AlgebraicGeometry.Space.tripPair₁₃_snd B S hS D hD W k l m)]
  simp only [Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.gpb_limMatrix B S hS D hc hD hAffine W E he _ _ _ (Stacks.AlgebraicGeometry.Space.tripPair₁₂_fst B S hS D hD W k l m)
    (Stacks.AlgebraicGeometry.Space.tripPair₁₂_snd B S hS D hD W k l m), Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.gpb_limMatrix B S hS D hc hD hAffine W E he _ _ _ rfl rfl,
    Functor.map_comp]
  exact trans_comp he _ _ _ a b

end LimitMatrices

/-! ### Moving functions along base changes of chart morphisms -/

section Moving

variable {T T' : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj} (h : T ⟶ T')

/-- Pulling back along `limToStage` commutes with pulling back along the base changes of a
morphism of charts `h`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.gpb_limToStage_map (s : Over j)
    (y : Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj (Stacks.AlgebraicGeometry.Space.laterStageChart B S hS D hD hAffine T' s).obj.left,
        ⊤)) :
    Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limToStage B S hS D hc hD hAffine T s)
        (Stacks.AlgebraicGeometry.Space.gpb ((Stacks.AlgebraicGeometry.Space.sbs B S hS D hD hAffine s).map h).hom.left y) =
      Stacks.AlgebraicGeometry.Space.gpb ((Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.sbl B S hS D hc hD hAffine).map h).hom.left
        (Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limToStage B S hS D hc hD hAffine T' s) y) :=
  (Stacks.AlgebraicGeometry.Space.gpb_comp _ _ y).symm.trans ((congrArg (fun g ↦ Stacks.AlgebraicGeometry.Space.gpb g y)
    (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limToStage_naturality B S hS D hc hD hAffine h s).symm).trans (Stacks.AlgebraicGeometry.Space.gpb_comp _ _ y))

/-- If `y` at the stage `s` pulls back to `z` on the limit, then `y` pulled back along the base
change of `h` pulls back to `z` pulled back along the base change of `h` on the limit. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.gpb_limToStage_map_eq (s : Over j)
    (y : Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj (Stacks.AlgebraicGeometry.Space.laterStageChart B S hS D hD hAffine T' s).obj.left,
        ⊤))
    (z : Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj
      (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limChart B S hS D hc hD hAffine T').obj.left, ⊤))
    (hy : Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limToStage B S hS D hc hD hAffine T' s) y = z) :
    Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limToStage B S hS D hc hD hAffine T s)
        (Stacks.AlgebraicGeometry.Space.gpb ((Stacks.AlgebraicGeometry.Space.sbs B S hS D hD hAffine s).map h).hom.left y) =
      Stacks.AlgebraicGeometry.Space.gpb ((Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.sbl B S hS D hc hD hAffine).map h).hom.left z :=
  (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.gpb_limToStage_map B S hS D hc hD hAffine h s y).trans (congrArg _ hy)

end Moving

/-- `stageToLim` is natural with respect to the base changes of a morphism of charts `h`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.stageToLim_naturality_sbs {T T' : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj}
    (h : T ⟶ T') (s : Over j) :
    (Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limitProjection B S hS D hc hD hAffine s.left)
        (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.rep_limitProjection B S hS D hc hD hAffine s.left)).map
        ((Stacks.AlgebraicGeometry.Space.sbs B S hS D hD hAffine s).map h) ≫ Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.stageToLim B S hS D hc hD hAffine T' s =
      Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.stageToLim B S hS D hc hD hAffine T s ≫
        (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.sbl B S hS D hc hD hAffine).map h :=
  Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.stageToLim_naturality B S hS D hc hD hAffine h s

/-! ### The coordinates of the frames of `E` on the base changes of a later stage -/

section Comparison

variable {K : Type} (W : K → Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj)
  (E : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limitAlgebraicSpace B S hS D hc hD hAffine).obj
    (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limitAlgebraicSpace B S hS D hc hD hAffine).property)
  {n : K → ℕ}
  {e : ∀ k, Fin (n k) → (Stacks.AlgebraicGeometry.Space.sval E).obj (op (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limChart B S hS D hc hD hAffine (W k)))}
  (he : ∀ k, IsFrame (Stacks.AlgebraicGeometry.Space.sval E) (e k))

/-- If `x` at the stage `s₁` pulls back to the entry `limMatrix k l a b` on the limit, then its
pullback to the stage `s₂` and then to the limit is the transition coordinate of the frames of `E`
along the composites of `stageToLim` with the two projections. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.gpb_sbcProj_stageToStage_eq_trans {s₁ s₂ : Over j} (d : s₂ ⟶ s₁) (k l : K)
    (a : Fin (n k)) (b : Fin (n l))
    (x : Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj (Stacks.AlgebraicGeometry.Space.laterStageChart B S hS D hD hAffine
        (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l))
        s₁).obj.left, ⊤))
    (hx : Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limToStage B S hS D hc hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS
        (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l)) s₁) x =
      Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limMatrix B S hS D hc hD hAffine W E he k l a b) :
    Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.sbcProj (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limitProjection B S hS D hc hD hAffine s₂.left) (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.rep_limitProjection
        B S hS D hc hD hAffine s₂.left) (Stacks.AlgebraicGeometry.Space.laterStageChart B S hS D hD hAffine
        (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l)) s₂))
        (Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.stageToStage B S hS D hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S
            hS D hD j).obj (W k) (W l)) d) x) =
      Stacks.SheafOfModules.ChartFrames.trans he ((Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.stageToLim B S hS D hc hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS
          (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l)) s₂) ≫ ((Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.sbl B S hS D hc
          hD hAffine).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodFst B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k)
          (W l)))) ((Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.stageToLim B S hS D hc hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS
          (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l)) s₂) ≫ ((Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.sbl B S hS D hc
          hD hAffine).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodSnd B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k)
          (W l)))) a b := by
  have e5 : (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.stageToLim B S hS D hc hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS
      (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l))
      s₂).hom.left ≫ Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limToStage B S hS D hc hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS
      (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l)) s₁ =
      Stacks.AlgebraicGeometry.Space.sbcProj (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limitProjection B S hS D hc hD hAffine s₂.left) (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.rep_limitProjection B
          S hS D hc hD hAffine s₂.left) (Stacks.AlgebraicGeometry.Space.laterStageChart B S hS D hD hAffine
          (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l)) s₂) ≫
        Stacks.AlgebraicGeometry.Space.stageToStage B S hS D hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D
            hD j).obj (W k) (W l)) d :=
    (congrArg (_ ≫ ·) (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limToStage_stageToStage B S hS D hc hD hAffine
        (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l))
            d)).symm.trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.stageToLim_limToStage B S hS D hc hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS
            (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l)) s₂)))
  refine (Stacks.AlgebraicGeometry.Space.gpb_comp _ _ x).symm.trans ?_
  refine (congrArg (fun t ↦ Stacks.AlgebraicGeometry.Space.gpb t x) e5.symm).trans ?_
  refine (Stacks.AlgebraicGeometry.Space.gpb_comp _ _ x).trans ?_
  refine (congrArg (Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.stageToLim B S hS D hc hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS
      (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l)) s₂).hom.left) hx).trans ?_
  exact Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.gpb_trans B S hS D hc hD hAffine W E he (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.stageToLim B S hS D hc hD
      hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l))
      s₂) ((Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.sbl B S hS D hc hD hAffine).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodFst B S hS
      (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l))) ((Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.sbl B S hS D hc hD
      hAffine).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodSnd B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W
      l))) a b

/-- Restricting `e l b` along `stageToLim` and then along the base change of the second projection
is restricting it along `stageToLim` of the product followed by the second projection. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.res_stageToLim_prodSnd {s₂ : Over j} (k l : K) (b : Fin (n l)) :
    res (Stacks.AlgebraicGeometry.Space.sval E) ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limitProjection B S hS D hc hD hAffine
        s₂.left) (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.rep_limitProjection B S hS D hc hD hAffine s₂.left)).map ((Stacks.AlgebraicGeometry.Space.sbs B S
        hS D hD hAffine s₂).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodSnd B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj
        (W k) (W l)))) (res (Stacks.AlgebraicGeometry.Space.sval E) (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.stageToLim B S hS D hc hD hAffine (W l) s₂) (e l
        b)) =
      res (Stacks.AlgebraicGeometry.Space.sval E) ((Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.stageToLim B S hS D hc hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS
          (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l)) s₂) ≫ (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.sbl B S hS D hc hD
          hAffine).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodSnd B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W
          l))) (e l b) :=
  (res_comp _ _ _ _).symm.trans (congrArg (fun t ↦ res (Stacks.AlgebraicGeometry.Space.sval E) t (e l b))
    (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.stageToLim_naturality_sbs B S hS D hc hD hAffine (T := (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS
        (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l))) (Stacks.AlgebraicGeometry.Space.SmallEtale.prodSnd B S hS
        (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l)) s₂))

/-- The transition coordinate of the frames of `E` along the composites of `stageToLim` with the
two projections is a coordinate of the frame of `E` restricted along `stageToLim`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.trans_stageToLim_eq_coord_restrict {s₂ : Over j} (k l : K) (a : Fin (n k))
    (b : Fin (n l)) :
    Stacks.SheafOfModules.ChartFrames.trans he ((Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.stageToLim B S hS D hc hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS
        (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l)) s₂) ≫ ((Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.sbl B S hS D hc hD
        hAffine).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodFst B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W
        l)))) ((Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.stageToLim B S hS D hc hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS
        (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l)) s₂) ≫ ((Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.sbl B S hS D hc hD
        hAffine).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodSnd B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W
        l)))) a b =
      ((he k).restrict (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.stageToLim B S hS D hc hD hAffine (W k)
          s₂)).coord ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limitProjection B S hS D hc hD hAffine
          s₂.left) (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.rep_limitProjection B S hS D hc hD hAffine s₂.left)).map ((Stacks.AlgebraicGeometry.Space.sbs B S
          hS D hD hAffine s₂).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodFst B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj
          (W k) (W l))))
        (res (Stacks.AlgebraicGeometry.Space.sval E) ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limitProjection B S hS D hc hD hAffine
            s₂.left) (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.rep_limitProjection B S hS D hc hD hAffine s₂.left)).map ((Stacks.AlgebraicGeometry.Space.sbs B
            S hS D hD hAffine s₂).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodSnd B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD
            j).obj (W k) (W l)))) (res (Stacks.AlgebraicGeometry.Space.sval E) (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.stageToLim B S hS D hc hD hAffine (W l)
            s₂) (e l b))) a := by
  refine Eq.trans ?_ (congrFun (IsFrame.coord_restrict (he k) (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.stageToLim B S hS D hc
      hD hAffine (W k) s₂)
    ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limitProjection B S hS D hc hD hAffine s₂.left)
        (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.rep_limitProjection B S hS D hc hD hAffine s₂.left)).map ((Stacks.AlgebraicGeometry.Space.sbs B S hS D hD
        hAffine s₂).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodFst B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W
        l))))
    (res (Stacks.AlgebraicGeometry.Space.sval E) ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limitProjection B S hS D hc hD hAffine
        s₂.left) (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.rep_limitProjection B S hS D hc hD hAffine s₂.left)).map ((Stacks.AlgebraicGeometry.Space.sbs B S
        hS D hD hAffine s₂).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodSnd B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj
        (W k) (W l)))) (res (Stacks.AlgebraicGeometry.Space.sval E) (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.stageToLim B S hS D hc hD hAffine (W l) s₂) (e l
        b)))) a).symm
  have e3 : (Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limitProjection B S hS D hc hD hAffine s₂.left)
      (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.rep_limitProjection B S hS D hc hD hAffine s₂.left)).map ((Stacks.AlgebraicGeometry.Space.sbs B S hS D hD
      hAffine s₂).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodFst B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W
      l))) ≫ (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.stageToLim B S hS D hc hD hAffine (W k) s₂) =
        (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.stageToLim B S hS D hc hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS
          (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k)
      (W l)) s₂) ≫ (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.sbl B S hS D hc hD hAffine).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodFst B S hS
      (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l)) :=
    Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.stageToLim_naturality_sbs B S hS D hc hD hAffine (T := (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS
        (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l))) (Stacks.AlgebraicGeometry.Space.SmallEtale.prodFst B S hS
        (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l)) s₂
  change (he k).coord _ _ a = (he k).coord _ _ a
  rw [Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.res_stageToLim_prodSnd B S hS D hc hD hAffine W E k l b, e3]

/-- The coordinates of the frames of `E`, restricted to the base changes of a later stage, are the
pullbacks of descended transition matrices. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.coord_restrict_stageToLim {s₁ s₂ : Over j} (d : s₂ ⟶ s₁) (k l : K) (a : Fin (n k))
    (b : Fin (n l))
    (x : Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj (Stacks.AlgebraicGeometry.Space.laterStageChart B S hS D hD hAffine
        (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l))
        s₁).obj.left, ⊤))
    (hx : Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limToStage B S hS D hc hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS
        (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l)) s₁) x =
      Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limMatrix B S hS D hc hD hAffine W E he k l a b) :
    Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.sbcProj (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limitProjection B S hS D hc hD hAffine s₂.left) (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.rep_limitProjection
        B S hS D hc hD hAffine s₂.left) (Stacks.AlgebraicGeometry.Space.laterStageChart B S hS D hD hAffine
        (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l)) s₂))
        (Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.stageToStage B S hS D hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S
            hS D hD j).obj (W k) (W l)) d) x) =
      ((he k).restrict (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.stageToLim B S hS D hc hD hAffine (W k)
          s₂)).coord ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limitProjection B S hS D hc hD hAffine
          s₂.left) (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.rep_limitProjection B S hS D hc hD hAffine s₂.left)).map ((Stacks.AlgebraicGeometry.Space.sbs B S
          hS D hD hAffine s₂).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodFst B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj
          (W k) (W l))))
        (res (Stacks.AlgebraicGeometry.Space.sval E) ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limitProjection B S hS D hc hD hAffine
            s₂.left) (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.rep_limitProjection B S hS D hc hD hAffine s₂.left)).map ((Stacks.AlgebraicGeometry.Space.sbs B
            S hS D hD hAffine s₂).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodSnd B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD
            j).obj (W k) (W l)))) (res (Stacks.AlgebraicGeometry.Space.sval E) (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.stageToLim B S hS D hc hD hAffine (W l)
            s₂) (e l b))) a :=
  (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.gpb_sbcProj_stageToStage_eq_trans B S hS D hc hD hAffine W E he d k l a b x hx).trans
    (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.trans_stageToLim_eq_coord_restrict B S hS D hc hD hAffine W E he k l a b)

end Comparison

/-! ### The descent -/

section Descent

variable {K : Type} [Fintype K]
  (W : K → Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj) {n : K → ℕ}

variable {s₁ s₂ : Over j} (d : s₂ ⟶ s₁) (x : ∀ k l, Fin (n k) → Fin (n l) →
    Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj (Stacks.AlgebraicGeometry.Space.laterStageChart B S hS D hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B
    S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l)) s₁).obj.left, ⊤))

variable {W d x}

omit [Fintype K] in
variable (W) in
/-- Two morphisms from `V` to the base changes to the limit of the charts `W k` and `W l` at the
stage `s₂` factor through the base change of the product chart. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.stage_lift_limit (s₂ : Over j) (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS
      (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limitAlgebraicSpace B S hS D hc hD hAffine).obj) (k l : K)
    (h : V ⟶ (Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limitProjection B S hS D hc hD hAffine s₂.left)
        (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.rep_limitProjection B S hS D hc hD hAffine s₂.left)).obj (Stacks.AlgebraicGeometry.Space.laterStageChart B S
        hS D hD hAffine (W k) s₂)) (h' : V ⟶ (Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limitProjection B S hS D
        hc hD hAffine s₂.left) (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.rep_limitProjection B S hS D hc hD hAffine
        s₂.left)).obj (Stacks.AlgebraicGeometry.Space.laterStageChart B S hS D hD hAffine (W l) s₂)) :
    ∃ t : V ⟶ (Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limitProjection B S hS D hc hD hAffine s₂.left)
        (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.rep_limitProjection B S hS D hc hD hAffine s₂.left)).obj (Stacks.AlgebraicGeometry.Space.laterStageChart B S
        hS D hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W
        l)) s₂),
      t ≫ (Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limitProjection B S hS D hc hD hAffine s₂.left)
          (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.rep_limitProjection B S hS D hc hD hAffine s₂.left)).map ((Stacks.AlgebraicGeometry.Space.sbs B S hS D hD
          hAffine s₂).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodFst B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k)
          (W l))) = h ∧ t ≫ (Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limitProjection B S hS D hc hD
          hAffine s₂.left) (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.rep_limitProjection B S hS D hc hD hAffine
          s₂.left)).map ((Stacks.AlgebraicGeometry.Space.sbs B S hS D hD hAffine s₂).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodSnd B S hS
          (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l))) = h' :=
  ⟨_, (BinaryFan.IsLimit.lift' (Stacks.AlgebraicGeometry.Space.isLimitSmallBaseChangeOfIsLimit
      (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limitProjection B S hS D hc hD hAffine s₂.left) (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.rep_limitProjection B S hS D
      hc hD hAffine s₂.left)
    (Stacks.AlgebraicGeometry.Space.stageProdIsLimit B S hS D hD hAffine s₂ (W k) (W l))) h h').property⟩

variable (W d x) in
/-- The coordinates of the frames of the module glued at the stage `s₂`, transported to the limit,
are the coordinates of the frames of `E` restricted along `stageToLim`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.stageGlueModule_hcoord
    (E : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limitAlgebraicSpace B S hS D hc hD hAffine).obj
      (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limitAlgebraicSpace B S hS D hc hD hAffine).property)
    {e : ∀ k, Fin (n k) → (Stacks.AlgebraicGeometry.Space.sval E).obj (op (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limChart B S hS D hc hD hAffine (W k)))}
    (he : ∀ k, IsFrame (Stacks.AlgebraicGeometry.Space.sval E) (e k))
    (hx : ∀ k l a b, Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limToStage B S hS D hc hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS
        (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l)) s₁) (x k l a b) =
      Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limMatrix B S hS D hc hD hAffine W E he k l a b)
    (hU : (Stacks.AlgebraicGeometry.Space.stageGlueData B S hS D hD hAffine W s₂ n (Stacks.AlgebraicGeometry.Space.descMatrix B S hS D hD hAffine W d
        x)).Unit) (hC : (Stacks.AlgebraicGeometry.Space.stageGlueData B S hS D hD hAffine W s₂ n (Stacks.AlgebraicGeometry.Space.descMatrix B S hS D hD hAffine
        W d x)).Cocycle) (k l : K) (a : Fin (n k)) (b : Fin (n l)) :
    ((Stacks.AlgebraicGeometry.Space.smallBaseChangeSharp B S hS (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limitProjection B S hS D hc hD hAffine s₂.left)
        (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.rep_limitProjection B S hS D hc hD hAffine s₂.left)).hom.app (op
        (Stacks.AlgebraicGeometry.Space.laterStageChart B S hS D hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S
        hS D hD j).obj (W k) (W l)) s₂))).hom
        ((open scoped Classical in Stacks.AlgebraicGeometry.Space.isFrame_stageGlueModule B S hS D hD hAffine hU hC k).coord
          ((Stacks.AlgebraicGeometry.Space.sbs B S hS D hD hAffine s₂).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodFst B S hS
            (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l)))
          (res (Stacks.AlgebraicGeometry.Space.sval (Stacks.AlgebraicGeometry.Space.stageGlueModule B S hS D hD hAffine hU hC)) ((Stacks.AlgebraicGeometry.Space.sbs B S hS D hD hAffine
              s₂).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodSnd B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W
              l))) (Stacks.AlgebraicGeometry.Space.stageGlueFrame B S hS D hD hAffine hU hC l b)) a) =
      ((he k).restrict (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.stageToLim B S hS D hc hD hAffine (W k)
          s₂)).coord ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limitProjection B S hS D hc hD hAffine
          s₂.left) (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.rep_limitProjection B S hS D hc hD hAffine s₂.left)).map ((Stacks.AlgebraicGeometry.Space.sbs B S
          hS D hD hAffine s₂).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodFst B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj
          (W k) (W l))))
        (res (Stacks.AlgebraicGeometry.Space.sval E) ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limitProjection B S hS D hc hD hAffine
            s₂.left) (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.rep_limitProjection B S hS D hc hD hAffine s₂.left)).map ((Stacks.AlgebraicGeometry.Space.sbs B
            S hS D hD hAffine s₂).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodSnd B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD
            j).obj (W k) (W l)))) (res (Stacks.AlgebraicGeometry.Space.sval E) (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.stageToLim B S hS D hc hD hAffine (W l)
            s₂) (e l b))) a := by
  classical
  exact (Stacks.AlgebraicGeometry.Space.smallBaseChangeSharp_app_eq_gpb B S hS (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limitProjection B S hS D hc hD hAffine
      s₂.left) (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.rep_limitProjection B S hS D hc hD hAffine s₂.left) _ _).trans
    ((congrArg (Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.sbcProj (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limitProjection B S hS D hc hD hAffine s₂.left)
        (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.rep_limitProjection B S hS D hc hD hAffine s₂.left) (Stacks.AlgebraicGeometry.Space.laterStageChart B S hS D
        hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l))
        s₂)))
      (Stacks.AlgebraicGeometry.Space.stageGlueModule_coord B S hS D hD hAffine hU hC k l a b)).trans
    (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.coord_restrict_stageToLim B S hS D hc hD hAffine W E he d k l a b (x k l a b)
      (hx k l a b)))

omit [Fintype K] in
/-- The base changes to the limit of the charts `W k` at the stage `s₂` cover the limit. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.coversTop_stageLimChart (hW : Stacks.AlgebraicGeometry.Space.PointsCover W) (s₂ : Over j) :
    (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limitAlgebraicSpace B S hS D hc hD
        hAffine).obj).CoversTop
      (fun k ↦ (Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limitProjection B S hS D hc hD hAffine
          s₂.left) (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.rep_limitProjection B S hS D hc hD hAffine s₂.left)).obj
          (Stacks.AlgebraicGeometry.Space.laterStageChart B S hS D hD hAffine (W k) s₂)) :=
  Stacks.AlgebraicGeometry.Space.coversTop_of_pointsCover (Stacks.AlgebraicGeometry.Space.pointsCover_smallBaseChange (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limitProjection B S hS D hc
      hD hAffine s₂.left) (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.rep_limitProjection B S hS D hc hD hAffine s₂.left)
    (Stacks.AlgebraicGeometry.Space.pointsCover_smallBaseChange (Stacks.AlgebraicGeometry.Space.stageTransition B S hS D hD s₂.hom)
      (Stacks.AlgebraicGeometry.Space.rep_stageTransition B S hS D hD hAffine s₂.hom) hW))

variable (W d x) in
/-- The module glued at the stage `s₂` from the descended transition matrices pulls back to `E`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.nonempty_iso_stageGlueModule (hW : Stacks.AlgebraicGeometry.Space.PointsCover W)
    (E : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limitAlgebraicSpace B S hS D hc hD hAffine).obj
      (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limitAlgebraicSpace B S hS D hc hD hAffine).property)
    {e : ∀ k, Fin (n k) → (Stacks.AlgebraicGeometry.Space.sval E).obj (op (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limChart B S hS D hc hD hAffine (W k)))}
    (he : ∀ k, IsFrame (Stacks.AlgebraicGeometry.Space.sval E) (e k))
    (hx : ∀ k l a b, Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limToStage B S hS D hc hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS
        (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l)) s₁) (x k l a b) =
      Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limMatrix B S hS D hc hD hAffine W E he k l a b)
    (hU : (Stacks.AlgebraicGeometry.Space.stageGlueData B S hS D hD hAffine W s₂ n (Stacks.AlgebraicGeometry.Space.descMatrix B S hS D hD hAffine W d
        x)).Unit) (hC : (Stacks.AlgebraicGeometry.Space.stageGlueData B S hS D hD hAffine W s₂ n (Stacks.AlgebraicGeometry.Space.descMatrix B S hS D hD hAffine
        W d x)).Cocycle) :
    Nonempty (E ≅ (Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limitProjection B S hS D hc hD hAffine
        s₂.left)).obj (Stacks.AlgebraicGeometry.Space.stageGlueModule B S hS D hD hAffine hU hC)) := by
  classical
  refine Stacks.AlgebraicGeometry.Space.nonempty_iso_modulePullback_of_frames (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limitProjection B S hS D hc hD hAffine
      s₂.left) (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.rep_limitProjection B S hS D hc hD hAffine s₂.left)
    (W := fun k ↦ (Stacks.AlgebraicGeometry.Space.laterStageChart B S hS D hD hAffine (W k) s₂))
    (Stacks.AlgebraicGeometry.Space.coversTop_stageChart B S hS D hD hAffine hW s₂) (Stacks.AlgebraicGeometry.Space.stageGlueModule B S hS D hD hAffine hU hC)
    (Stacks.AlgebraicGeometry.Space.isFrame_stageGlueModule B S hS D hD hAffine hU hC) E
    (e' := fun k a ↦ res (Stacks.AlgebraicGeometry.Space.sval E) (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.stageToLim B S hS D hc hD hAffine (W k) s₂) (e k a))
    (fun k ↦ (he k).restrict (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.stageToLim B S hS D hc hD hAffine (W k) s₂))
    (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.coversTop_stageLimChart B S hS D hc hD hAffine hW s₂)
    (P := fun k l ↦ Stacks.AlgebraicGeometry.Space.laterStageChart B S hS D hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS
        (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l)) s₂)
    (p₁ := fun k l ↦ (Stacks.AlgebraicGeometry.Space.sbs B S hS D hD hAffine s₂).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodFst B S hS
        (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l))) (p₂ := fun k l ↦ (Stacks.AlgebraicGeometry.Space.sbs B S hS D hD
        hAffine s₂).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodSnd B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W
        l)))
    (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.stage_lift_limit B S hS D hc hD hAffine W s₂)
    (fun k l a b ↦ ?_)
    (Stacks.AlgebraicGeometry.Space.stage_lift B S hS D hD hAffine W s₂)
  have H := Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.stageGlueModule_hcoord B S hS D hc hD hAffine W d x E he hx hU hC k l a b
  convert H using 3

omit [Fintype K] in
include hZ hQc hQs in
/-- A module with frames on the base changes of finitely many charts descends to a stage. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.exists_stage_model_of_frames [Finite K]
    (hWqc : ∀ k, Stacks.AlgebraicGeometry.Space.IsQuasiCompactSpace B S hS (yoneda.obj (W k).obj.left))
    (hWqs : ∀ k, Stacks.AlgebraicGeometry.Space.IsAbsolutelyQuasiSeparated B S hS hZ (yoneda.obj (W k).obj.left))
    (hW : Stacks.AlgebraicGeometry.Space.PointsCover W)
    (E : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limitAlgebraicSpace B S hS D hc hD hAffine).obj
      (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limitAlgebraicSpace B S hS D hc hD hAffine).property)
    {n : K → ℕ}
    {e : ∀ k, Fin (n k) → (Stacks.AlgebraicGeometry.Space.sval E).obj (op (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limChart B S hS D hc hD hAffine (W k)))}
    (he : ∀ k, IsFrame (Stacks.AlgebraicGeometry.Space.sval E) (e k)) :
    ∃ (s : Over j) (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD s.left).obj
        (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD s.left).property),
      (∀ k, ∃ e' : Fin (n k) → (Stacks.AlgebraicGeometry.Space.sval M).obj (op (Stacks.AlgebraicGeometry.Space.laterStageChart B S hS D hD hAffine (W k) s)),
        IsFrame (Stacks.AlgebraicGeometry.Space.sval M) e') ∧
      Nonempty (E ≅ (Stacks.AlgebraicGeometry.Space.modulePullback B S hS
        (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limitProjection B S hS D hc hD hAffine s.left)).obj M) := by
  classical
  have := Fintype.ofFinite K
  have hPqc : ∀ k l, Stacks.AlgebraicGeometry.Space.IsQuasiCompactSpace B S hS
      (yoneda.obj (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W
          l)).obj.left) := fun k l ↦
    Stacks.AlgebraicGeometry.Space.isQuasiCompactSpace_prodObj hZ (hD j) (hQs j) (hWqc k) (hWqc l)
  have hPqs : ∀ k l, Stacks.AlgebraicGeometry.Space.IsAbsolutelyQuasiSeparated B S hS hZ
      (yoneda.obj (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W
          l)).obj.left) := fun k l ↦
    Stacks.AlgebraicGeometry.Space.isAbsolutelyQuasiSeparated_prodObj hZ (hD j) (hWqs k) (hWqs l)
  obtain ⟨s₁, x, hx⟩ := Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.exists_common_stage_matrix B S hS hZ D hc hD hAffine hQc hQs n
    (fun k l ↦ Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W
        l)) hPqc hPqs (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limMatrix B S hS D hc hD hAffine W E he)
  obtain ⟨sᵤ, dᵤ, hdᵤ⟩ := Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.exists_common_stage_eq_family B S hS hZ D hc hD hAffine hQc
    hQs (fun k ↦ Fin (n k) × Fin (n k)) W hWqc hWqs
    (fun k c ↦ Stacks.AlgebraicGeometry.Space.gpb ((Stacks.AlgebraicGeometry.Space.sbs B S hS D hD hAffine s₁).map (Stacks.AlgebraicGeometry.Space.stageChartDiagonal B S hS D hD W k)).hom.left
      (x k k c.1 c.2))
    (fun k c ↦ if c.1 = c.2 then 1 else 0) (fun k c ↦ by
      refine (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.gpb_limToStage_map_eq B S hS D hc hD hAffine _ s₁ _ _ (hx k k c.1 c.2)).trans
        ((Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limMatrix_diag B S hS D hc hD hAffine W E he k c.1 c.2).trans ?_)
      split_ifs <;> simp)
  obtain ⟨s_c, d_c, hd_c⟩ := Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.exists_common_stage_eq_triple B S hS hZ D hc hD hAffine
    hQc hQs (fun k _ m ↦ Fin (n k) × Fin (n m)) (fun k l m ↦ Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS
        (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS
        (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W l) (W m)))
    (fun k l m ↦ Stacks.AlgebraicGeometry.Space.isQuasiCompactSpace_prodObj hZ (hD j) (hQs j) (hWqc _) (hPqc _ _))
    (fun k l m ↦ Stacks.AlgebraicGeometry.Space.isAbsolutelyQuasiSeparated_prodObj hZ (hD j) (hWqs _) (hPqs _ _))
    (fun k l m c ↦ ∑ z,
      Stacks.AlgebraicGeometry.Space.gpb ((Stacks.AlgebraicGeometry.Space.sbs B S hS D hD hAffine s₁).map (Stacks.AlgebraicGeometry.Space.tripPair₁₂ B S hS D hD W k l m)).hom.left
        (x k l c.1 z) *
      Stacks.AlgebraicGeometry.Space.gpb ((Stacks.AlgebraicGeometry.Space.sbs B S hS D hD hAffine s₁).map
        (Stacks.AlgebraicGeometry.Space.SmallEtale.prodSnd B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj
            B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W l) (W m)))).hom.left
        (x l m z c.2))
    (fun k l m c ↦
      Stacks.AlgebraicGeometry.Space.gpb ((Stacks.AlgebraicGeometry.Space.sbs B S hS D hD hAffine s₁).map (Stacks.AlgebraicGeometry.Space.tripPair₁₃ B S hS D hD W k l m)).hom.left
        (x k m c.1 c.2)) (fun k l m c ↦ by
      refine (map_sum _ _ _).trans ?_
      refine Eq.trans ?_ ((Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.limMatrix_cocycle B S hS D hc hD hAffine W E he
        k l m c.1 c.2).trans ?_)
      · refine Finset.sum_congr rfl (fun z _ ↦ ?_)
        exact (map_mul _ _ _).trans (congrArg₂ (· * ·)
          (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.gpb_limToStage_map_eq B S hS D hc hD hAffine _ s₁ _ _ (hx _ _ _ _))
          (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.gpb_limToStage_map_eq B S hS D hc hD hAffine _ s₁ _ _ (hx _ _ _ _)))
      · exact (Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.gpb_limToStage_map_eq B S hS D hc hD hAffine _ s₁ _ _ (hx _ _ _ _)).symm)
  obtain ⟨s₂, d, e₁, e₂, hdu, hdc⟩ : ∃ (s₂ : Over j) (d : s₂ ⟶ s₁) (e₁ : s₂ ⟶ sᵤ) (e₂ : s₂ ⟶ s_c),
      e₁ ≫ dᵤ = d ∧ e₂ ≫ d_c = d := by
    obtain ⟨c⟩ := IsCofiltered.cone_nonempty (cospan dᵤ d_c)
    exact ⟨c.pt, c.π.app WalkingCospan.one, c.π.app WalkingCospan.left,
      c.π.app WalkingCospan.right, c.w WalkingCospan.Hom.inl, c.w WalkingCospan.Hom.inr⟩
  have hunit : ∀ k (a b : Fin (n k)), Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.stageToStage B S hS D hD hAffine (W k) d)
      (Stacks.AlgebraicGeometry.Space.gpb ((Stacks.AlgebraicGeometry.Space.sbs B S hS D hD hAffine s₁).map (Stacks.AlgebraicGeometry.Space.stageChartDiagonal B S hS D hD W k)).hom.left
        (x k k a b)) =
      Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.stageToStage B S hS D hD hAffine (W k) d) (if a = b then 1 else 0) := fun k a b ↦
    Stacks.AlgebraicGeometry.Space.gpb_stageToStage_eq_of_comp B S hS D hD hAffine (W k) dᵤ e₁ hdu (hdᵤ k (a, b))
  have hcoc : ∀ k l m (a : Fin (n k)) (b : Fin (n m)),
      Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.stageToStage B S hS D hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS
          D hD j).obj (W k) (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W l)
          (W m))) d) (∑ z,
        Stacks.AlgebraicGeometry.Space.gpb ((Stacks.AlgebraicGeometry.Space.sbs B S hS D hD hAffine s₁).map (Stacks.AlgebraicGeometry.Space.tripPair₁₂ B S hS D hD W k l m)).hom.left
          (x k l a z) *
        Stacks.AlgebraicGeometry.Space.gpb ((Stacks.AlgebraicGeometry.Space.sbs B S hS D hD hAffine s₁).map
          (Stacks.AlgebraicGeometry.Space.SmallEtale.prodSnd B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k)
              (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W l) (W
              m)))).hom.left (x l m z b)) =
      Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.stageToStage B S hS D hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS
          D hD j).obj (W k) (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W l)
          (W m))) d)
        (Stacks.AlgebraicGeometry.Space.gpb ((Stacks.AlgebraicGeometry.Space.sbs B S hS D hD hAffine s₁).map (Stacks.AlgebraicGeometry.Space.tripPair₁₃ B S hS D hD W k l m)).hom.left
          (x k m a b)) := fun k l m a b ↦
    Stacks.AlgebraicGeometry.Space.gpb_stageToStage_eq_of_comp B S hS D hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS
      (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS
      (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W l) (W m))) d_c e₂ hdc (hd_c k l m (a, b))
  have hU := Stacks.AlgebraicGeometry.Space.stageGlueData_unit B S hS D hD hAffine W d x hunit
  have hC := Stacks.AlgebraicGeometry.Space.stageGlueData_cocycle B S hS D hD hAffine W d x hcoc
  exact ⟨s₂, Stacks.AlgebraicGeometry.Space.stageGlueModule B S hS D hD hAffine hU hC,
    fun k ↦ ⟨_, Stacks.AlgebraicGeometry.Space.isFrame_stageGlueModule B S hS D hD hAffine hU hC k⟩,
    Stacks.AlgebraicGeometry.Space.IsCutoffBoundedSystem.nonempty_iso_stageGlueModule B S hS D hc hD hAffine W d x hW E he hx hU hC⟩

end Descent

end AlgebraicGeometry.Space.IsCutoffBoundedSystem

end
