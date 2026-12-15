module

public import StacksFrontier.AlgebraicGeometry.Spaces.Limits.FiniteLocallyFreeDescentUnderConvention.BaseChangeToLimit
import all StacksFrontier.AlgebraicGeometry.Spaces.Limits.FiniteLocallyFreeDescentUnderConvention.BaseChangeToLimit

/-!
# Descent of frames along the limit of a system of algebraic spaces

Regular functions and equations between them on finitely many base changes to the limit come from
a stage; the transition matrices of a module with frames on the base changes of finitely many
charts descend to a later stage, and the glued module there pulls back to the given module.
-/

/-! ## Descent of the frames and their transition matrices -/

noncomputable section

open CategoryTheory Opposite Limits Cardinal Stacks.SheafOfModules.ChartFrames

universe u

namespace AlgebraicGeometry.Space

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (hZ : B.Contains (⊤_ Scheme.{u}))

variable {I : Type u} [Category.{u} I] [IsCofiltered I]
  (D : I ⥤ (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
  (hconv : Stacks.AlgebraicGeometry.Space.SiteContainsBaseChangeLimits B S hS D)
  (hQcL : ∀ i, Stacks.AlgebraicGeometry.Space.IsQuasiCompactSpace B S hS (D.obj i))
  (hD : ∀ i, Stacks.AlgebraicGeometry.IsAlgebraicSpace B S hS (D.obj i))
  (hAffine : ∀ {i j : I} (f : i ⟶ j), Stacks.AlgebraicGeometry.Space.IsAffineHom B S hS (D.map f))
  (hQc : ∀ i, Stacks.AlgebraicGeometry.Space.IsQuasiCompactSpace B S hS (D.obj i))
  (hQs : ∀ i, Stacks.AlgebraicGeometry.Space.IsAbsolutelyQuasiSeparated B S hS hZ (D.obj i))
  {j : I}

include hconv hQcL hQc hQs in
/-- A finite family of regular functions on base changes to the limit comes from one stage. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.Conv.exists_common_stage {ι : Type} [Finite ι] (T : ι → Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (D.obj
    j))
    (hTqc : ∀ i, Stacks.AlgebraicGeometry.Space.IsQuasiCompactSpace B S hS (yoneda.obj (T i).obj.left))
    (hTqs : ∀ i, Stacks.AlgebraicGeometry.Space.IsAbsolutelyQuasiSeparated B S hS hZ (yoneda.obj (T i).obj.left))
    (y : ∀ i, Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj
      (Stacks.AlgebraicGeometry.Space.Conv.limChart B S hS D hconv hQcL hD hAffine (T i)).obj.left, ⊤)) :
    ∃ (s : Over j) (x : ∀ i, Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj
        (Stacks.AlgebraicGeometry.Space.laterStageChart B S hS D hD hAffine (T i) s).obj.left, ⊤)),
      ∀ i, Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.Conv.limToStage B S hS D hconv hQcL hD hAffine (T i) s) (x i) = y i := by
  have := Fintype.ofFinite ι
  choose s₀ x₀ hx₀ using fun i => Stacks.AlgebraicGeometry.Space.Conv.exists_gpb_limToStage_eq B S hS D hconv hQcL hD hAffine
    (T i) hZ hQc hQs (hTqc i) (hTqs i) (y i)
  obtain ⟨c⟩ := IsCofiltered.cone_nonempty (Discrete.functor s₀)
  refine ⟨c.pt, fun i => Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.stageToStage B S hS D hD hAffine (T i) (c.π.app ⟨i⟩)) (x₀ i),
    fun i => ?_⟩
  rw [← Stacks.AlgebraicGeometry.Space.gpb_comp, Stacks.AlgebraicGeometry.Space.Conv.limToStage_stageToStage]
  exact hx₀ i

include hconv hQcL hQc hQs in
/-- A finite family of equations between regular functions on base changes to a stage, holding
on the base changes to the limit, holds at a later stage. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.Conv.exists_common_stage_eq {ι : Type} [Finite ι]
    (T : ι → Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (D.obj j))
    (hTqc : ∀ i, Stacks.AlgebraicGeometry.Space.IsQuasiCompactSpace B S hS (yoneda.obj (T i).obj.left))
    (hTqs : ∀ i, Stacks.AlgebraicGeometry.Space.IsAbsolutelyQuasiSeparated B S hS hZ (yoneda.obj (T i).obj.left)) {s : Over j}
    (x₁ x₂ : ∀ i, Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj
      (Stacks.AlgebraicGeometry.Space.laterStageChart B S hS D hD hAffine (T i) s).obj.left, ⊤))
    (h : ∀ i, Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.Conv.limToStage B S hS D hconv hQcL hD hAffine (T i) s) (x₁ i) =
      Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.Conv.limToStage B S hS D hconv hQcL hD hAffine (T i) s) (x₂ i)) :
    ∃ (s' : Over j) (d : s' ⟶ s), ∀ i,
      Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.stageToStage B S hS D hD hAffine (T i) d) (x₁ i) =
        Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.stageToStage B S hS D hD hAffine (T i) d) (x₂ i) := by
  classical
  have := Fintype.ofFinite ι
  choose s₀ d₀ hd₀ using fun i => Stacks.AlgebraicGeometry.Space.Conv.exists_gpb_stageToStage_eq B S hS D hconv hQcL hD hAffine
    (T i) hZ hQc hQs (hTqc i) (hTqs i) (x₁ i) (x₂ i) (h i)
  obtain ⟨c⟩ := IsCofiltered.cone_nonempty (WidePullbackShape.wideCospan s s₀ d₀)
  refine ⟨c.pt, c.π.app none, fun i => ?_⟩
  have hw : c.π.app (some i) ≫ d₀ i = c.π.app none := c.w (WidePullbackShape.Hom.term i)
  rw [← hw, Stacks.AlgebraicGeometry.Space.stageToStage_comp, Stacks.AlgebraicGeometry.Space.gpb_comp, Stacks.AlgebraicGeometry.Space.gpb_comp, hd₀]

include hconv hQcL hQc hQs in
/-- A finite family of matrices of regular functions on base changes to the limit comes from one
stage. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.Conv.exists_common_stage_matrix {K : Type} [Finite K] (n : K → ℕ)
    (T : K → K → Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (D.obj j))
    (hTqc : ∀ k l, Stacks.AlgebraicGeometry.Space.IsQuasiCompactSpace B S hS (yoneda.obj (T k l).obj.left))
    (hTqs : ∀ k l, Stacks.AlgebraicGeometry.Space.IsAbsolutelyQuasiSeparated B S hS hZ (yoneda.obj (T k l).obj.left))
    (y : ∀ k l, Fin (n k) → Fin (n l) → Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj
      (Stacks.AlgebraicGeometry.Space.Conv.limChart B S hS D hconv hQcL hD hAffine (T k l)).obj.left, ⊤)) :
    ∃ (s : Over j) (x : ∀ k l, Fin (n k) → Fin (n l) → Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj
        (Stacks.AlgebraicGeometry.Space.laterStageChart B S hS D hD hAffine (T k l) s).obj.left, ⊤)),
      ∀ k l a b, Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.Conv.limToStage B S hS D hconv hQcL hD hAffine (T k l) s) (x k l a b) =
        y k l a b := by
  obtain ⟨s, x, hx⟩ := Stacks.AlgebraicGeometry.Space.Conv.exists_common_stage B S hS hZ D hconv hQcL hD hAffine hQc hQs
    (ι := Σ p : K × K, Fin (n p.1) × Fin (n p.2)) (fun i => T i.1.1 i.1.2)
    (fun i => hTqc _ _) (fun i => hTqs _ _) (fun i => y i.1.1 i.1.2 i.2.1 i.2.2)
  exact ⟨s, fun k l a b => x ⟨(k, l), (a, b)⟩, fun k l a b => hx ⟨(k, l), (a, b)⟩⟩

include hconv hQcL hQc hQs in
/-- A finite family of equations between regular functions on base changes to a stage, indexed
over a finite family of charts, holding on the base changes to the limit, holds at a later
stage. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.Conv.exists_common_stage_eq_family {ι : Type} [Finite ι] (κ : ι → Type)
    [∀ i, Finite (κ i)] (T : ι → Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (D.obj j))
    (hTqc : ∀ i, Stacks.AlgebraicGeometry.Space.IsQuasiCompactSpace B S hS (yoneda.obj (T i).obj.left))
    (hTqs : ∀ i, Stacks.AlgebraicGeometry.Space.IsAbsolutelyQuasiSeparated B S hS hZ (yoneda.obj (T i).obj.left)) {s : Over j}
    (x₁ x₂ : ∀ i, κ i → Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj
      (Stacks.AlgebraicGeometry.Space.laterStageChart B S hS D hD hAffine (T i) s).obj.left, ⊤))
    (h : ∀ i c, Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.Conv.limToStage B S hS D hconv hQcL hD hAffine (T i) s) (x₁ i c) =
      Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.Conv.limToStage B S hS D hconv hQcL hD hAffine (T i) s) (x₂ i c)) :
    ∃ (s' : Over j) (d : s' ⟶ s), ∀ i c,
      Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.stageToStage B S hS D hD hAffine (T i) d) (x₁ i c) =
        Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.stageToStage B S hS D hD hAffine (T i) d) (x₂ i c) := by
  obtain ⟨s', d, hd⟩ := Stacks.AlgebraicGeometry.Space.Conv.exists_common_stage_eq B S hS hZ D hconv hQcL hD hAffine hQc hQs
    (ι := Σ i, κ i) (fun p => T p.1) (fun p => hTqc _) (fun p => hTqs _)
    (fun p => x₁ p.1 p.2) (fun p => x₂ p.1 p.2) (fun p => h p.1 p.2)
  exact ⟨s', d, fun i c => hd ⟨i, c⟩⟩

include hconv hQcL hQc hQs in
/-- `AlgebraicGeometry.Space.exists_common_stage_eq_family` for a family of charts indexed by
triples. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.Conv.exists_common_stage_eq_triple {K : Type} [Finite K]
    (κ : K → K → K → Type) [∀ k l m, Finite (κ k l m)]
    (T : K → K → K → Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (D.obj j))
    (hTqc : ∀ k l m, Stacks.AlgebraicGeometry.Space.IsQuasiCompactSpace B S hS (yoneda.obj (T k l m).obj.left))
    (hTqs : ∀ k l m, Stacks.AlgebraicGeometry.Space.IsAbsolutelyQuasiSeparated B S hS hZ (yoneda.obj (T k l m).obj.left))
    {s : Over j} (x₁ x₂ : ∀ k l m, κ k l m → Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj
      (Stacks.AlgebraicGeometry.Space.laterStageChart B S hS D hD hAffine (T k l m) s).obj.left, ⊤))
    (h : ∀ k l m c, Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.Conv.limToStage B S hS D hconv hQcL hD hAffine (T k l m) s) (x₁ k l m c) =
      Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.Conv.limToStage B S hS D hconv hQcL hD hAffine (T k l m) s) (x₂ k l m c)) :
    ∃ (s' : Over j) (d : s' ⟶ s), ∀ k l m c,
      Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.stageToStage B S hS D hD hAffine (T k l m) d) (x₁ k l m c) =
        Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.stageToStage B S hS D hD hAffine (T k l m) d) (x₂ k l m c) := by
  obtain ⟨s', d, hd⟩ := Stacks.AlgebraicGeometry.Space.Conv.exists_common_stage_eq_family B S hS hZ D hconv hQcL hD hAffine hQc
    hQs (fun p : K × K × K => κ p.1 p.2.1 p.2.2) (fun p => T p.1 p.2.1 p.2.2)
    (fun p => hTqc _ _ _) (fun p => hTqs _ _ _) (fun p => x₁ p.1 p.2.1 p.2.2)
    (fun p => x₂ p.1 p.2.1 p.2.2) (fun p => h p.1 p.2.1 p.2.2)
  exact ⟨s', d, fun k l m c => hd (k, l, m) c⟩

/-! ### The transition matrices of a module with frames on the base changes -/

section LimitMatrices

variable {K : Type} (W : K → Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj)
  (E : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (Stacks.AlgebraicGeometry.Space.convLimitSpace B S hS D hconv hQcL hD hAffine).obj
    (Stacks.AlgebraicGeometry.Space.convLimitSpace B S hS D hconv hQcL hD hAffine).property)
  {n : K → ℕ} {e : ∀ k, Fin (n k) → (Stacks.AlgebraicGeometry.Space.sval E).obj (op (Stacks.AlgebraicGeometry.Space.Conv.limChart B S hS D hconv hQcL hD hAffine
      (W k)))}
  (he : ∀ k, IsFrame (Stacks.AlgebraicGeometry.Space.sval E) (e k))

/-- Base change to the limit. -/
private abbrev _root_.Stacks.AlgebraicGeometry.Space.Conv.sbl :=
  Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.convLimitProjection B S hS D hconv hQcL hD hAffine j)
    (Stacks.AlgebraicGeometry.Space.Conv.rep_limitProjection B S hS D hconv hQcL hD hAffine j)

/-- The transition matrices of the frames of `E`, on the base changes of the products. -/
private def _root_.Stacks.AlgebraicGeometry.Space.Conv.limMatrix (k l : K) (a : Fin (n k)) (b : Fin (n l)) :
    Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj
      (Stacks.AlgebraicGeometry.Space.Conv.limChart B S hS D hconv hQcL hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace
          B S hS D hD j).obj (W k) (W l))).obj.left, ⊤) :=
  Stacks.SheafOfModules.ChartFrames.trans he ((Stacks.AlgebraicGeometry.Space.Conv.sbl B S hS D hconv hQcL hD hAffine).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodFst B S hS
      (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l)))
    ((Stacks.AlgebraicGeometry.Space.Conv.sbl B S hS D hconv hQcL hD hAffine).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodSnd B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace
        B S hS D hD j).obj (W k) (W l))) a b

private theorem _root_.Stacks.AlgebraicGeometry.Space.Conv.gpb_trans {T T' : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (Stacks.AlgebraicGeometry.Space.convLimitSpace B S hS D hconv hQcL hD
    hAffine).obj}
    (g : T' ⟶ T) {k l : K}
    (α : T ⟶ Stacks.AlgebraicGeometry.Space.Conv.limChart B S hS D hconv hQcL hD hAffine (W k))
    (β : T ⟶ Stacks.AlgebraicGeometry.Space.Conv.limChart B S hS D hconv hQcL hD hAffine (W l)) (a : Fin (n k)) (b : Fin (n l)) :
    Stacks.AlgebraicGeometry.Space.gpb g.hom.left (Stacks.SheafOfModules.ChartFrames.trans he α β a b) = Stacks.SheafOfModules.ChartFrames.trans he (g ≫ α) (g ≫ β) a b :=
  trans_res he g α β a b

/-- Restricting a transition matrix to a chart over the product of two charts. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.Conv.gpb_map_limMatrix {T : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD
    j).obj} {k l : K} (f : T ⟶ Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj
      (W k) (W l)) (a : Fin (n k)) (b : Fin (n l)) :
    Stacks.AlgebraicGeometry.Space.gpb ((Stacks.AlgebraicGeometry.Space.Conv.sbl B S hS D hconv hQcL hD hAffine).map f).hom.left
        (Stacks.AlgebraicGeometry.Space.Conv.limMatrix B S hS D hconv hQcL hD hAffine W E he k l a b) =
      Stacks.SheafOfModules.ChartFrames.trans he ((Stacks.AlgebraicGeometry.Space.Conv.sbl B S hS D hconv hQcL hD hAffine).map (f ≫ Stacks.AlgebraicGeometry.Space.SmallEtale.prodFst B S hS
          (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l)))
        ((Stacks.AlgebraicGeometry.Space.Conv.sbl B S hS D hconv hQcL hD hAffine).map (f ≫ Stacks.AlgebraicGeometry.Space.SmallEtale.prodSnd B S hS
          (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l))) a b := by
  rw [Stacks.AlgebraicGeometry.Space.Conv.limMatrix, Stacks.AlgebraicGeometry.Space.Conv.gpb_trans, Functor.map_comp, Functor.map_comp]

private theorem _root_.Stacks.AlgebraicGeometry.Space.Conv.limMatrix_diag (k : K) (a b : Fin (n k)) :
    Stacks.AlgebraicGeometry.Space.gpb ((Stacks.AlgebraicGeometry.Space.Conv.sbl B S hS D hconv hQcL hD hAffine).map (Stacks.AlgebraicGeometry.Space.stageChartDiagonal B S hS D hD W
        k)).hom.left
        (Stacks.AlgebraicGeometry.Space.Conv.limMatrix B S hS D hconv hQcL hD hAffine W E he k k a b) =
      if a = b then 1 else 0 := by
  rw [Stacks.AlgebraicGeometry.Space.Conv.gpb_map_limMatrix, Stacks.AlgebraicGeometry.Space.stageChartDiagonal_fst, Stacks.AlgebraicGeometry.Space.stageChartDiagonal_snd,
    CategoryTheory.Functor.map_id]
  exact trans_self he _ a b

private theorem _root_.Stacks.AlgebraicGeometry.Space.Conv.limMatrix_cocycle (k l m : K) (a : Fin (n k)) (b : Fin (n m)) :
    ∑ x, Stacks.AlgebraicGeometry.Space.gpb ((Stacks.AlgebraicGeometry.Space.Conv.sbl B S hS D hconv hQcL hD hAffine).map (Stacks.AlgebraicGeometry.Space.tripPair₁₂ B S hS D hD W k l
        m)).hom.left
        (Stacks.AlgebraicGeometry.Space.Conv.limMatrix B S hS D hconv hQcL hD hAffine W E he k l a x) *
      Stacks.AlgebraicGeometry.Space.gpb ((Stacks.AlgebraicGeometry.Space.Conv.sbl B S hS D hconv hQcL hD hAffine).map
        (Stacks.AlgebraicGeometry.Space.SmallEtale.prodSnd B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj
            B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W l) (W m)))).hom.left
        (Stacks.AlgebraicGeometry.Space.Conv.limMatrix B S hS D hconv hQcL hD hAffine W E he l m x b) =
    Stacks.AlgebraicGeometry.Space.gpb ((Stacks.AlgebraicGeometry.Space.Conv.sbl B S hS D hconv hQcL hD hAffine).map (Stacks.AlgebraicGeometry.Space.tripPair₁₃ B S hS D hD W k l m)).hom.left
        (Stacks.AlgebraicGeometry.Space.Conv.limMatrix B S hS D hconv hQcL hD hAffine W E he k m a b) := by
  simp only [Stacks.AlgebraicGeometry.Space.Conv.gpb_map_limMatrix, Stacks.AlgebraicGeometry.Space.tripPair₁₂_fst, Stacks.AlgebraicGeometry.Space.tripPair₁₂_snd, Stacks.AlgebraicGeometry.Space.tripPair₁₃_fst,
    Stacks.AlgebraicGeometry.Space.tripPair₁₃_snd, Functor.map_comp]
  exact trans_comp he _ _ _ a b

end LimitMatrices

/-! ### Moving functions along base changes of chart morphisms -/

section Moving

variable {T T' : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj} (h : T ⟶ T')

private theorem _root_.Stacks.AlgebraicGeometry.Space.Conv.gpb_limToStage_map (s : Over j)
    (y : Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj (Stacks.AlgebraicGeometry.Space.laterStageChart B S hS D hD hAffine T' s).obj.left,
        ⊤)) :
    Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.Conv.limToStage B S hS D hconv hQcL hD hAffine T s)
        (Stacks.AlgebraicGeometry.Space.gpb ((Stacks.AlgebraicGeometry.Space.sbs B S hS D hD hAffine s).map h).hom.left y) =
      Stacks.AlgebraicGeometry.Space.gpb ((Stacks.AlgebraicGeometry.Space.Conv.sbl B S hS D hconv hQcL hD hAffine).map h).hom.left
        (Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.Conv.limToStage B S hS D hconv hQcL hD hAffine T' s) y) :=
  (Stacks.AlgebraicGeometry.Space.gpb_comp _ _ y).symm.trans ((congrArg (fun g => Stacks.AlgebraicGeometry.Space.gpb g y)
    (Stacks.AlgebraicGeometry.Space.Conv.limToStage_naturality B S hS D hconv hQcL hD hAffine h s).symm).trans (Stacks.AlgebraicGeometry.Space.gpb_comp _ _ y))

end Moving

/-! ### The glueing data at a stage -/

private theorem _root_.Stacks.AlgebraicGeometry.Space.Conv.stageToLim_naturality_sbs {T T' : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S
    hS D hD j).obj}
    (h : T ⟶ T') (s : Over j) :
    (Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.convLimitProjection B S hS D hconv hQcL hD hAffine s.left)
        (Stacks.AlgebraicGeometry.Space.Conv.rep_limitProjection B S hS D hconv hQcL hD hAffine s.left)).map
        ((Stacks.AlgebraicGeometry.Space.sbs B S hS D hD hAffine s).map h) ≫ Stacks.AlgebraicGeometry.Space.Conv.stageToLim B S hS D hconv hQcL hD hAffine T' s =
      Stacks.AlgebraicGeometry.Space.Conv.stageToLim B S hS D hconv hQcL hD hAffine T s ≫
        (Stacks.AlgebraicGeometry.Space.Conv.sbl B S hS D hconv hQcL hD hAffine).map h :=
  Stacks.AlgebraicGeometry.Space.Conv.stageToLim_naturality B S hS D hconv hQcL hD hAffine h s

/-! ### The coordinates of the frames of `E` on the base changes of a later stage -/

section Comparison

variable {K : Type} (W : K → Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj)
  (E : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (Stacks.AlgebraicGeometry.Space.convLimitSpace B S hS D hconv hQcL hD hAffine).obj
    (Stacks.AlgebraicGeometry.Space.convLimitSpace B S hS D hconv hQcL hD hAffine).property)
  {n : K → ℕ}
  {e : ∀ k, Fin (n k) → (Stacks.AlgebraicGeometry.Space.sval E).obj (op (Stacks.AlgebraicGeometry.Space.Conv.limChart B S hS D hconv hQcL hD hAffine (W k)))}
  (he : ∀ k, IsFrame (Stacks.AlgebraicGeometry.Space.sval E) (e k))

private theorem _root_.Stacks.AlgebraicGeometry.Space.Conv.gpb_sbcProj_stageToStage_eq_trans {s₁ s₂ : Over j} (d : s₂ ⟶ s₁) (k l : K)
    (a : Fin (n k)) (b : Fin (n l))
    (x : Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj (Stacks.AlgebraicGeometry.Space.laterStageChart B S hS D hD hAffine
        (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l))
        s₁).obj.left, ⊤))
    (hx : Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.Conv.limToStage B S hS D hconv hQcL hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS
        (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l)) s₁) x =
      Stacks.AlgebraicGeometry.Space.Conv.limMatrix B S hS D hconv hQcL hD hAffine W E he k l a b) :
    Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.sbcProj (Stacks.AlgebraicGeometry.Space.convLimitProjection B S hS D hconv hQcL hD hAffine s₂.left)
        (Stacks.AlgebraicGeometry.Space.Conv.rep_limitProjection
        B S hS D hconv hQcL hD hAffine s₂.left) (Stacks.AlgebraicGeometry.Space.laterStageChart B S hS D hD hAffine
        (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l)) s₂))
        (Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.stageToStage B S hS D hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S
            hS D hD j).obj (W k) (W l)) d) x) =
      Stacks.SheafOfModules.ChartFrames.trans he ((Stacks.AlgebraicGeometry.Space.Conv.stageToLim B S hS D hconv hQcL hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS
          (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l)) s₂) ≫ ((Stacks.AlgebraicGeometry.Space.Conv.sbl B S hS D hconv hQcL
          hD hAffine).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodFst B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k)
          (W l)))) ((Stacks.AlgebraicGeometry.Space.Conv.stageToLim B S hS D hconv hQcL hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS
          (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l)) s₂) ≫ ((Stacks.AlgebraicGeometry.Space.Conv.sbl B S hS D hconv hQcL
          hD hAffine).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodSnd B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k)
          (W l)))) a b := by
  have e5 : (Stacks.AlgebraicGeometry.Space.Conv.stageToLim B S hS D hconv hQcL hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS
      (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l))
      s₂).hom.left ≫ Stacks.AlgebraicGeometry.Space.Conv.limToStage B S hS D hconv hQcL hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS
      (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l)) s₁ =
      Stacks.AlgebraicGeometry.Space.sbcProj (Stacks.AlgebraicGeometry.Space.convLimitProjection B S hS D hconv hQcL hD hAffine s₂.left)
          (Stacks.AlgebraicGeometry.Space.Conv.rep_limitProjection B
          S hS D hconv hQcL hD hAffine s₂.left) (Stacks.AlgebraicGeometry.Space.laterStageChart B S hS D hD hAffine
          (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l)) s₂) ≫
        Stacks.AlgebraicGeometry.Space.stageToStage B S hS D hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D
            hD j).obj (W k) (W l)) d :=
    (congrArg (_ ≫ ·) (Stacks.AlgebraicGeometry.Space.Conv.limToStage_stageToStage B S hS D hconv hQcL hD hAffine
        (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l))
            d)).symm.trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        (Stacks.AlgebraicGeometry.Space.Conv.stageToLim_limToStage B S hS D hconv hQcL hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS
            (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l)) s₂)))
  refine (Stacks.AlgebraicGeometry.Space.gpb_comp _ _ x).symm.trans ?_
  refine (congrArg (fun t => Stacks.AlgebraicGeometry.Space.gpb t x) e5.symm).trans ?_
  refine (Stacks.AlgebraicGeometry.Space.gpb_comp _ _ x).trans ?_
  refine (congrArg (Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.Conv.stageToLim B S hS D hconv hQcL hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS
      (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l)) s₂).hom.left) hx).trans ?_
  exact Stacks.AlgebraicGeometry.Space.Conv.gpb_trans B S hS D hconv hQcL hD hAffine W E he (Stacks.AlgebraicGeometry.Space.Conv.stageToLim B S hS D hconv hQcL hD
      hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l))
      s₂) ((Stacks.AlgebraicGeometry.Space.Conv.sbl B S hS D hconv hQcL hD hAffine).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodFst B S hS
      (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l))) ((Stacks.AlgebraicGeometry.Space.Conv.sbl B S hS D hconv hQcL hD
      hAffine).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodSnd B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W
      l))) a b

private theorem _root_.Stacks.AlgebraicGeometry.Space.Conv.res_stageToLim_prodSnd {s₂ : Over j} (k l : K) (b : Fin (n l)) :
    res (Stacks.AlgebraicGeometry.Space.sval E) ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.convLimitProjection B S hS D hconv hQcL hD hAffine
        s₂.left) (Stacks.AlgebraicGeometry.Space.Conv.rep_limitProjection B S hS D hconv hQcL hD hAffine s₂.left)).map ((Stacks.AlgebraicGeometry.Space.sbs B S
        hS D hD hAffine s₂).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodSnd B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj
        (W k) (W l)))) (res (Stacks.AlgebraicGeometry.Space.sval E) (Stacks.AlgebraicGeometry.Space.Conv.stageToLim B S hS D hconv hQcL hD hAffine (W l) s₂) (e l
        b)) =
      res (Stacks.AlgebraicGeometry.Space.sval E) ((Stacks.AlgebraicGeometry.Space.Conv.stageToLim B S hS D hconv hQcL hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS
          (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l)) s₂) ≫
              (Stacks.AlgebraicGeometry.Space.Conv.sbl B S hS D hconv hQcL hD
          hAffine).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodSnd B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W
          l))) (e l b) :=
  (res_comp _ _ _ _).symm.trans (congrArg (fun t => res (Stacks.AlgebraicGeometry.Space.sval E) t (e l b))
    (Stacks.AlgebraicGeometry.Space.Conv.stageToLim_naturality_sbs B S hS D hconv hQcL hD hAffine (T := (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS
        (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l))) (Stacks.AlgebraicGeometry.Space.SmallEtale.prodSnd B S hS
        (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l)) s₂))

private theorem _root_.Stacks.AlgebraicGeometry.Space.Conv.trans_stageToLim_eq_coord_restrict {s₂ : Over j} (k l : K) (a : Fin (n k))
    (b : Fin (n l)) :
    Stacks.SheafOfModules.ChartFrames.trans he ((Stacks.AlgebraicGeometry.Space.Conv.stageToLim B S hS D hconv hQcL hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS
        (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l)) s₂) ≫ ((Stacks.AlgebraicGeometry.Space.Conv.sbl B S hS D hconv hQcL hD
        hAffine).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodFst B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W
        l)))) ((Stacks.AlgebraicGeometry.Space.Conv.stageToLim B S hS D hconv hQcL hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS
        (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l)) s₂) ≫ ((Stacks.AlgebraicGeometry.Space.Conv.sbl B S hS D hconv hQcL hD
        hAffine).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodSnd B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W
        l)))) a b =
      ((he k).restrict (Stacks.AlgebraicGeometry.Space.Conv.stageToLim B S hS D hconv hQcL hD hAffine (W k)
          s₂)).coord ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.convLimitProjection B S hS D hconv hQcL hD hAffine
          s₂.left) (Stacks.AlgebraicGeometry.Space.Conv.rep_limitProjection B S hS D hconv hQcL hD hAffine s₂.left)).map ((Stacks.AlgebraicGeometry.Space.sbs B S
          hS D hD hAffine s₂).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodFst B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj
          (W k) (W l))))
        (res (Stacks.AlgebraicGeometry.Space.sval E) ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.convLimitProjection B S hS D hconv hQcL hD hAffine
            s₂.left) (Stacks.AlgebraicGeometry.Space.Conv.rep_limitProjection B S hS D hconv hQcL hD hAffine s₂.left)).map ((Stacks.AlgebraicGeometry.Space.sbs B
            S hS D hD hAffine s₂).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodSnd B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD
            j).obj (W k) (W l))))
                (res (Stacks.AlgebraicGeometry.Space.sval E) (Stacks.AlgebraicGeometry.Space.Conv.stageToLim B S hS D hconv hQcL hD hAffine (W l)
            s₂) (e l b))) a := by
  refine Eq.trans ?_ (congrFun (IsFrame.coord_restrict (he k) (Stacks.AlgebraicGeometry.Space.Conv.stageToLim B S hS D hconv hQcL
      hD hAffine (W k) s₂)
    ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.convLimitProjection B S hS D hconv hQcL hD hAffine s₂.left)
        (Stacks.AlgebraicGeometry.Space.Conv.rep_limitProjection B S hS D hconv hQcL hD hAffine s₂.left)).map ((Stacks.AlgebraicGeometry.Space.sbs B S hS D hD
        hAffine s₂).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodFst B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W
        l))))
    (res (Stacks.AlgebraicGeometry.Space.sval E) ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.convLimitProjection B S hS D hconv hQcL hD hAffine
        s₂.left) (Stacks.AlgebraicGeometry.Space.Conv.rep_limitProjection B S hS D hconv hQcL hD hAffine s₂.left)).map ((Stacks.AlgebraicGeometry.Space.sbs B S
        hS D hD hAffine s₂).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodSnd B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj
        (W k) (W l)))) (res (Stacks.AlgebraicGeometry.Space.sval E) (Stacks.AlgebraicGeometry.Space.Conv.stageToLim B S hS D hconv hQcL hD hAffine (W l) s₂) (e l
        b)))) a).symm
  have e3 : (Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.convLimitProjection B S hS D hconv hQcL hD hAffine s₂.left)
      (Stacks.AlgebraicGeometry.Space.Conv.rep_limitProjection B S hS D hconv hQcL hD hAffine s₂.left)).map ((Stacks.AlgebraicGeometry.Space.sbs B S hS D hD
      hAffine s₂).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodFst B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W
      l))) ≫ (Stacks.AlgebraicGeometry.Space.Conv.stageToLim B S hS D hconv hQcL hD hAffine (W k) s₂) = (Stacks.AlgebraicGeometry.Space.Conv.stageToLim B S hS D
          hconv
      hQcL hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k)
      (W l)) s₂) ≫ (Stacks.AlgebraicGeometry.Space.Conv.sbl B S hS D hconv hQcL hD hAffine).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodFst B S hS
      (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l)) :=
    Stacks.AlgebraicGeometry.Space.Conv.stageToLim_naturality_sbs B S hS D hconv hQcL hD hAffine (T := (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS
        (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l))) (Stacks.AlgebraicGeometry.Space.SmallEtale.prodFst B S hS
        (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l)) s₂
  change (he k).coord _ _ a = (he k).coord _ _ a
  rw [Stacks.AlgebraicGeometry.Space.Conv.res_stageToLim_prodSnd B S hS D hconv hQcL hD hAffine W E k l b, e3]

/-- The coordinates of the frames of `E`, restricted to the base changes of a later stage, are the
pullbacks of descended transition matrices. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.Conv.coord_restrict_stageToLim {s₁ s₂ : Over j} (d : s₂ ⟶ s₁) (k l : K) (a : Fin (n
    k))
    (b : Fin (n l))
    (x : Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj (Stacks.AlgebraicGeometry.Space.laterStageChart B S hS D hD hAffine
        (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l))
        s₁).obj.left, ⊤))
    (hx : Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.Conv.limToStage B S hS D hconv hQcL hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS
        (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l)) s₁) x =
      Stacks.AlgebraicGeometry.Space.Conv.limMatrix B S hS D hconv hQcL hD hAffine W E he k l a b) :
    Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.sbcProj (Stacks.AlgebraicGeometry.Space.convLimitProjection B S hS D hconv hQcL hD hAffine s₂.left)
        (Stacks.AlgebraicGeometry.Space.Conv.rep_limitProjection
        B S hS D hconv hQcL hD hAffine s₂.left) (Stacks.AlgebraicGeometry.Space.laterStageChart B S hS D hD hAffine
        (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l)) s₂))
        (Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.stageToStage B S hS D hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S
            hS D hD j).obj (W k) (W l)) d) x) =
      ((he k).restrict (Stacks.AlgebraicGeometry.Space.Conv.stageToLim B S hS D hconv hQcL hD hAffine (W k)
          s₂)).coord ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.convLimitProjection B S hS D hconv hQcL hD hAffine
          s₂.left) (Stacks.AlgebraicGeometry.Space.Conv.rep_limitProjection B S hS D hconv hQcL hD hAffine s₂.left)).map ((Stacks.AlgebraicGeometry.Space.sbs B S
          hS D hD hAffine s₂).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodFst B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj
          (W k) (W l))))
        (res (Stacks.AlgebraicGeometry.Space.sval E) ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.convLimitProjection B S hS D hconv hQcL hD hAffine
            s₂.left) (Stacks.AlgebraicGeometry.Space.Conv.rep_limitProjection B S hS D hconv hQcL hD hAffine s₂.left)).map ((Stacks.AlgebraicGeometry.Space.sbs B
            S hS D hD hAffine s₂).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodSnd B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD
            j).obj (W k) (W l))))
                (res (Stacks.AlgebraicGeometry.Space.sval E) (Stacks.AlgebraicGeometry.Space.Conv.stageToLim B S hS D hconv hQcL hD hAffine (W l)
            s₂) (e l b))) a :=
  (Stacks.AlgebraicGeometry.Space.Conv.gpb_sbcProj_stageToStage_eq_trans B S hS D hconv hQcL hD hAffine W E he d k l a b x
      hx).trans
    (Stacks.AlgebraicGeometry.Space.Conv.trans_stageToLim_eq_coord_restrict B S hS D hconv hQcL hD hAffine W E he k l a b)

end Comparison

/-! ### The descent -/

section Descent

variable {K : Type} [Fintype K] [DecidableEq K]
  (W : K → Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj) {n : K → ℕ}

variable {s₁ s₂ : Over j} (d : s₂ ⟶ s₁) (x : ∀ k l, Fin (n k) → Fin (n l) →
    Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj (Stacks.AlgebraicGeometry.Space.laterStageChart B S hS D hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B
    S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l)) s₁).obj.left, ⊤))

variable {W d x}

omit [Fintype K] [DecidableEq K] in
variable (W) in
private theorem _root_.Stacks.AlgebraicGeometry.Space.Conv.stage_lift_limit (s₂ : Over j) (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS
      (Stacks.AlgebraicGeometry.Space.convLimitSpace B S hS D hconv hQcL hD hAffine).obj) (k l : K)
    (h : V ⟶ (Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.convLimitProjection B S hS D hconv hQcL hD hAffine s₂.left)
        (Stacks.AlgebraicGeometry.Space.Conv.rep_limitProjection B S hS D hconv hQcL hD hAffine s₂.left)).obj (Stacks.AlgebraicGeometry.Space.laterStageChart B S
        hS D hD hAffine (W k) s₂)) (h' : V ⟶ (Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.convLimitProjection B S hS D
        hconv hQcL hD hAffine s₂.left) (Stacks.AlgebraicGeometry.Space.Conv.rep_limitProjection B S hS D hconv hQcL hD hAffine
        s₂.left)).obj (Stacks.AlgebraicGeometry.Space.laterStageChart B S hS D hD hAffine (W l) s₂)) :
    ∃ t : V ⟶ (Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.convLimitProjection B S hS D hconv hQcL hD hAffine s₂.left)
        (Stacks.AlgebraicGeometry.Space.Conv.rep_limitProjection B S hS D hconv hQcL hD hAffine s₂.left)).obj (Stacks.AlgebraicGeometry.Space.laterStageChart B S
        hS D hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W
        l)) s₂),
      t ≫ (Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.convLimitProjection B S hS D hconv hQcL hD hAffine s₂.left)
          (Stacks.AlgebraicGeometry.Space.Conv.rep_limitProjection B S hS D hconv hQcL hD hAffine s₂.left)).map ((Stacks.AlgebraicGeometry.Space.sbs B S hS D hD
          hAffine s₂).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodFst B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k)
          (W l))) = h ∧ t ≫ (Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.convLimitProjection B S hS D hconv hQcL hD
          hAffine s₂.left) (Stacks.AlgebraicGeometry.Space.Conv.rep_limitProjection B S hS D hconv hQcL hD hAffine
          s₂.left)).map ((Stacks.AlgebraicGeometry.Space.sbs B S hS D hD hAffine s₂).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodSnd B S hS
          (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l))) = h' := by
  exact ⟨_, (BinaryFan.IsLimit.lift' (Stacks.AlgebraicGeometry.Space.isLimitSmallBaseChangeOfIsLimit
      (Stacks.AlgebraicGeometry.Space.convLimitProjection B S hS D hconv hQcL hD hAffine s₂.left) (Stacks.AlgebraicGeometry.Space.Conv.rep_limitProjection B S hS
          D
      hconv hQcL hD hAffine s₂.left)
    (Stacks.AlgebraicGeometry.Space.stageProdIsLimit B S hS D hD hAffine s₂ (W k) (W l))) h h').property⟩

omit [DecidableEq K] in
variable (W d x) in
private theorem _root_.Stacks.AlgebraicGeometry.Space.Conv.stageGlueModule_hcoord
    (E : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (Stacks.AlgebraicGeometry.Space.convLimitSpace B S hS D hconv hQcL hD hAffine).obj
      (Stacks.AlgebraicGeometry.Space.convLimitSpace B S hS D hconv hQcL hD hAffine).property)
    {e : ∀ k, Fin (n k) → (Stacks.AlgebraicGeometry.Space.sval E).obj (op (Stacks.AlgebraicGeometry.Space.Conv.limChart B S hS D hconv hQcL hD hAffine (W k)))}
    (he : ∀ k, IsFrame (Stacks.AlgebraicGeometry.Space.sval E) (e k))
    (hx : ∀ k l a b, Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.Conv.limToStage B S hS D hconv hQcL hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS
        (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l)) s₁) (x k l a b) =
      Stacks.AlgebraicGeometry.Space.Conv.limMatrix B S hS D hconv hQcL hD hAffine W E he k l a b)
    (hU : (Stacks.AlgebraicGeometry.Space.stageGlueData B S hS D hD hAffine W s₂ n (Stacks.AlgebraicGeometry.Space.descMatrix B S hS D hD hAffine W d
        x)).Unit) (hC : (Stacks.AlgebraicGeometry.Space.stageGlueData B S hS D hD hAffine W s₂ n (Stacks.AlgebraicGeometry.Space.descMatrix B S hS D hD hAffine
        W d x)).Cocycle) (k l : K) (a : Fin (n k)) (b : Fin (n l)) :
    ((Stacks.AlgebraicGeometry.Space.smallBaseChangeSharp B S hS (Stacks.AlgebraicGeometry.Space.convLimitProjection B S hS D hconv hQcL hD hAffine s₂.left)
        (Stacks.AlgebraicGeometry.Space.Conv.rep_limitProjection B S hS D hconv hQcL hD hAffine s₂.left)).hom.app (op
        (Stacks.AlgebraicGeometry.Space.laterStageChart B S hS D hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S
        hS D hD j).obj (W k) (W l)) s₂))).hom
        ((Stacks.AlgebraicGeometry.Space.isFrame_stageGlueModule B S hS D hD hAffine hU hC k).coord ((Stacks.AlgebraicGeometry.Space.sbs B S hS D hD hAffine
            s₂).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodFst B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l)))
          (res (Stacks.AlgebraicGeometry.Space.sval (Stacks.AlgebraicGeometry.Space.stageGlueModule B S hS D hD hAffine hU hC)) ((Stacks.AlgebraicGeometry.Space.sbs B S hS D hD hAffine
              s₂).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodSnd B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W
              l))) (Stacks.AlgebraicGeometry.Space.stageGlueFrame B S hS D hD hAffine hU hC l b)) a) =
      ((he k).restrict (Stacks.AlgebraicGeometry.Space.Conv.stageToLim B S hS D hconv hQcL hD hAffine (W k)
          s₂)).coord ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.convLimitProjection B S hS D hconv hQcL hD hAffine
          s₂.left) (Stacks.AlgebraicGeometry.Space.Conv.rep_limitProjection B S hS D hconv hQcL hD hAffine s₂.left)).map ((Stacks.AlgebraicGeometry.Space.sbs B S
          hS D hD hAffine s₂).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodFst B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj
          (W k) (W l))))
        (res (Stacks.AlgebraicGeometry.Space.sval E) ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.convLimitProjection B S hS D hconv hQcL hD hAffine
            s₂.left) (Stacks.AlgebraicGeometry.Space.Conv.rep_limitProjection B S hS D hconv hQcL hD hAffine s₂.left)).map ((Stacks.AlgebraicGeometry.Space.sbs B
            S hS D hD hAffine s₂).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodSnd B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD
            j).obj (W k) (W l))))
                (res (Stacks.AlgebraicGeometry.Space.sval E) (Stacks.AlgebraicGeometry.Space.Conv.stageToLim B S hS D hconv hQcL hD hAffine (W l)
            s₂) (e l b))) a :=
  (Stacks.AlgebraicGeometry.Space.smallBaseChangeSharp_app_eq_gpb B S hS (Stacks.AlgebraicGeometry.Space.convLimitProjection B S hS D hconv hQcL hD hAffine
      s₂.left) (Stacks.AlgebraicGeometry.Space.Conv.rep_limitProjection B S hS D hconv hQcL hD hAffine s₂.left) _ _).trans
    ((congrArg (Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.sbcProj (Stacks.AlgebraicGeometry.Space.convLimitProjection B S hS D hconv hQcL hD hAffine s₂.left)
        (Stacks.AlgebraicGeometry.Space.Conv.rep_limitProjection B S hS D hconv hQcL hD hAffine s₂.left) (Stacks.AlgebraicGeometry.Space.laterStageChart B S hS D
        hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l))
        s₂)))
      (Stacks.AlgebraicGeometry.Space.stageGlueModule_coord B S hS D hD hAffine hU hC k l a b)).trans
    (Stacks.AlgebraicGeometry.Space.Conv.coord_restrict_stageToLim B S hS D hconv hQcL hD hAffine W E he d k l a b (x k l a b)
      (hx k l a b)))

omit [Fintype K] [DecidableEq K] in
private theorem _root_.Stacks.AlgebraicGeometry.Space.Conv.coversTop_stageLimChart (hW : Stacks.AlgebraicGeometry.Space.PointsCover W) (s₂ : Over j) :
    (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (Stacks.AlgebraicGeometry.Space.convLimitSpace B S hS D hconv hQcL hD
        hAffine).obj).CoversTop
      (fun k => (Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.convLimitProjection B S hS D hconv hQcL hD hAffine
          s₂.left) (Stacks.AlgebraicGeometry.Space.Conv.rep_limitProjection B S hS D hconv hQcL hD hAffine s₂.left)).obj
          (Stacks.AlgebraicGeometry.Space.laterStageChart B S hS D hD hAffine (W k) s₂)) :=
  Stacks.AlgebraicGeometry.Space.coversTop_of_pointsCover (Stacks.AlgebraicGeometry.Space.pointsCover_smallBaseChange (Stacks.AlgebraicGeometry.Space.convLimitProjection B S hS D hconv hQcL
      hD hAffine s₂.left) (Stacks.AlgebraicGeometry.Space.Conv.rep_limitProjection B S hS D hconv hQcL hD hAffine s₂.left)
    (Stacks.AlgebraicGeometry.Space.pointsCover_smallBaseChange (Stacks.AlgebraicGeometry.Space.stageTransition B S hS D hD s₂.hom)
      (Stacks.AlgebraicGeometry.Space.rep_stageTransition B S hS D hD hAffine s₂.hom) hW))

omit [DecidableEq K] in
variable (W d x) in
/-- **The glued module pulls back to `E`.** -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.Conv.nonempty_iso_stageGlueModule (hW : Stacks.AlgebraicGeometry.Space.PointsCover W)
    (E : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (Stacks.AlgebraicGeometry.Space.convLimitSpace B S hS D hconv hQcL hD hAffine).obj
      (Stacks.AlgebraicGeometry.Space.convLimitSpace B S hS D hconv hQcL hD hAffine).property)
    {e : ∀ k, Fin (n k) → (Stacks.AlgebraicGeometry.Space.sval E).obj (op (Stacks.AlgebraicGeometry.Space.Conv.limChart B S hS D hconv hQcL hD hAffine (W k)))}
    (he : ∀ k, IsFrame (Stacks.AlgebraicGeometry.Space.sval E) (e k))
    (hx : ∀ k l a b, Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.Conv.limToStage B S hS D hconv hQcL hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS
        (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l)) s₁) (x k l a b) =
      Stacks.AlgebraicGeometry.Space.Conv.limMatrix B S hS D hconv hQcL hD hAffine W E he k l a b)
    (hU : (Stacks.AlgebraicGeometry.Space.stageGlueData B S hS D hD hAffine W s₂ n (Stacks.AlgebraicGeometry.Space.descMatrix B S hS D hD hAffine W d
        x)).Unit) (hC : (Stacks.AlgebraicGeometry.Space.stageGlueData B S hS D hD hAffine W s₂ n (Stacks.AlgebraicGeometry.Space.descMatrix B S hS D hD hAffine
        W d x)).Cocycle) :
    Nonempty (E ≅ (Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.convLimitProjection B S hS D hconv hQcL hD hAffine
        s₂.left)).obj (Stacks.AlgebraicGeometry.Space.stageGlueModule B S hS D hD hAffine hU hC)) := by
  classical
  refine Stacks.AlgebraicGeometry.Space.nonempty_iso_modulePullback_of_frames (Stacks.AlgebraicGeometry.Space.convLimitProjection B S hS D hconv hQcL hD hAffine
      s₂.left) (Stacks.AlgebraicGeometry.Space.Conv.rep_limitProjection B S hS D hconv hQcL hD hAffine s₂.left)
    (W := fun k => (Stacks.AlgebraicGeometry.Space.laterStageChart B S hS D hD hAffine (W k) s₂))
    (Stacks.AlgebraicGeometry.Space.coversTop_stageChart B S hS D hD hAffine hW s₂) (Stacks.AlgebraicGeometry.Space.stageGlueModule B S hS D hD hAffine hU hC)
    (Stacks.AlgebraicGeometry.Space.isFrame_stageGlueModule B S hS D hD hAffine hU hC) E
    (e' := fun k a => res (Stacks.AlgebraicGeometry.Space.sval E) (Stacks.AlgebraicGeometry.Space.Conv.stageToLim B S hS D hconv hQcL hD hAffine (W k) s₂) (e k
        a))
    (fun k => (he k).restrict (Stacks.AlgebraicGeometry.Space.Conv.stageToLim B S hS D hconv hQcL hD hAffine (W k) s₂))
    (Stacks.AlgebraicGeometry.Space.Conv.coversTop_stageLimChart B S hS D hconv hQcL hD hAffine hW s₂)
    (P := fun k l => Stacks.AlgebraicGeometry.Space.laterStageChart B S hS D hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS
        (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l)) s₂)
    (p₁ := fun k l => (Stacks.AlgebraicGeometry.Space.sbs B S hS D hD hAffine s₂).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodFst B S hS
        (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l))) (p₂ := fun k l => (Stacks.AlgebraicGeometry.Space.sbs B S hS D hD
        hAffine s₂).map (Stacks.AlgebraicGeometry.Space.SmallEtale.prodSnd B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W
        l)))
    (Stacks.AlgebraicGeometry.Space.Conv.stage_lift_limit B S hS D hconv hQcL hD hAffine W s₂)
    (fun k l a b => ?_)
    (Stacks.AlgebraicGeometry.Space.stage_lift B S hS D hD hAffine W s₂)
  convert Stacks.AlgebraicGeometry.Space.Conv.stageGlueModule_hcoord B S hS D hconv hQcL hD hAffine W d x E he hx hU hC k l a b
    using 3

omit [Fintype K] [DecidableEq K] in
include hZ hQc hQs in
/-- **A module with frames on the base changes of finitely many charts descends to a stage.** -/
public theorem _root_.Stacks.AlgebraicGeometry.Space.Conv.exists_stage_model_of_frames [Finite K]
    (hWqc : ∀ k, Stacks.AlgebraicGeometry.Space.IsQuasiCompactSpace B S hS (yoneda.obj (W k).obj.left))
    (hWqs : ∀ k, Stacks.AlgebraicGeometry.Space.IsAbsolutelyQuasiSeparated B S hS hZ (yoneda.obj (W k).obj.left))
    (hW : Stacks.AlgebraicGeometry.Space.PointsCover W)
    (E : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (Stacks.AlgebraicGeometry.Space.convLimitSpace B S hS D hconv hQcL hD hAffine).obj
      (Stacks.AlgebraicGeometry.Space.convLimitSpace B S hS D hconv hQcL hD hAffine).property)
    {n : K → ℕ}
    {e : ∀ k, Fin (n k) → (Stacks.AlgebraicGeometry.Space.sval E).obj (op (Stacks.AlgebraicGeometry.Space.Conv.limChart B S hS D hconv hQcL hD hAffine (W k)))}
    (he : ∀ k, IsFrame (Stacks.AlgebraicGeometry.Space.sval E) (e k)) :
    ∃ (s : Over j) (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD s.left).obj
        (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD s.left).property),
      (∀ k, ∃ e' : Fin (n k) → (Stacks.AlgebraicGeometry.Space.sval M).obj (op (Stacks.AlgebraicGeometry.Space.laterStageChart B S hS D hD hAffine (W k) s)),
        IsFrame (Stacks.AlgebraicGeometry.Space.sval M) e') ∧
      Nonempty (E ≅ (Stacks.AlgebraicGeometry.Space.modulePullback B S hS
        (Stacks.AlgebraicGeometry.Space.convLimitProjection B S hS D hconv hQcL hD hAffine s.left)).obj M) := by
  classical
  have := Fintype.ofFinite K
  have hPqc : ∀ k l, Stacks.AlgebraicGeometry.Space.IsQuasiCompactSpace B S hS
      (yoneda.obj (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W
          l)).obj.left) := fun k l =>
    Stacks.AlgebraicGeometry.Space.isQuasiCompactSpace_prodObj hZ (hD j) (hQs j) (hWqc k) (hWqc l)
  have hPqs : ∀ k l, Stacks.AlgebraicGeometry.Space.IsAbsolutelyQuasiSeparated B S hS hZ
      (yoneda.obj (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W
          l)).obj.left) := fun k l =>
    Stacks.AlgebraicGeometry.Space.isAbsolutelyQuasiSeparated_prodObj hZ (hD j) (hWqs k) (hWqs l)
  obtain ⟨s₁, x, hx⟩ := Stacks.AlgebraicGeometry.Space.Conv.exists_common_stage_matrix B S hS hZ D hconv hQcL hD hAffine hQc hQs n
    (fun k l => Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W
        l)) hPqc hPqs (Stacks.AlgebraicGeometry.Space.Conv.limMatrix B S hS D hconv hQcL hD hAffine W E he)
  have hmap : ∀ {T : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj} {k l : K}
      (f : T ⟶ Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (W l))
      (a : Fin (n k)) (b : Fin (n l)),
      Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.Conv.limToStage B S hS D hconv hQcL hD hAffine T s₁)
        (Stacks.AlgebraicGeometry.Space.gpb ((Stacks.AlgebraicGeometry.Space.sbs B S hS D hD hAffine s₁).map f).hom.left (x k l a b)) =
      Stacks.AlgebraicGeometry.Space.gpb ((Stacks.AlgebraicGeometry.Space.Conv.sbl B S hS D hconv hQcL hD hAffine).map f).hom.left
        (Stacks.AlgebraicGeometry.Space.Conv.limMatrix B S hS D hconv hQcL hD hAffine W E he k l a b) := fun f a b =>
    (Stacks.AlgebraicGeometry.Space.Conv.gpb_limToStage_map B S hS D hconv hQcL hD hAffine f s₁ (x _ _ a b)).trans
      (congrArg _ (hx _ _ a b))
  obtain ⟨sᵤ, dᵤ, hdᵤ⟩ := Stacks.AlgebraicGeometry.Space.Conv.exists_common_stage_eq_family B S hS hZ D hconv hQcL hD hAffine hQc
    hQs (fun k => Fin (n k) × Fin (n k)) W hWqc hWqs
    (fun k c => Stacks.AlgebraicGeometry.Space.gpb ((Stacks.AlgebraicGeometry.Space.sbs B S hS D hD hAffine s₁).map (Stacks.AlgebraicGeometry.Space.stageChartDiagonal B S hS D hD W k)).hom.left
      (x k k c.1 c.2))
    (fun k c => if c.1 = c.2 then 1 else 0) (fun k c => by
      refine ((hmap _ c.1 c.2).trans
        (Stacks.AlgebraicGeometry.Space.Conv.limMatrix_diag B S hS D hconv hQcL hD hAffine W E he k c.1 c.2)).trans ?_
      split_ifs <;> simp)
  obtain ⟨s_c, d_c, hd_c⟩ := Stacks.AlgebraicGeometry.Space.Conv.exists_common_stage_eq_triple B S hS hZ D hconv hQcL hD hAffine
    hQc hQs (fun k _ m => Fin (n k) × Fin (n m)) (fun k l m => Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS
        (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS
        (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W l) (W m)))
    (fun k l m => Stacks.AlgebraicGeometry.Space.isQuasiCompactSpace_prodObj hZ (hD j) (hQs j) (hWqc _) (hPqc _ _))
    (fun k l m => Stacks.AlgebraicGeometry.Space.isAbsolutelyQuasiSeparated_prodObj hZ (hD j) (hWqs _) (hPqs _ _))
    (fun k l m c => ∑ z,
      Stacks.AlgebraicGeometry.Space.gpb ((Stacks.AlgebraicGeometry.Space.sbs B S hS D hD hAffine s₁).map (Stacks.AlgebraicGeometry.Space.tripPair₁₂ B S hS D hD W k l m)).hom.left
        (x k l c.1 z) *
      Stacks.AlgebraicGeometry.Space.gpb ((Stacks.AlgebraicGeometry.Space.sbs B S hS D hD hAffine s₁).map
        (Stacks.AlgebraicGeometry.Space.SmallEtale.prodSnd B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj
            B S hS (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W l) (W m)))).hom.left
        (x l m z c.2))
    (fun k l m c =>
      Stacks.AlgebraicGeometry.Space.gpb ((Stacks.AlgebraicGeometry.Space.sbs B S hS D hD hAffine s₁).map (Stacks.AlgebraicGeometry.Space.tripPair₁₃ B S hS D hD W k l m)).hom.left
        (x k m c.1 c.2)) (fun k l m c => by
      refine (map_sum _ _ _).trans ?_
      refine Eq.trans ?_ ((Stacks.AlgebraicGeometry.Space.Conv.limMatrix_cocycle B S hS D hconv hQcL hD hAffine W E he
        k l m c.1 c.2).trans (hmap _ c.1 c.2).symm)
      exact Finset.sum_congr rfl fun z _ =>
        (map_mul _ _ _).trans (congrArg₂ (· * ·) (hmap _ _ _) (hmap _ _ _)))
  obtain ⟨s₂, d, e₁, e₂, hdu, hdc⟩ : ∃ (s₂ : Over j) (d : s₂ ⟶ s₁) (e₁ : s₂ ⟶ sᵤ) (e₂ : s₂ ⟶ s_c),
      e₁ ≫ dᵤ = d ∧ e₂ ≫ d_c = d := by
    obtain ⟨c⟩ := IsCofiltered.cone_nonempty (cospan dᵤ d_c)
    exact ⟨c.pt, c.π.app WalkingCospan.one, c.π.app WalkingCospan.left,
      c.π.app WalkingCospan.right, c.w WalkingCospan.Hom.inl, c.w WalkingCospan.Hom.inr⟩
  have hunit : ∀ k (a b : Fin (n k)), Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.stageToStage B S hS D hD hAffine (W k) d)
      (Stacks.AlgebraicGeometry.Space.gpb ((Stacks.AlgebraicGeometry.Space.sbs B S hS D hD hAffine s₁).map (Stacks.AlgebraicGeometry.Space.stageChartDiagonal B S hS D hD W k)).hom.left
        (x k k a b)) =
      Stacks.AlgebraicGeometry.Space.gpb (Stacks.AlgebraicGeometry.Space.stageToStage B S hS D hD hAffine (W k) d) (if a = b then 1 else 0) := fun k a b =>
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
          (x k m a b)) := fun k l m a b =>
    Stacks.AlgebraicGeometry.Space.gpb_stageToStage_eq_of_comp B S hS D hD hAffine (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS
        (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W k) (Stacks.AlgebraicGeometry.Space.SmallEtale.prodObj B S hS
        (Stacks.AlgebraicGeometry.Space.stageAlgebraicSpace B S hS D hD j).obj (W l) (W m))) d_c e₂ hdc
      (hd_c k l m (a, b))
  have hU := Stacks.AlgebraicGeometry.Space.stageGlueData_unit B S hS D hD hAffine W d x hunit
  have hC := Stacks.AlgebraicGeometry.Space.stageGlueData_cocycle B S hS D hD hAffine W d x hcoc
  exact ⟨s₂, Stacks.AlgebraicGeometry.Space.stageGlueModule B S hS D hD hAffine hU hC,
    fun k => ⟨_, Stacks.AlgebraicGeometry.Space.isFrame_stageGlueModule B S hS D hD hAffine hU hC k⟩,
    Stacks.AlgebraicGeometry.Space.Conv.nonempty_iso_stageGlueModule B S hS D hconv hQcL hD hAffine W d x hW E he hx hU hC⟩

end Descent

end AlgebraicGeometry.Space

end
