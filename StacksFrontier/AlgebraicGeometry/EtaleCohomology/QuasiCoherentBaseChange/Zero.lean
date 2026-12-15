module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.QuasiCoherentBaseChange.Span
public import StacksFrontier.AlgebraicGeometry.PullbackSections.Qcqs
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CechComparison.AdditiveSheafAssociatedStructure
public import StacksFrontier.AlgebraicGeometry.EulerCharAdditivity.Basic

/-!
# The base change map in degree zero

In degree zero the base change map `H⁰(X_étale, ℱᵉ) ⟶ H⁰(Y_étale, (g^* ℱ)ᵉ)` is, under the
identification of `H⁰` with sections over the final object, the pullback of sections
`Γ(X, ℱ) ⟶ Γ(X ×_X Y, …)`. For the base change `Y = X ×_{Spec k} Spec k'` of a quasi-compact
quasi-separated `X` along a field extension, the sections upstairs are spanned over `k'` by the
pullbacks of sections downstairs (flat base change in degree zero), so the base change map spans
in degree zero.

## Main results

* `AlgebraicGeometry.QcohEtale.homEquiv_restriction_zero`: the degree-zero formula.
* `AlgebraicGeometry.QcohEtale.spans_zero`: the base change map spans in degree zero.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open Stacks.EtaleCohomology

universe w u

namespace AlgebraicGeometry.QcohEtale

attribute [local instance] Stacks.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback

section Formula

variable {X Y : Scheme.{u}} (g : Y ⟶ X)

/-- The final object `X ⟶ X` of the small étale site of `X`, as used by
`Stacks.EtaleCohomology.etaleAbelianInverseImageConstantIso`. -/
abbrev _root_.Stacks.AlgebraicGeometry.QcohEtale.finalObj (X : Scheme.{u}) : X.Etale :=
  letI : MorphismProperty.ContainsIdentities (@Etale : MorphismProperty Scheme.{u}) :=
    (HasRingHomProperty.isMultiplicative RingHom.Etale.stableUnderComposition
      RingHom.Etale.containsIdentities :
        MorphismProperty.IsMultiplicative
          (@Etale : MorphismProperty Scheme.{u})).toContainsIdentities
  MorphismProperty.Over.mk ⊤ (𝟙 X) (by infer_instance)

/-- It is final. -/
abbrev _root_.Stacks.AlgebraicGeometry.QcohEtale.finalObjIsTerminal (X : Scheme.{u}) : IsTerminal (Stacks.AlgebraicGeometry.QcohEtale.finalObj X) :=
  letI : MorphismProperty.ContainsIdentities (@Etale : MorphismProperty Scheme.{u}) :=
    (HasRingHomProperty.isMultiplicative RingHom.Etale.stableUnderComposition
      RingHom.Etale.containsIdentities :
        MorphismProperty.IsMultiplicative
          (@Etale : MorphismProperty Scheme.{u})).toContainsIdentities
  MorphismProperty.Over.mkIdTerminal _ _

/-- Its base change is final. -/
abbrev _root_.Stacks.AlgebraicGeometry.QcohEtale.baseChangeFinalIsTerminal : IsTerminal ((smallEtaleBaseChange g).obj (Stacks.AlgebraicGeometry.QcohEtale.finalObj X)) :=
  (Stacks.AlgebraicGeometry.QcohEtale.finalObjIsTerminal X).isTerminalObj (smallEtaleBaseChange g)

/-- **The base change map in degree zero, on morphisms out of the constant sheaf.** -/
theorem _root_.Stacks.AlgebraicGeometry.QcohEtale.homEquiv_restriction_zero (F : X.Modules) [F.IsQuasicoherent]
    (φ : (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
      (AddCommGrpCat.of (ULift.{u + 1} ℤ)) ⟶ Stacks.AlgebraicGeometry.QcohEtale.etaleSheaf F) :
    (constantSheafAdj Y.smallEtaleTopology AddCommGrpCat.{u + 1}
        (Stacks.AlgebraicGeometry.QcohEtale.baseChangeFinalIsTerminal g)).homEquiv _ _
      (((etaleAbelianInverseImageConstantIso.{u, u + 1} g).app
          (AddCommGrpCat.of (ULift ℤ))).inv ≫
        (etaleAbelianInverseImage.{u, u + 1} g).map φ ≫ Stacks.AlgebraicGeometry.QcohEtale.comparison g F) =
      (constantSheafAdj X.smallEtaleTopology AddCommGrpCat.{u + 1}
          (Stacks.AlgebraicGeometry.QcohEtale.finalObjIsTerminal X)).homEquiv _ _ φ ≫
        (Stacks.AlgebraicGeometry.QcohEtale.unit g F).hom.app (op (Stacks.AlgebraicGeometry.QcohEtale.finalObj X)) := by
  let adjC := constantSheafAdj X.smallEtaleTopology AddCommGrpCat.{u + 1} (Stacks.AlgebraicGeometry.QcohEtale.finalObjIsTerminal X)
  let adjg := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
    (smallEtaleBaseChange g) AddCommGrpCat.{u + 1} X.smallEtaleTopology Y.smallEtaleTopology
  let adjY := constantSheafAdj Y.smallEtaleTopology AddCommGrpCat.{u + 1}
    (Stacks.AlgebraicGeometry.QcohEtale.baseChangeFinalIsTerminal g)
  have hc : ((etaleAbelianInverseImageConstantIso.{u, u + 1} g).app
      (AddCommGrpCat.of (ULift ℤ))).inv =
      (adjY.leftAdjointUniq (adjC.comp adjg)).hom.app (AddCommGrpCat.of (ULift ℤ)) := by
    unfold etaleAbelianInverseImageConstantIso
    rfl
  rw [hc, adjY.homEquiv_naturality_right]
  refine (congrArg (· ≫ ((sheafSections Y.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
      (op ((smallEtaleBaseChange g).obj (Stacks.AlgebraicGeometry.QcohEtale.finalObj X)))).map
        ((etaleAbelianInverseImage.{u, u + 1} g).map φ ≫ Stacks.AlgebraicGeometry.QcohEtale.comparison g F))
    (Adjunction.homEquiv_leftAdjointUniq_hom_app adjY (adjC.comp adjg)
      (AddCommGrpCat.of (ULift ℤ)))).trans ?_
  refine ((adjC.comp adjg).homEquiv_unit _ _ _).symm.trans ?_
  rw [Adjunction.comp_homEquiv, Equiv.trans_apply, adjg.homEquiv_naturality_left]
  have h2 : adjg.homEquiv _ _ (Stacks.AlgebraicGeometry.QcohEtale.comparison g F) = Stacks.AlgebraicGeometry.QcohEtale.unit g F := Equiv.apply_symm_apply _ _
  rw [h2, adjC.homEquiv_naturality_right]
  rfl

end Formula

section Sections

open Stacks.AlgebraicGeometry.SectionsBaseChange

/-- **Flat base change of sections, as a spanning statement.** For a cartesian square
`T' ⟶ X ⟶ S ⟵ S' ⟵ T'` with `S, S'` affine, `S' ⟶ S` flat and `X` quasi-compact and
quasi-separated, every section of the pullback of a quasi-coherent module to `T'` is a finite sum
of pullbacks of sections multiplied by functions coming from `S'`. -/
theorem _root_.Stacks.AlgebraicGeometry.QcohEtale.mem_closure_pullbackSections {S S' X T' : Scheme.{u}} [IsAffine S] [IsAffine S']
    {iX : X ⟶ S} {q : S' ⟶ S} [Flat q] [CompactSpace X] [QuasiSeparatedSpace X]
    {p : T' ⟶ X} {k : T' ⟶ S'} (H : IsPullback p k iX q) (M : X.Modules) [M.IsQuasicoherent]
    (w : Γ((Scheme.Modules.pullback p).obj M, ⊤)) :
    w ∈ AddSubgroup.closure {v | ∃ (b : Γ(S', ⊤)) (a : Γ(M, ⊤)),
      v = Stacks.AlgebraicGeometry.QcohEtale.smulHom _ (k.appTop b) (pullbackSectionsHom p M ⊤ ⊤ (le_preimage_top p ⊤) a)} := by
  obtain ⟨e, he⟩ := exists_linearEquiv_sections_baseChange H M
  obtain ⟨t, rfl⟩ := e.surjective w
  induction t using TensorProduct.inductionOn with
  | tmul b a =>
    refine AddSubgroup.subset_closure ⟨b, a, ?_⟩
    rw [he]
    change (k.appLE ⊤ ⊤ (le_preimage_top k ⊤)).hom b •
      (pullbackSectionsHom p M ⊤ ⊤ (le_preimage_top p ⊤) a :
        Γ((Scheme.Modules.pullback p).obj M, ⊤)) = _
    rw [Stacks.AlgebraicGeometry.appLE_top_top_eq_appTop]
    rfl
  | add t t' ht ht' => rw [map_add]; exact add_mem ht ht'

end Sections

section Spans

open Stacks.AlgebraicGeometry.SectionsBaseChange

variable {S S' X Y : Scheme.{u}} [IsAffine S] [IsAffine S'] {f : X ⟶ S} {q : S' ⟶ S} [Flat q]
  [CompactSpace X] [QuasiSeparatedSpace X] {g : Y ⟶ X} {h : Y ⟶ S'} (hpb : IsPullback g h f q)

/-- The base change of the final object of `X_étale` along `g`, as a scheme. -/
abbrev _root_.Stacks.AlgebraicGeometry.QcohEtale.finalT (g : Y ⟶ X) : Scheme.{u} := ((Stacks.AlgebraicGeometry.QcohEtale.baseChangeOver g).obj (Stacks.AlgebraicGeometry.QcohEtale.finalObj X)).left

/-- Its projection to `X`. -/
abbrev _root_.Stacks.AlgebraicGeometry.QcohEtale.finalP (g : Y ⟶ X) : Stacks.AlgebraicGeometry.QcohEtale.finalT g ⟶ X := ((Stacks.AlgebraicGeometry.QcohEtale.baseChangeCounit g).app (Stacks.AlgebraicGeometry.QcohEtale.finalObj X)).left

/-- Its projection to `Y`. -/
abbrev _root_.Stacks.AlgebraicGeometry.QcohEtale.finalQ (g : Y ⟶ X) : Stacks.AlgebraicGeometry.QcohEtale.finalT g ⟶ Y := ((Stacks.AlgebraicGeometry.QcohEtale.baseChangeOver g).obj (Stacks.AlgebraicGeometry.QcohEtale.finalObj X)).hom

include hpb in
omit [IsAffine S] [IsAffine S'] [Flat q] [CompactSpace ↥X] [QuasiSeparatedSpace ↥X] in
/-- The cartesian square through the base change of the final object. -/
theorem _root_.Stacks.AlgebraicGeometry.QcohEtale.isPullback_baseChangeFinal : IsPullback (Stacks.AlgebraicGeometry.QcohEtale.finalP g) (Stacks.AlgebraicGeometry.QcohEtale.finalQ g ≫ h) f q := by
  have h1 : IsPullback (pullback.fst (𝟙 X) g) (pullback.snd (𝟙 X) g) (𝟙 X) g :=
    IsPullback.of_hasPullback _ _
  have h2 := h1.paste_vert hpb
  rw [Category.id_comp] at h2
  exact h2

/-- The module `(X ⟶ X)^* ℱ` whose global sections are the sections of `ℱᵉ` over the final
object. -/
abbrev _root_.Stacks.AlgebraicGeometry.QcohEtale.finalM (F : X.Modules) : X.Modules := (Scheme.Modules.pullback (𝟙 X)).obj F

/-- The first identification of pullbacks to the base change of the final object. -/
def _root_.Stacks.AlgebraicGeometry.QcohEtale.finalIso₁ (F : X.Modules) :
    (Scheme.Modules.pullback (Stacks.AlgebraicGeometry.QcohEtale.finalP g)).obj (Stacks.AlgebraicGeometry.QcohEtale.finalM F) ≅
      (Scheme.Modules.pullback (Stacks.AlgebraicGeometry.QcohEtale.finalQ g ≫ g)).obj F :=
  (Scheme.Modules.pullbackComp (Stacks.AlgebraicGeometry.QcohEtale.finalP g) (𝟙 X)).app F ≪≫
    (Scheme.Modules.pullbackCongr (Over.w ((Stacks.AlgebraicGeometry.QcohEtale.baseChangeCounit g).app (Stacks.AlgebraicGeometry.QcohEtale.finalObj X)))).app F

/-- The second identification of pullbacks to the base change of the final object. -/
def _root_.Stacks.AlgebraicGeometry.QcohEtale.finalIso₂ (F : X.Modules) :
    (Scheme.Modules.pullback (Stacks.AlgebraicGeometry.QcohEtale.finalQ g)).obj ((Scheme.Modules.pullback g).obj F) ≅
      (Scheme.Modules.pullback (Stacks.AlgebraicGeometry.QcohEtale.finalQ g ≫ g)).obj F :=
  (Scheme.Modules.pullbackComp (Stacks.AlgebraicGeometry.QcohEtale.finalQ g) g).app F

omit [CompactSpace ↥X] [QuasiSeparatedSpace ↥X] in
/-- Over the final object, the unit sends a global section `a` of `finalM F` to the image of its
pullback along `finalP g` under the identifications `finalIso₁` and `finalIso₂`. -/
theorem _root_.Stacks.AlgebraicGeometry.QcohEtale.unit_app_final (F : X.Modules) [F.IsQuasicoherent] (a : Γ(Stacks.AlgebraicGeometry.QcohEtale.finalM F, ⊤)) :
    ((Stacks.AlgebraicGeometry.QcohEtale.unit g F).hom.app (op (Stacks.AlgebraicGeometry.QcohEtale.finalObj X)) (ULift.up a)).down =
      (Stacks.AlgebraicGeometry.QcohEtale.finalIso₂ F).inv.app ⊤ ((Stacks.AlgebraicGeometry.QcohEtale.finalIso₁ F).hom.app ⊤
        (pullbackSectionsHom (Stacks.AlgebraicGeometry.QcohEtale.finalP g) (Stacks.AlgebraicGeometry.QcohEtale.finalM F) ⊤ ⊤ (le_preimage_top _ ⊤) a)) := by
  have e1 := Stacks.AlgebraicGeometry.pullbackSectionsMap_apply_eq F ((Stacks.AlgebraicGeometry.QcohEtale.baseChangeCounit g).app (Stacks.AlgebraicGeometry.QcohEtale.finalObj X))
    (le_preimage_top _ ⊤) a
  have e2 : ((Stacks.AlgebraicGeometry.QcohEtale.unit g F).hom.app (op (Stacks.AlgebraicGeometry.QcohEtale.finalObj X)) (ULift.up a)).down =
      ((Scheme.Modules.pullbackComp (Stacks.AlgebraicGeometry.QcohEtale.finalQ g) g).inv.app F).app ⊤
        (Stacks.AlgebraicGeometry.pullbackSectionsMap F ((Stacks.AlgebraicGeometry.QcohEtale.baseChangeCounit g).app (Stacks.AlgebraicGeometry.QcohEtale.finalObj X)) a) := rfl
  rw [e2, e1]
  rfl

/-- The identification of sections over the base change of the final object. -/
def _root_.Stacks.AlgebraicGeometry.QcohEtale.finalSectionsMap (F : X.Modules) [F.IsQuasicoherent] :
    Γ((Scheme.Modules.pullback (Stacks.AlgebraicGeometry.QcohEtale.finalP g)).obj (Stacks.AlgebraicGeometry.QcohEtale.finalM F), ⊤) →+
      (Stacks.AlgebraicGeometry.QcohEtale.etaleSheaf ((Scheme.Modules.pullback g).obj F)).obj.obj
        (op ((smallEtaleBaseChange g).obj (Stacks.AlgebraicGeometry.QcohEtale.finalObj X))) :=
  (AddEquiv.ulift.symm.toAddMonoidHom).comp
    (((Stacks.AlgebraicGeometry.QcohEtale.finalIso₂ F).inv.app ⊤).hom.comp ((Stacks.AlgebraicGeometry.QcohEtale.finalIso₁ F).hom.app ⊤).hom)

omit [CompactSpace ↥X] [QuasiSeparatedSpace ↥X] in
/-- `finalSectionsMap F v` is `v` transported along `finalIso₁` and `finalIso₂`. -/
theorem _root_.Stacks.AlgebraicGeometry.QcohEtale.finalSectionsMap_apply (F : X.Modules) [F.IsQuasicoherent]
    (v : Γ((Scheme.Modules.pullback (Stacks.AlgebraicGeometry.QcohEtale.finalP g)).obj (Stacks.AlgebraicGeometry.QcohEtale.finalM F), ⊤)) :
    Stacks.AlgebraicGeometry.QcohEtale.finalSectionsMap F v = ULift.up ((Stacks.AlgebraicGeometry.QcohEtale.finalIso₂ F).inv.app ⊤ ((Stacks.AlgebraicGeometry.QcohEtale.finalIso₁ F).hom.app ⊤ v)) :=
  rfl

omit [CompactSpace ↥X] [QuasiSeparatedSpace ↥X] in
/-- The map `finalSectionsMap F` is surjective. -/
theorem _root_.Stacks.AlgebraicGeometry.QcohEtale.finalSectionsMap_surjective (F : X.Modules) [F.IsQuasicoherent] :
    Function.Surjective (Stacks.AlgebraicGeometry.QcohEtale.finalSectionsMap (g := g) F) := by
  intro t
  refine ⟨(Stacks.AlgebraicGeometry.QcohEtale.finalIso₁ F).inv.app ⊤ ((Stacks.AlgebraicGeometry.QcohEtale.finalIso₂ F).hom.app ⊤ t.down), ?_⟩
  rw [Stacks.AlgebraicGeometry.QcohEtale.finalSectionsMap_apply]
  refine ULift.ext ?_
  change ((Stacks.AlgebraicGeometry.QcohEtale.finalIso₁ F).inv.app ⊤ ≫ (Stacks.AlgebraicGeometry.QcohEtale.finalIso₁ F).hom.app ⊤ ≫ (Stacks.AlgebraicGeometry.QcohEtale.finalIso₂ F).inv.app ⊤)
    ((Stacks.AlgebraicGeometry.QcohEtale.finalIso₂ F).hom.app ⊤ t.down) = t.down
  rw [← Category.assoc, ← Scheme.Modules.Hom.comp_app, (Stacks.AlgebraicGeometry.QcohEtale.finalIso₁ F).inv_hom_id,
    Scheme.Modules.Hom.id_app, Category.id_comp]
  change ((Stacks.AlgebraicGeometry.QcohEtale.finalIso₂ F).hom.app ⊤ ≫ (Stacks.AlgebraicGeometry.QcohEtale.finalIso₂ F).inv.app ⊤) t.down = t.down
  rw [← Scheme.Modules.Hom.comp_app, (Stacks.AlgebraicGeometry.QcohEtale.finalIso₂ F).hom_inv_id]
  rfl

omit [IsAffine S'] [CompactSpace ↥X] [QuasiSeparatedSpace ↥X] in
/-- `finalSectionsMap F` carries the product of the pullback of `a` with the image of a global
section `b` of `S'` to the scalar action of `b` on the image of `a` under the unit. -/
theorem _root_.Stacks.AlgebraicGeometry.QcohEtale.finalSectionsMap_smul (F : X.Modules) [F.IsQuasicoherent] (b : Γ(S', ⊤))
    (a : Γ(Stacks.AlgebraicGeometry.QcohEtale.finalM F, ⊤)) :
    Stacks.AlgebraicGeometry.QcohEtale.finalSectionsMap F (Stacks.AlgebraicGeometry.QcohEtale.smulHom _ ((Stacks.AlgebraicGeometry.QcohEtale.finalQ g ≫ h).appTop b)
        (pullbackSectionsHom (Stacks.AlgebraicGeometry.QcohEtale.finalP g) (Stacks.AlgebraicGeometry.QcohEtale.finalM F) ⊤ ⊤ (le_preimage_top _ ⊤) a)) =
      (Stacks.AlgebraicGeometry.QcohEtale.etaleScalar ((Scheme.Modules.pullback g).obj F) (h.appTop b)).hom.app
        (op ((smallEtaleBaseChange g).obj (Stacks.AlgebraicGeometry.QcohEtale.finalObj X)))
          ((Stacks.AlgebraicGeometry.QcohEtale.unit g F).hom.app (op (Stacks.AlgebraicGeometry.QcohEtale.finalObj X)) (ULift.up a)) := by
  refine Eq.trans ?_ (Stacks.AlgebraicGeometry.QcohEtale.etaleScalar_app _ _ _ _).symm
  refine congrArg ULift.up ?_
  rw [Stacks.AlgebraicGeometry.QcohEtale.unit_app_final]
  have hc : (Stacks.AlgebraicGeometry.QcohEtale.finalQ g ≫ h).appTop b = (Stacks.AlgebraicGeometry.QcohEtale.finalQ g).appTop (h.appTop b) := by
    rw [Scheme.Hom.comp_appTop]
    rfl
  have h1 := Scheme.Modules.Hom.app_smul (Stacks.AlgebraicGeometry.QcohEtale.finalIso₁ F).hom ((Stacks.AlgebraicGeometry.QcohEtale.finalQ g ≫ h).appTop b)
    (pullbackSectionsHom (Stacks.AlgebraicGeometry.QcohEtale.finalP g) (Stacks.AlgebraicGeometry.QcohEtale.finalM F) ⊤ ⊤ (le_preimage_top _ ⊤) a)
  have h2 := Scheme.Modules.Hom.app_smul (Stacks.AlgebraicGeometry.QcohEtale.finalIso₂ F).inv ((Stacks.AlgebraicGeometry.QcohEtale.finalQ g ≫ h).appTop b)
    ((Stacks.AlgebraicGeometry.QcohEtale.finalIso₁ F).hom.app ⊤
      (pullbackSectionsHom (Stacks.AlgebraicGeometry.QcohEtale.finalP g) (Stacks.AlgebraicGeometry.QcohEtale.finalM F) ⊤ ⊤ (le_preimage_top _ ⊤) a))
  rw [hc] at h1 h2
  simp only [Stacks.AlgebraicGeometry.QcohEtale.smulHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [hc]
  exact (congrArg (ConcreteCategory.hom ((Stacks.AlgebraicGeometry.QcohEtale.finalIso₂ F).inv.app ⊤)) h1).trans h2

include hpb in
/-- **The sections over the final object of `Y_étale` are spanned by the image of the base
change map.** -/
theorem _root_.Stacks.AlgebraicGeometry.QcohEtale.mem_closure_unit (F : X.Modules) [F.IsQuasicoherent]
    (t : (Stacks.AlgebraicGeometry.QcohEtale.etaleSheaf ((Scheme.Modules.pullback g).obj F)).obj.obj
      (op ((smallEtaleBaseChange g).obj (Stacks.AlgebraicGeometry.QcohEtale.finalObj X)))) :
    t ∈ AddSubgroup.closure {v | ∃ (b : Γ(S', ⊤)) (s : (Stacks.AlgebraicGeometry.QcohEtale.etaleSheaf F).obj.obj (op (Stacks.AlgebraicGeometry.QcohEtale.finalObj X))),
      v = (Stacks.AlgebraicGeometry.QcohEtale.etaleScalar ((Scheme.Modules.pullback g).obj F) (h.appTop b)).hom.app
        (op ((smallEtaleBaseChange g).obj (Stacks.AlgebraicGeometry.QcohEtale.finalObj X)))
          ((Stacks.AlgebraicGeometry.QcohEtale.unit g F).hom.app (op (Stacks.AlgebraicGeometry.QcohEtale.finalObj X)) s)} := by
  have := Stacks.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback (𝟙 X) F
  obtain ⟨w, rfl⟩ := Stacks.AlgebraicGeometry.QcohEtale.finalSectionsMap_surjective (g := g) F t
  have hmem := Stacks.AlgebraicGeometry.QcohEtale.mem_closure_pullbackSections (Stacks.AlgebraicGeometry.QcohEtale.isPullback_baseChangeFinal hpb) (Stacks.AlgebraicGeometry.QcohEtale.finalM F) w
  have hmap : Stacks.AlgebraicGeometry.QcohEtale.finalSectionsMap F w ∈ (AddSubgroup.closure {v | ∃ (b : Γ(S', ⊤))
      (a : Γ(Stacks.AlgebraicGeometry.QcohEtale.finalM F, ⊤)), v = Stacks.AlgebraicGeometry.QcohEtale.smulHom _ ((Stacks.AlgebraicGeometry.QcohEtale.finalQ g ≫ h).appTop b)
        (pullbackSectionsHom (Stacks.AlgebraicGeometry.QcohEtale.finalP g) (Stacks.AlgebraicGeometry.QcohEtale.finalM F) ⊤ ⊤ (le_preimage_top _ ⊤) a)}).map
      (Stacks.AlgebraicGeometry.QcohEtale.finalSectionsMap F) := ⟨w, hmem, rfl⟩
  rw [AddMonoidHom.map_closure] at hmap
  refine AddSubgroup.closure_mono ?_ hmap
  rintro _ ⟨_, ⟨b, a, rfl⟩, rfl⟩
  exact ⟨b, ULift.up a, Stacks.AlgebraicGeometry.QcohEtale.finalSectionsMap_smul F b a⟩

variable [HasExt.{w} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})]
  [HasExt.{w} (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1})]

omit [CompactSpace ↥X] [QuasiSeparatedSpace ↥X] in
/-- The base change map in degree zero, through the identification of `H⁰` with sections over
the final object. -/
theorem _root_.Stacks.AlgebraicGeometry.QcohEtale.equiv₀_restriction (F : X.Modules) [F.IsQuasicoherent]
    (x : Sheaf.H.{w} (Stacks.AlgebraicGeometry.QcohEtale.etaleSheaf F) 0) :
    Sheaf.H.equiv₀ _ (Stacks.AlgebraicGeometry.QcohEtale.baseChangeFinalIsTerminal g) (Stacks.AlgebraicGeometry.QcohEtale.restriction g F 0 x) =
      (Stacks.AlgebraicGeometry.QcohEtale.unit g F).hom.app (op (Stacks.AlgebraicGeometry.QcohEtale.finalObj X)) (Sheaf.H.equiv₀ _ (Stacks.AlgebraicGeometry.QcohEtale.finalObjIsTerminal X) x) := by
  obtain ⟨φ, rfl⟩ := Ext.addEquiv₀.symm.surjective x
  have h1 : Stacks.AlgebraicGeometry.QcohEtale.restriction g F 0 (Ext.addEquiv₀.symm φ) = Ext.addEquiv₀.symm
      (((etaleAbelianInverseImageConstantIso.{u, u + 1} g).app
          (AddCommGrpCat.of (ULift ℤ))).inv ≫
        (etaleAbelianInverseImage.{u, u + 1} g).map φ ≫ Stacks.AlgebraicGeometry.QcohEtale.comparison g F) := by
    change ((Ext.mk₀ _).comp ((Ext.mk₀ φ).mapExactFunctor _) (zero_add 0)).comp _ (add_zero 0) = _
    rw [Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, Category.assoc]
    rfl
  rw [h1]
  change AddCommGrpCat.uliftZMultiplesAddEquiv _
      ((constantSheafAdj Y.smallEtaleTopology AddCommGrpCat.{u + 1}
        (Stacks.AlgebraicGeometry.QcohEtale.baseChangeFinalIsTerminal g)).homEquiv _ _ (Ext.addEquiv₀ (Ext.addEquiv₀.symm _))) =
    (Stacks.AlgebraicGeometry.QcohEtale.unit g F).hom.app (op (Stacks.AlgebraicGeometry.QcohEtale.finalObj X)) (AddCommGrpCat.uliftZMultiplesAddEquiv _
      ((constantSheafAdj X.smallEtaleTopology AddCommGrpCat.{u + 1}
        (Stacks.AlgebraicGeometry.QcohEtale.finalObjIsTerminal X)).homEquiv _ _ (Ext.addEquiv₀ (Ext.addEquiv₀.symm φ))))
  rw [Ext.addEquiv₀.apply_symm_apply, Ext.addEquiv₀.apply_symm_apply, Stacks.AlgebraicGeometry.QcohEtale.homEquiv_restriction_zero]
  rfl

include hpb in
/-- **The base change map spans in degree zero.** -/
theorem _root_.Stacks.AlgebraicGeometry.QcohEtale.spans_zero (F : X.Modules) [F.IsQuasicoherent] :
    Stacks.AlgebraicGeometry.QcohEtale.Spans.{w} g (fun b : Γ(S', ⊤) => h.appTop b) F 0 := by
  intro y
  let Φ := Sheaf.H.equiv₀ (Stacks.AlgebraicGeometry.QcohEtale.etaleSheaf ((Scheme.Modules.pullback g).obj F))
    (Stacks.AlgebraicGeometry.QcohEtale.baseChangeFinalIsTerminal g)
  let Φ0 := Sheaf.H.equiv₀ (Stacks.AlgebraicGeometry.QcohEtale.etaleSheaf F) (Stacks.AlgebraicGeometry.QcohEtale.finalObjIsTerminal X)
  have key : ∀ v ∈ AddSubgroup.closure {v | ∃ (b : Γ(S', ⊤))
      (s : (Stacks.AlgebraicGeometry.QcohEtale.etaleSheaf F).obj.obj (op (Stacks.AlgebraicGeometry.QcohEtale.finalObj X))),
      v = (Stacks.AlgebraicGeometry.QcohEtale.etaleScalar ((Scheme.Modules.pullback g).obj F) (h.appTop b)).hom.app
        (op ((smallEtaleBaseChange g).obj (Stacks.AlgebraicGeometry.QcohEtale.finalObj X)))
          ((Stacks.AlgebraicGeometry.QcohEtale.unit g F).hom.app (op (Stacks.AlgebraicGeometry.QcohEtale.finalObj X)) s)},
      Φ.symm v ∈ AddSubgroup.closure (Stacks.AlgebraicGeometry.QcohEtale.scaledImage g (fun b : Γ(S', ⊤) => h.appTop b) F 0) := by
    intro v hv
    induction hv using AddSubgroup.closure_induction with
    | mem v hv =>
      obtain ⟨b, s, rfl⟩ := hv
      refine AddSubgroup.subset_closure ⟨b, Φ0.symm s, ?_⟩
      apply Φ.injective
      rw [AddEquiv.apply_symm_apply]
      have hn := Sheaf.H.equiv₀_naturality (Stacks.AlgebraicGeometry.QcohEtale.baseChangeFinalIsTerminal g)
        (Stacks.AlgebraicGeometry.QcohEtale.etaleScalar ((Scheme.Modules.pullback g).obj F) (h.appTop b))
        (Stacks.AlgebraicGeometry.QcohEtale.restriction g F 0 (Φ0.symm s))
      refine Eq.trans ?_ hn
      rw [Stacks.AlgebraicGeometry.QcohEtale.equiv₀_restriction, AddEquiv.apply_symm_apply]
    | zero => rw [map_zero]; exact zero_mem _
    | add v v' _ _ hv hv' => rw [map_add]; exact add_mem hv hv'
    | neg v _ hv => rw [map_neg]; exact neg_mem hv
  have := key _ (Stacks.AlgebraicGeometry.QcohEtale.mem_closure_unit hpb F (Φ y))
  rwa [AddEquiv.symm_apply_apply] at this

end Spans

end AlgebraicGeometry.QcohEtale

end
