module

public import StacksFrontier.AlgebraicGeometry.Quot.C1590Private.ProjectiveSpaceQuotSituation
public import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuot.Functor

/-!
# The Quot presheaf of `𝒪` on `ℙⁿ_U ⟶ U`, read on `ℙⁿ_T`

A section of the Quot presheaf of `𝒪_{ℙⁿ_U}/ℙⁿ_U/U` over a scheme `T` of the site is a morphism
`T ⟶ U` together with a quotient of `𝒪_{ℙⁿ_T}` of finite presentation and flat over `T`
(`AlgebraicGeometry.C1590Private.quotPairsIso`), naturally in `T`: the second component is the
quotient read on `ℙⁿ_T` (`AlgebraicGeometry.C1590Private.quotKernel`), which commutes with base
change by `AlgebraicGeometry.C1590Private.quotKernel_quotientPullback`. A section lies in `Quot^P`
exactly when the quotient has Hilbert polynomial `P` on every fibre
(`AlgebraicGeometry.C1590Private.mem_hilbertSubfunctor_iff_quotPairsIso`).

## Main definitions

* `AlgebraicGeometry.C1590Private.familiesFunctor`: `T ↦ Quot_{𝒪^{⊕ r}/ℙⁿ/ℤ}(T)` on schemes.
* `AlgebraicGeometry.C1590Private.quotPairs`: `T ↦ Hom(T, U) × Quot_{𝒪/ℙⁿ/ℤ}(T)` on the site.
* `AlgebraicGeometry.C1590Private.quotPairsIso`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.C1590Private

open _root_.Stacks.AlgebraicGeometry.ProjectiveQuot _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace

universe u

variable (n r : ℕ)

/-- **The functor `T ↦ Quot_{𝒪^{⊕ r}/ℙⁿ/ℤ}(T)`** on schemes, read on kernels: its value at `T` is
`AlgebraicGeometry.ProjectiveQuot.families n r T`, and a morphism acts by
`AlgebraicGeometry.ProjectiveQuot.baseChange`. -/
def _root_.Stacks.AlgebraicGeometry.C1590Private.familiesFunctor : Scheme.{u}ᵒᵖ ⥤ Type (u + 1) where
  obj T := families n r T.unop
  map g := TypeCat.ofHom fun K => ⟨baseChange g.unop K.val,
      baseChange_mem_families g.unop K.property⟩
  map_id T := by
    apply ConcreteCategory.hom_ext
    intro K
    exact Subtype.ext (baseChange_id T.unop K.val)
  map_comp g h := by
    apply ConcreteCategory.hom_ext
    intro K
    exact Subtype.ext (baseChange_comp h.unop g.unop K.val)

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} (U : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase)

local notation "𝒯" => Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase

/-- **`T ↦ Hom(T, U) × S(T)`** on the schemes of the site, for a presheaf `S` on schemes. -/
def _root_.Stacks.AlgebraicGeometry.C1590Private.pairsPresheaf (S : Scheme.{u}ᵒᵖ ⥤ Type (u + 1)) :
    (Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase)ᵒᵖ ⥤ Type (u + 1) where
  obj T := (T.unop ⟶ U) × S.obj (Opposite.op ((𝒯).obj T.unop))
  map g := TypeCat.ofHom fun p => (g.unop ≫ p.1, S.map ((𝒯).map g.unop).op p.2)
  map_id T := by
    apply ConcreteCategory.hom_ext
    intro p
    refine Prod.ext (Category.id_comp _) ?_
    change S.map ((𝒯).map (𝟙 T.unop)).op p.2 = p.2
    rw [CategoryTheory.Functor.map_id, op_id, Functor.map_id_apply]
  map_comp g h := by
    apply ConcreteCategory.hom_ext
    intro p
    refine Prod.ext (Category.assoc _ _ _) ?_
    change S.map ((𝒯).map (h.unop ≫ g.unop)).op p.2 =
      S.map ((𝒯).map h.unop).op (S.map ((𝒯).map g.unop).op p.2)
    rw [CategoryTheory.Functor.map_comp, op_comp, Functor.map_comp_apply]

/-- The morphisms of the site into `U` are the morphisms of algebraic spaces into `h_U`. -/
def _root_.Stacks.AlgebraicGeometry.C1590Private.schemeSpaceHomEquiv (T : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase) :
    (T ⟶ U) ≃ (Stacks.AlgebraicGeometry.schemeSpace T ⟶ Stacks.AlgebraicGeometry.schemeSpace U) where
  toFun a := Stacks.AlgebraicGeometry.schemeSpaceMap a
  invFun b := yoneda.preimage b.hom
  left_inv a := yoneda.preimage_map a
  right_inv b := ObjectProperty.hom_ext _ (yoneda.map_preimage b.hom)

variable {n U}

/-- A section of the Quot presheaf is a morphism to the base together with a member of
`Quot_{F/X/B}` of the resulting test scheme. -/
def _root_.Stacks.AlgebraicGeometry.C1590Private.quotFamilyOverEquivSigma (D : Stacks.AlgebraicGeometry.Space.QuotSituation B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase)
    (T : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase) :
    Stacks.AlgebraicGeometry.Space.QuotFamilyOver D T ≃
      Σ b : (Stacks.AlgebraicGeometry.schemeSpaceFunctor B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase).obj T ⟶ D.Y,
        D.properlySupportedQuotients (CostructuredArrow.mk b) where
  toFun x := ⟨x.toBase, x.subobject, x.mem⟩
  invFun p := ⟨p.1, p.2.val, p.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The objectwise identification of the Quot presheaf with `quotPairs`. -/
def _root_.Stacks.AlgebraicGeometry.C1590Private.quotPairsEquiv (T : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase) :
    Stacks.AlgebraicGeometry.Space.QuotFamilyOver (Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceQuotSituation n U) T ≃
      (T ⟶ U) × families n 1 ((𝒯).obj T) :=
  (Stacks.AlgebraicGeometry.C1590Private.quotFamilyOverEquivSigma _ T).trans <|
    (Equiv.sigmaCongrRight fun b => Stacks.AlgebraicGeometry.C1590Private.properlySupportedQuotientsFamiliesEquiv
      (Stacks.AlgebraicGeometry.C1590Private.hasUnitReading_projectiveSpaceFrame n U) (CostructuredArrow.mk b)).trans <|
    (Equiv.sigmaEquivProd ((Stacks.AlgebraicGeometry.schemeSpaceFunctor B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase).obj T ⟶
      (Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceQuotSituation n U).Y) (families n 1 ((𝒯).obj T))).trans <|
    Equiv.prodCongr (Stacks.AlgebraicGeometry.C1590Private.schemeSpaceHomEquiv U T).symm (Equiv.refl _)

theorem _root_.Stacks.AlgebraicGeometry.C1590Private.quotPairsEquiv_fst (T : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase)
    (x : Stacks.AlgebraicGeometry.Space.QuotFamilyOver (Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceQuotSituation n U) T) :
    Stacks.AlgebraicGeometry.schemeSpaceMap (Stacks.AlgebraicGeometry.C1590Private.quotPairsEquiv T x).1 = x.toBase :=
  (Stacks.AlgebraicGeometry.C1590Private.schemeSpaceHomEquiv U T).apply_symm_apply x.toBase

theorem _root_.Stacks.AlgebraicGeometry.C1590Private.quotPairsEquiv_snd (T : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase)
    (x : Stacks.AlgebraicGeometry.Space.QuotFamilyOver (Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceQuotSituation n U) T) :
    (Stacks.AlgebraicGeometry.C1590Private.quotPairsEquiv T x).2.val =
      Stacks.AlgebraicGeometry.C1590Private.quotKernel (Stacks.AlgebraicGeometry.C1590Private.hasUnitReading_projectiveSpaceFrame n U) (CostructuredArrow.mk x.toBase)
        x.subobject :=
  rfl

/-- **The Quot presheaf of `𝒪_{ℙⁿ_U}/ℙⁿ_U/U` is `T ↦ Hom(T, U) × Quot_{𝒪/ℙⁿ/ℤ}(T)`.** -/
def _root_.Stacks.AlgebraicGeometry.C1590Private.quotPairsIso :
    (Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceQuotSituation n U).quotSitePresheaf ≅ Stacks.AlgebraicGeometry.C1590Private.pairsPresheaf U (Stacks.AlgebraicGeometry.C1590Private.familiesFunctor n 1) :=
  NatIso.ofComponents (fun T => (Stacks.AlgebraicGeometry.C1590Private.quotPairsEquiv T.unop).toIso) fun {T T'} g => by
    ext x
    refine Prod.ext ?_ (Subtype.ext ?_)
    · apply (Stacks.AlgebraicGeometry.C1590Private.schemeSpaceHomEquiv U T'.unop).injective
      change Stacks.AlgebraicGeometry.schemeSpaceMap (Stacks.AlgebraicGeometry.C1590Private.quotPairsEquiv T'.unop (x.baseChange g.unop)).1 =
        Stacks.AlgebraicGeometry.schemeSpaceMap (g.unop ≫ (Stacks.AlgebraicGeometry.C1590Private.quotPairsEquiv T.unop x).1)
      rw [Stacks.AlgebraicGeometry.C1590Private.quotPairsEquiv_fst, Stacks.AlgebraicGeometry.schemeSpaceMap_comp, Stacks.AlgebraicGeometry.C1590Private.quotPairsEquiv_fst T.unop x]
      rfl
    · exact Stacks.AlgebraicGeometry.C1590Private.quotKernel_quotientPullback (Stacks.AlgebraicGeometry.C1590Private.hasUnitReading_projectiveSpaceFrame n U)
        (Stacks.AlgebraicGeometry.Space.QuotFamilyOver.restrict g.unop x.toBase) x.subobject x.mem.1.1.1

theorem _root_.Stacks.AlgebraicGeometry.C1590Private.quotPairsIso_hom_app_snd (T : (Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase)ᵒᵖ)
    (x : (Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceQuotSituation n U).quotSitePresheaf.obj T) :
    ((Stacks.AlgebraicGeometry.C1590Private.quotPairsIso (n := n) (U := U)).hom.app T x).2.val =
      Stacks.AlgebraicGeometry.C1590Private.quotKernel (Stacks.AlgebraicGeometry.C1590Private.hasUnitReading_projectiveSpaceFrame n U) (CostructuredArrow.mk x.toBase)
        x.subobject :=
  rfl

/-- **A section lies in `Quot^P` exactly when the quotient of `𝒪_{ℙⁿ_T}` it corresponds to has
Hilbert polynomial `P` on every fibre.** -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.mem_hilbertSubfunctor_iff_quotPairsIso (P : Polynomial ℚ)
    (T : (Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase)ᵒᵖ)
    (x : (Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceQuotSituation n U).quotSitePresheaf.obj T) :
    x ∈ (hilbertSubfunctor (Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceFrame n U) P).obj T ↔
      ((Stacks.AlgebraicGeometry.C1590Private.quotPairsIso (n := n) (U := U)).hom.app T x).2.val ∈
        hilbertFamilies n 1 P ((𝒯).obj T.unop) :=
  Stacks.AlgebraicGeometry.C1590Private.mem_hilbertQuotients_iff_quotKernel_mem _ P _ x.subobject x.mem.1.1.1

end AlgebraicGeometry.C1590Private

end
