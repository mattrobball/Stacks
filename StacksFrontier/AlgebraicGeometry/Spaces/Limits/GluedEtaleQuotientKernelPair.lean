module

public import StacksFrontier.AlgebraicGeometry.Spaces.ElementaryDistinguishedSquarePushout
public import StacksFrontier.AlgebraicGeometry.Spaces.Limits.GluedEtaleQuotient

/-!
# The kernel pair of the étale map of an elementary distinguished square, as a glued relation

For an elementary distinguished square of algebraic spaces with étale map `f : V ⟶ X`, and an
open immersion `W ⟶ V` presenting the part of `V` over the open subspace `U`, the kernel pair
`V ×_X V` is the glued étale relation of `AlgebraicGeometry.Space.GluedEtaleQuotient`. This is the
claim in the proof of Stacks, Tag 07SU.

## Main results

* `AlgebraicGeometry.Space.GluedEtaleQuotient.isPullback_of_isElementaryDistinguishedSquare`: the
  glued relation, with its two maps to `V`, is the kernel pair `V ×_X V` of `f`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

/-! ### The kernel pair of the étale map, as a glued relation -/

namespace AlgebraicGeometry.Space.GluedEtaleQuotient

/-- Every point of `V ×_X V` lies either on the relative diagonal of `f` or on the part of
`V ×_X V` lying over the open subspace `U`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.kernelPair_points_mem_range_diagonal_or_open
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hZ : B.Contains (⊤_ Scheme.{u}))
    {X V : (Stacks.AlgebraicGeometry.BigFppfOver B (⊤_ Scheme.{u}) hZ)ᵒᵖ ⥤ Type u}
    (hX : Stacks.AlgebraicGeometry.IsAlgebraicSpace B (⊤_ Scheme.{u}) hZ X) (U : Subfunctor X) (f : V ⟶ X)
    (h : Stacks.AlgebraicGeometry.Space.IsElementaryDistinguishedSquare B (⊤_ Scheme.{u}) hZ hX U f)
    (x : Stacks.AlgebraicGeometry.Space.points B (⊤_ Scheme.{u}) hZ (pullback f f)) :
    x ∈ Set.range (Stacks.AlgebraicGeometry.Space.pointsMap B (⊤_ Scheme.{u}) hZ V (pullback.diagonal f)) ∨
      x ∈ Set.range (Stacks.AlgebraicGeometry.Space.pointsMap B (⊤_ Scheme.{u}) hZ (pullback U.ι (pullback.fst f f ≫ f))
        (pullback.snd U.ι (pullback.fst f f ≫ f))) := by
  classical
  set q : pullback f f ⟶ X := pullback.fst f f ≫ f with hq
  by_cases hy : Stacks.AlgebraicGeometry.Space.pointsMap B (⊤_ Scheme.{u}) hZ (pullback f f) q x ∈
      Set.range (Stacks.AlgebraicGeometry.Space.pointsMap B (⊤_ Scheme.{u}) hZ U.toFunctor U.ι)
  · obtain ⟨z, hz⟩ := hy
    obtain ⟨t, -, ht⟩ :=
      Stacks.AlgebraicGeometry.Space.exists_points_of_isPullback B (⊤_ Scheme.{u}) hZ (IsPullback.of_hasPullback U.ι q) z x hz
    exact Or.inr ⟨t, ht⟩
  · obtain ⟨D, hD, hrange⟩ :
        ∃ (D : Subfunctor X), IsIso (D.fromPreimage f) ∧
          Set.range (Stacks.AlgebraicGeometry.Space.pointsMap B (⊤_ Scheme.{u}) hZ D.toFunctor D.ι) =
            (Set.range (Stacks.AlgebraicGeometry.Space.pointsMap B (⊤_ Scheme.{u}) hZ U.toFunctor U.ι))ᶜ :=
      ⟨_, h.isIsoOverComplement,
        Stacks.AlgebraicGeometry.Space.range_pointsMap_ι_reducedClosedSubspace B (⊤_ Scheme.{u}) hZ X hX _ h.isClosedComplement⟩
    obtain ⟨d, hd⟩ : Stacks.AlgebraicGeometry.Space.pointsMap B (⊤_ Scheme.{u}) hZ (pullback f f) q x ∈
        Set.range (Stacks.AlgebraicGeometry.Space.pointsMap B (⊤_ Scheme.{u}) hZ D.toFunctor D.ι) := by
      rwa [hrange]
    obtain ⟨t, -, ht⟩ :=
      Stacks.AlgebraicGeometry.Space.exists_points_of_isPullback B (⊤_ Scheme.{u}) hZ (IsPullback.of_hasPullback D.ι q) d x hd
    set sD : pullback D.ι q ⟶ D.toFunctor := pullback.fst D.ι q with hsD
    set sR : pullback D.ι q ⟶ pullback f f := pullback.snd D.ι q with hsR
    set a₁ : pullback D.ι q ⟶ V := sR ≫ pullback.fst f f with ha₁
    set a₂ : pullback D.ι q ⟶ V := sR ≫ pullback.snd f f with ha₂
    have h₁ : sD ≫ D.ι = a₁ ≫ f := by
      rw [ha₁, hsD, hsR, Category.assoc, ← hq]
      exact pullback.condition
    have h₂ : sD ≫ D.ι = a₂ ≫ f := by
      rw [ha₂, hsD, hsR, Category.assoc, ← pullback.condition, ← hq]
      exact pullback.condition
    have hE : IsPullback (D.fromPreimage f) (D.preimage f).ι D.ι f :=
      Stacks.CategoryTheory.Subfunctor.isPullback_preimage f D
    have : IsIso (D.fromPreimage f) := hD
    have hl : hE.lift sD a₁ h₁ = hE.lift sD a₂ h₂ := by
      refine (@cancel_mono _ _ _ _ _ (D.fromPreimage f) (IsIso.mono_of_iso _) _ _).1 ?_
      rw [hE.lift_fst, hE.lift_fst]
    have ha : a₁ = a₂ := by rw [← hE.lift_snd sD a₁ h₁, hl, hE.lift_snd]
    have hdiag : sR = a₁ ≫ pullback.diagonal f := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.diagonal_fst, Category.comp_id, ha₁]
      · rw [Category.assoc, pullback.diagonal_snd, Category.comp_id, ha, ha₂]
    refine Or.inl ⟨Stacks.AlgebraicGeometry.Space.pointsMap B (⊤_ Scheme.{u}) hZ (pullback D.ι q) a₁ t, ?_⟩
    rwa [← Stacks.AlgebraicGeometry.Space.pointsMap_comp_apply, ← hdiag]

/-- The relative diagonal of `f` and the part of `V ×_X V` lying over the open subspace form
an étale covering of `V ×_X V`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.isEtaleCovering_kernelPair
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hZ : B.Contains (⊤_ Scheme.{u}))
    {X V : (Stacks.AlgebraicGeometry.BigFppfOver B (⊤_ Scheme.{u}) hZ)ᵒᵖ ⥤ Type u}
    (hX : Stacks.AlgebraicGeometry.IsAlgebraicSpace B (⊤_ Scheme.{u}) hZ X) (U : Subfunctor X) (f : V ⟶ X)
    (h : Stacks.AlgebraicGeometry.Space.IsElementaryDistinguishedSquare B (⊤_ Scheme.{u}) hZ hX U f) :
    Stacks.AlgebraicGeometry.Space.IsEtaleCovering B (⊤_ Scheme.{u}) hZ
      (fun | false => V | true => pullback U.ι (pullback.fst f f ≫ f))
      (fun | false => pullback.diagonal f
           | true => pullback.snd U.ι (pullback.fst f f ≫ f)) := by
  classical
  let W' : Stacks.AlgebraicGeometry.AlgebraicSpaces B (⊤_ Scheme.{u}) hZ := ⟨X, hX⟩
  let V' : Stacks.AlgebraicGeometry.AlgebraicSpaces B (⊤_ Scheme.{u}) hZ := ⟨V, h.isAlgebraicSpace⟩
  let U' : Stacks.AlgebraicGeometry.AlgebraicSpaces B (⊤_ Scheme.{u}) hZ := ⟨U.toFunctor, h.isOpenSubspace.1⟩
  let v' : V' ⟶ W' := ObjectProperty.homMk f
  let i' : U' ⟶ W' := ObjectProperty.homMk U.ι
  let R' : Stacks.AlgebraicGeometry.AlgebraicSpaces B (⊤_ Scheme.{u}) hZ :=
    Stacks.AlgebraicGeometry.AlgebraicSpaces.fiberProduct B (⊤_ Scheme.{u}) hZ v' v'
  let r₁ : R' ⟶ V' := ObjectProperty.homMk (pullback.fst f f)
  let T' : Stacks.AlgebraicGeometry.AlgebraicSpaces B (⊤_ Scheme.{u}) hZ :=
    Stacks.AlgebraicGeometry.AlgebraicSpaces.fiberProduct B (⊤_ Scheme.{u}) hZ i' (r₁ ≫ v')
  have hsq : IsPullback
      (ObjectProperty.homMk (pullback.fst U.ι (pullback.fst f f ≫ f)) : T' ⟶ U')
      (ObjectProperty.homMk (pullback.snd U.ι (pullback.fst f f ≫ f)) : T' ⟶ R')
      i' (r₁ ≫ v') :=
    Stacks.AlgebraicGeometry.AlgebraicSpaces.isPullback_fiberProduct B (⊤_ Scheme.{u}) hZ i' (r₁ ≫ v')
  refine ⟨Stacks.AlgebraicGeometry.isAlgebraicSpace_pullback B (⊤_ Scheme.{u}) hZ f f h.isAlgebraicSpace
      h.isAlgebraicSpace hX,
    ?_, ?_, ?_⟩
  · intro i
    cases i
    · exact h.isAlgebraicSpace
    · exact T'.property
  · intro i
    cases i
    · exact Stacks.AlgebraicGeometry.Space.isEtale_of_presheaf_etale B (⊤_ Scheme.{u}) hZ
        (Stacks.AlgebraicGeometry.Space.presheaf_etale_of_isOpenImmersion B (⊤_ Scheme.{u}) hZ
        (Stacks.AlgebraicGeometry.Space.isOpenImmersion_diagonal_of_isUnramified B (⊤_ Scheme.{u}) hZ h.isAlgebraicSpace hX f
          (Stacks.AlgebraicGeometry.Space.isUnramified_of_isEtale B (⊤_ Scheme.{u}) hZ h.isEtale)))
    · exact Stacks.AlgebraicGeometry.Space.isEtale_of_presheaf_etale B (⊤_ Scheme.{u}) hZ
        (Stacks.AlgebraicGeometry.Space.presheaf_etale_of_isOpenImmersion B (⊤_ Scheme.{u}) hZ
        (Stacks.AlgebraicGeometry.Space.isOpenImmersion_of_isPullback B (⊤_ Scheme.{u}) hZ hsq h.isOpenSubspace.2))
  · refine Set.eq_univ_iff_forall.mpr fun x => ?_
    obtain hx | hx := Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.kernelPair_points_mem_range_diagonal_or_open B hZ hX U f h x
    · exact Set.mem_iUnion.mpr ⟨false, hx⟩
    · exact Set.mem_iUnion.mpr ⟨true, hx⟩

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {hZ : B.Contains (⊤_ Scheme.{u})}
  {X : (Stacks.AlgebraicGeometry.BigFppfOver B (⊤_ Scheme.{u}) hZ)ᵒᵖ ⥤ Type u} (hX : Stacks.AlgebraicGeometry.IsAlgebraicSpace B (⊤_ Scheme.{u}) hZ X)
  {U : Subfunctor X} {W V : Stacks.AlgebraicGeometry.BigFppfOver B (⊤_ Scheme.{u}) hZ} (f : yoneda.obj V ⟶ X)
  (h : Stacks.AlgebraicGeometry.Space.IsElementaryDistinguishedSquare B (⊤_ Scheme.{u}) hZ hX U f)
  (w : yoneda.obj W ⟶ U.toFunctor)
  (hw : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ)).presheaf w)
  (ι : W ⟶ V) [AlgebraicGeometry.IsOpenImmersion
    ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ).map ι)]
  (hWV : IsPullback w (yoneda.map ι) U.ι f)


include hWV hX in
/-- The two maps of the glued relation have the same composite with `f`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.tgt_f : yoneda.map (Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.tgt w hw ι) ≫ f = yoneda.map (Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.src w hw ι) ≫ f := by
  refine Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.relation_yoneda_hom_ext w hw ι hX.isSheaf ?_ ?_
  · rw [← Category.assoc, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_comp, Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.inlV_tgt, Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.inlV_src]
  · rw [← Category.assoc, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_comp, Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.inrQ_tgt, Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.inrQ_src, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc, ← hWV.w,
      ← Category.assoc, ← Category.assoc, (Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.isPullback_kernel w hw).w]

/-! ### The kernel pair -/

section KernelPair

variable {hX f}

/-- The piece of `V ×_X V` lying over `U`. -/
local notation "PU" => CategoryTheory.Limits.pullback U.ι (pullback.fst f f ≫ f)

/-- The first point of `V ×_X V` over `U`, lifted to `W`. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.liftFst : PU ⟶ yoneda.obj W :=
  hWV.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst f f)
    (pullback.condition.trans (Category.assoc _ _ _).symm)

/-- The second point of `V ×_X V` over `U`, lifted to `W`. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.liftSnd : PU ⟶ yoneda.obj W :=
  hWV.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.snd f f)
    ((pullback.condition.trans (congrArg (pullback.snd U.ι (pullback.fst f f ≫ f) ≫ ·)
      pullback.condition)).trans (Category.assoc _ _ _).symm)

/-- The part of `V ×_X V` over `U` maps to `Q = W ×_U W`. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.liftQ : PU ⟶ yoneda.obj (Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.kernelObj w hw) :=
  (Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.isPullback_kernel w hw).lift (Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.liftSnd w ι hWV) (Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.liftFst w ι hWV)
    (by rw [hWV.lift_fst, hWV.lift_fst])

/-- Composing the map from the part of `V ×_X V` over `U` to the glued relation with the first
map of the relation gives the first projection of `V ×_X V`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.liftQ_tgt : (Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.liftQ w hw ι hWV ≫ yoneda.map (Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.inrQ w hw ι)) ≫ yoneda.map (Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.tgt w hw ι) =
    pullback.snd _ _ ≫ pullback.fst f f := by
  rw [Category.assoc, ← CategoryTheory.Functor.map_comp, Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.inrQ_tgt,
    CategoryTheory.Functor.map_comp, ← Category.assoc, (Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.isPullback_kernel w hw).lift_snd,
    hWV.lift_snd]

/-- Composing the map from the part of `V ×_X V` over `U` to the glued relation with the second
map of the relation gives the second projection of `V ×_X V`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.liftQ_src : (Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.liftQ w hw ι hWV ≫ yoneda.map (Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.inrQ w hw ι)) ≫ yoneda.map (Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.src w hw ι) =
    pullback.snd _ _ ≫ pullback.snd f f := by
  rw [Category.assoc, ← CategoryTheory.Functor.map_comp, Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.inrQ_src,
    CategoryTheory.Functor.map_comp, ← Category.assoc, (Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.isPullback_kernel w hw).lift_fst,
    hWV.lift_snd]

end KernelPair

include h hWV in
/-- **The glued relation is the kernel pair `V ×_X V`** of the étale morphism of an elementary
distinguished square. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.isPullback_of_isElementaryDistinguishedSquare :
    IsPullback (yoneda.map (Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.tgt w hw ι)) (yoneda.map (Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.src w hw ι)) f f := by
  classical
  let k₁ := pullback.fst f f
  let k₂ := pullback.snd f f
  let c : yoneda.obj (Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.relationObj w hw ι) ⟶ pullback f f :=
    pullback.lift (yoneda.map (Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.tgt w hw ι)) (yoneda.map (Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.src w hw ι)) (Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.tgt_f hX f w hw ι hWV)
  have hc₁ : c ≫ k₁ = yoneda.map (Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.tgt w hw ι) := pullback.lift_fst _ _ _
  have hc₂ : c ≫ k₂ = yoneda.map (Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.src w hw ι) := pullback.lift_snd _ _ _
  let Xc : Bool → (Stacks.AlgebraicGeometry.BigFppfOver B (⊤_ Scheme.{u}) hZ)ᵒᵖ ⥤ Type u :=
    fun | false => yoneda.obj V | true => pullback U.ι (pullback.fst f f ≫ f)
  let cov : ∀ b, Xc b ⟶ pullback f f :=
    fun | false => pullback.diagonal f | true => pullback.snd U.ι (pullback.fst f f ≫ f)
  have hcov : Stacks.AlgebraicGeometry.Space.IsFppfCovering B (⊤_ Scheme.{u}) hZ Xc cov :=
    Stacks.AlgebraicGeometry.Space.isFppfCovering_of_isEtaleCovering B (⊤_ Scheme.{u}) hZ
      (Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.isEtaleCovering_kernelPair B hZ hX U f h)
  let g : ∀ b : Bool, Xc b ⟶ yoneda.obj (Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.relationObj w hw ι) :=
    fun | false => yoneda.map (Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.inlV w hw ι) | true => Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.liftQ w hw ι hWV ≫ yoneda.map (Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.inrQ w hw ι)
  have hg₁ : ∀ b : Bool, g b ≫ yoneda.map (Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.tgt w hw ι) = cov b ≫ k₁ := by
    intro b
    cases b
    · change yoneda.map (Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.inlV w hw ι) ≫ yoneda.map (Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.tgt w hw ι) = pullback.diagonal f ≫ k₁
      rw [← CategoryTheory.Functor.map_comp, Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.inlV_tgt, CategoryTheory.Functor.map_id,
        pullback.diagonal_fst]
    · exact Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.liftQ_tgt w hw ι hWV
  have hg₂ : ∀ b : Bool, g b ≫ yoneda.map (Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.src w hw ι) = cov b ≫ k₂ := by
    intro b
    cases b
    · change yoneda.map (Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.inlV w hw ι) ≫ yoneda.map (Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.src w hw ι) = pullback.diagonal f ≫ k₂
      rw [← CategoryTheory.Functor.map_comp, Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.inlV_src, CategoryTheory.Functor.map_id,
        pullback.diagonal_snd]
    · exact Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.liftQ_src w hw ι hWV
  obtain ⟨ψ, hψ, -⟩ := Stacks.AlgebraicGeometry.Space.existsUnique_desc_of_isFppfCovering B (⊤_ Scheme.{u}) hZ _ _ hcov
    (isSheaf_iff_isSheaf_of_type _ _ |>.mpr ((Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B (⊤_ Scheme.{u}) hZ
      (Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.relationObj w hw ι)).isSheaf |> (isSheaf_iff_isSheaf_of_type _ _).mp)) g (by
      intro i j
      refine Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.relation_yoneda_jointlyMono w hw ι _ _ ?_ ?_
      · rw [Category.assoc, Category.assoc, hg₂, hg₂, ← Category.assoc, ← Category.assoc,
          pullback.condition]
      · rw [Category.assoc, Category.assoc, hg₁, hg₁, ← Category.assoc, ← Category.assoc,
          pullback.condition])
  have hsheafK : Presheaf.IsSheaf (Stacks.AlgebraicGeometry.BigFppfOver.topology B (⊤_ Scheme.{u}) hZ) (pullback f f) :=
    (Stacks.AlgebraicGeometry.isAlgebraicSpace_pullback B (⊤_ Scheme.{u}) hZ f f h.isAlgebraicSpace h.isAlgebraicSpace
      hX).isSheaf
  have hψc : ψ ≫ c = 𝟙 _ := by
    refine Stacks.AlgebraicGeometry.Space.hom_ext_of_isFppfCovering B (⊤_ Scheme.{u}) hZ _ _ hcov hsheafK fun b => ?_
    rw [← Category.assoc, hψ b, Category.comp_id]
    apply pullback.hom_ext
    · rw [Category.assoc, hc₁, hg₁]
    · rw [Category.assoc, hc₂, hg₂]
  have hψ₁ : ψ ≫ yoneda.map (Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.tgt w hw ι) = k₁ := by
    rw [← hc₁, ← Category.assoc, hψc, Category.id_comp]
  have hψ₂ : ψ ≫ yoneda.map (Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.src w hw ι) = k₂ := by
    rw [← hc₂, ← Category.assoc, hψc, Category.id_comp]
  have hcψ : c ≫ ψ = 𝟙 _ := by
    refine Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.relation_yoneda_jointlyMono w hw ι _ _ ?_ ?_
    · rw [Category.assoc, hψ₂, hc₂, Category.id_comp]
    · rw [Category.assoc, hψ₁, hc₁, Category.id_comp]
  exact IsPullback.of_iso_pullback ⟨Stacks.AlgebraicGeometry.Space.GluedEtaleQuotient.tgt_f hX f w hw ι hWV⟩ ⟨c, ψ, hcψ, hψc⟩ hc₁ hc₂

end AlgebraicGeometry.Space.GluedEtaleQuotient

end
