module

public import StacksFrontier.AlgebraicGeometry.Spaces.ProjectiveBundle.ZariskiReadingPullbackTensorMateSquares
public import StacksFrontier.AlgebraicGeometry.Spaces.ProjectiveBundle.ZariskiReadingPullbackTensorMateNaturality

/-!
# The base change of the Zariski reading is monoidal

For `h : T' ⟶ T`, the base change along `h` of the Zariski reading of quasi-coherent modules is
monoidal, first in the tensor product sheaf
(`AlgebraicGeometry.Space.zariskiReadingTensorSquare_sheafTensor`) and then in the monoidal
products, through the identifications `AlgebraicGeometry.Space.modulesTensorObjIso` of the
monoidal product with the tensor product sheaf on both sides, the naturality of the base change,
and Stacks 03EL for the morphism of represented spaces.

## Main results

* `AlgebraicGeometry.Space.zariskiReadingTensorSquare_sheafTensor`: the base change of the
  Zariski reading is monoidal in the tensor product sheaf.
* `CategoryTheory.Functor.tensorPasteUpper_of_comp`: the upper square of a bifunctor tensor
  paste from the same square for composites.
* `AlgebraicGeometry.Space.zariskiReadingPullbackTensorSquare`: the body of
  `AlgebraicGeometry.Space.ZariskiReadingPullbackTensorSquare`, for every `h`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory

universe u


namespace Stacks.SheafOfModules

universe w w' v u₁ v' u'

variable {X : AlgebraicGeometry.RingedSite.{u₁, v, w}}
    {Y : AlgebraicGeometry.RingedSite.{u', v', w'}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
  (f : Stacks.Sheaves.RingedToposModules.RingedToposHom X Y)

/-- Stacks 03EL read through the identity of the pullback of modules is Stacks 03EL. -/
theorem pullbackTensorIsoTransport_refl_hom
    (M N : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)) :
    (pullbackTensorIsoTransport f (Iso.refl _) M N).hom =
        ((pullbackTensorIso f).app (M, N)).hom := by
  have h1 : (Tensor.sheafTensor X.O).map (𝟙 (f.pullbackModules.obj M)) = 𝟙 _ :=
      CategoryTheory.Functor.map_id _ _
  have h2 : ((Tensor.sheafTensor X.O).obj (f.pullbackModules.obj M)).map
      (𝟙 (f.pullbackModules.obj N)) = 𝟙 _ := CategoryTheory.Functor.map_id _ _
  simp only [pullbackTensorIsoTransport, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.refl_inv,
    Iso.refl_hom, Functor.mapIso_hom, NatTrans.id_app, Category.id_comp, h1, h2]
  rfl

end Stacks.SheafOfModules

namespace CategoryTheory

/-- Cancelling the last factor `q⁻¹` of a composite of isomorphisms against `q`. -/
theorem _root_.Stacks.CategoryTheory.Iso.trans_trans_symm_hom_comp_hom {C : Type*} [Category C] {A B D E : C} (a : A ≅ B)
    (p : B ≅ E) (q : D ≅ E) {c : B ⟶ E} (hc : p.hom = c) :
    (a ≪≫ p ≪≫ q.symm).hom ≫ q.hom = a.hom ≫ c := by
  subst hc; simp

end CategoryTheory

namespace AlgebraicGeometry.Space

attribute [local implicit_reducible] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {T T' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (h : T' ⟶ T)
variable (N M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T))
    (hN : (Stacks.SheafOfModules.IsQuasicoherentOnSite N)) (hM : (Stacks.SheafOfModules.IsQuasicoherentOnSite M))

/-- **The base change of the Zariski reading along `h` is monoidal on quasi-coherent modules**, in
the tensor product sheaf: the conclusion of
`AlgebraicGeometry.Space.zariskiReadingTensorSquareMateAux`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.zariskiReadingTensorSquare_sheafTensor :
    Stacks.AlgebraicGeometry.Space.ConclusionOf₂₀ (Stacks.AlgebraicGeometry.Space.zariskiReadingTensorSquareMateAux h N M hN hM) :=
  Stacks.AlgebraicGeometry.Space.zariskiReadingTensorSquareMateAux h N M hN hM (Stacks.AlgebraicGeometry.Space.zariskiReadingTensorSquareMate_1 h N M hN hM)
      (Stacks.AlgebraicGeometry.Space.zariskiReadingTensorSquareMate_2 h N M hN hM) (Stacks.AlgebraicGeometry.Space.zariskiReadingTensorSquareMate_3 h N M hN hM)
      (Stacks.AlgebraicGeometry.Space.zariskiReadingTensorSquareMate_4 h N M hN hM) (Stacks.AlgebraicGeometry.Space.zariskiReadingTensorSquareMate_5 h N M hN hM)
      (Stacks.AlgebraicGeometry.Space.zariskiReadingTensorSquareMate_6 h N M hN hM) (Stacks.AlgebraicGeometry.Space.zariskiReadingTensorSquareMate_7 h N M hN hM)
      (Stacks.AlgebraicGeometry.Space.zariskiReadingTensorSquareMate_8 h N M hN hM) (Stacks.AlgebraicGeometry.Space.zariskiReadingTensorSquareMate_9 h N M hN hM)
      (Stacks.AlgebraicGeometry.Space.zariskiReadingTensorSquareMate_10 h N M hN hM)
      (Stacks.AlgebraicGeometry.Space.zariskiReadingTensorSquareMate_11 h N M hN hM)
      (Stacks.AlgebraicGeometry.Space.zariskiReadingTensorSquareMate_12 h N M hN hM)
      (Stacks.AlgebraicGeometry.Space.zariskiReadingTensorSquareMate_13 h N M hN hM)
      (Stacks.AlgebraicGeometry.Space.zariskiReadingTensorSquareMate_14 h N M hN hM)
      (Stacks.AlgebraicGeometry.Space.zariskiReadingTensorSquareMate_15 h N M hN hM)
      (Stacks.AlgebraicGeometry.Space.zariskiReadingTensorSquareMate_16 h N M hN hM)
      (Stacks.AlgebraicGeometry.Space.zariskiReadingTensorSquareMate_17 h N M hN hM)
      (Stacks.AlgebraicGeometry.Space.zariskiReadingTensorSquareMate_18 h N M hN hM)
      (Stacks.AlgebraicGeometry.Space.zariskiReadingTensorSquareMate_19 h N M hN hM)
      (Stacks.AlgebraicGeometry.Space.zariskiReadingTensorSquareMate_20 h N M hN hM)

end AlgebraicGeometry.Space

namespace CategoryTheory

/-- The upper square of `CategoryTheory.Functor.bifunctor_tensor_paste_of_map` from the same
square for the composites `Z = R(m) ≫ Zs`, `Z' = R'(m') ≫ Zs'`, given the naturality of `θ'`
at `m` and the comparison `mφ ≫ m' = n ≫ cφ`. -/
theorem _root_.Stacks.CategoryTheory.Functor.tensorPasteUpper_of_comp {𝒜 ℬ 𝒞 𝒟 : Type*} [Category 𝒜]
    [iℬ : Category ℬ] [i𝒞 : Category 𝒞] [Category 𝒟] {P : 𝒞 ⥤ ℬ} {R : 𝒟 ⥤ 𝒞} {R' : 𝒜 ⥤ ℬ}
    {F : ℬ ⥤ ℬ ⥤ ℬ} {D' Ds : 𝒟} {C' : 𝒞} {Y₁ Y₂ W₁ W₂ : ℬ} {GD' E' Gs Es : 𝒜}
    {Z : R.obj D' ⟶ C'} {κ : P.obj C' ⟶ (F.obj Y₁).obj Y₂} {a : Y₁ ⟶ W₁} {b : Y₂ ⟶ W₂}
    {θ' : P.obj (R.obj D') ⟶ R'.obj GD'} {mφ : GD' ⟶ E'} {Z' : R'.obj E' ⟶ (F.obj W₁).obj W₂}
    (m : D' ⟶ Ds) (Zs : R.obj Ds ⟶ C') (Ps : P.obj (R.obj Ds) ⟶ R'.obj Gs) (n : GD' ⟶ Gs)
    (cφ : Gs ⟶ Es) (m' : E' ⟶ Es) (Zs' : R'.obj Es ⟶ (F.obj W₁).obj W₂)
    (hZ : Z = R.map m ≫ Zs) (hZ' : Z' = R'.map m' ≫ Zs')
    (H : P.map Zs ≫ κ ≫ ((F.map a).app Y₂ ≫ (F.obj W₁).map b) = Ps ≫ R'.map cφ ≫ Zs')
    (hnat : P.map (R.map m) ≫ Ps = θ' ≫ R'.map n) (hmφ : mφ ≫ m' = n ≫ cφ) :
    Stacks.CategoryTheory.Functor.TensorPasteUpper P R R' F Z κ a b θ' mφ Z' := by
  subst hZ hZ'
  change P.map (R.map m ≫ Zs) ≫ κ ≫ ((F.map a).app Y₂ ≫ (F.obj W₁).map b) =
    θ' ≫ R'.map mφ ≫ R'.map m' ≫ Zs'
  rw [Functor.map_comp, Category.assoc, H, ← Category.assoc, hnat, Category.assoc,
    ← R'.map_comp_assoc, ← hmφ, R'.map_comp_assoc]

end CategoryTheory

namespace AlgebraicGeometry.Space

open Stacks.AlgebraicGeometry.RelativeProjQcohSheaf (ringedSpaceHom)

attribute [local instance] Stacks.AlgebraicGeometry.Space.modulesMonoidalCategory
attribute [local instance] Stacks.ProjectiveBundleConormal.monoidalSheafTensor
attribute [local implicit_reducible] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {T T' : Stacks.AlgebraicGeometry.BigFppfOver B S hS}


/-- `AlgebraicGeometry.Space.monoidalTensorSheafTensorIso` is the identity. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.comp_monoidalTensorSheafTensorIso_hom (Y : Scheme.{u}) {X M N : Y.Modules} (f : X ⟶ M ⊗ N) :
    f ≫ (Stacks.AlgebraicGeometry.Space.monoidalTensorSheafTensorIso Y M N).hom = f := Category.comp_id f

/-- `CategoryTheory.Functor.tensorPasteUpper_of_comp` at the base change of the Zariski reading
along `h`, with the Zariski reading tensor isomorphisms split into the identification of the
monoidal product with the tensor product sheaf and
`AlgebraicGeometry.Space.zariskiReadingTensorIso`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.zariskiReadingPullbackTensorSquareUpperAux (h₀ : T' ⟶ T)
    (N₀ M₀ : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T))
    (hN₀ : (Stacks.SheafOfModules.IsQuasicoherentOnSite N₀)) (hM₀ : (Stacks.SheafOfModules.IsQuasicoherentOnSite M₀)) :
    type_of% (fun a1 a2 a3 a4 a5 => (Stacks.CategoryTheory.Functor.tensorPasteUpper_of_comp
        (Stacks.AlgebraicGeometry.Space.modulesTensorObjIso B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T) N₀ M₀).hom
        (Stacks.AlgebraicGeometry.Space.zariskiReadingTensorIso T N₀ M₀ hN₀ hM₀).hom
        ((Stacks.AlgebraicGeometry.Space.zariskiReadingPullbackHom h₀).app
            (((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
            (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T))).obj N₀).obj
            M₀))
        ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h₀)).map
          (Stacks.AlgebraicGeometry.Space.modulesTensorObjIso B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T) N₀ M₀).hom)
        (Stacks.AlgebraicGeometry.Space.zariskiReadingSpaceTensorIso h₀ N₀ M₀).hom
        (Stacks.AlgebraicGeometry.Space.modulesTensorObjIso B S hS (yoneda.obj T') (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T')
            ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h₀)).obj N₀)
            ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h₀)).obj M₀)).hom
        (Stacks.AlgebraicGeometry.Space.zariskiReadingTensorIso T' ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h₀)).obj N₀)
            ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h₀)).obj M₀)
            (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS
            (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h₀) N₀ hN₀)
            (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS
            (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h₀) M₀ hM₀)).hom
        a1 a2 a3 a4 a5 :
      Stacks.CategoryTheory.Functor.TensorPasteUpper
        (ℬ := ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T').Modules)
        (iℬ := Scheme.Modules.instCategory)
        (𝒞 := ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T).Modules)
        (i𝒞 := Scheme.Modules.instCategory)
        (D' := (MonoidalCategory.tensorObj (C := Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (yoneda.obj T)
            (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)) (N₀) (M₀)))
        (C' := (((Stacks.SheafOfModules.Tensor.sheafTensor
            ⟨((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T).presheaf,
          Presheaf.isSheaf_of_isSheaf_comp _ ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T).presheaf
          (forget₂ CommRingCat RingCat)
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T).ringCatSheaf.property⟩)).obj
                ((Stacks.AlgebraicGeometry.Space.zariskiReadingFunctor T).obj (N₀))).obj ((Stacks.AlgebraicGeometry.Space.zariskiReadingFunctor T).obj (M₀)))
        (Y₁ := (Scheme.Modules.pullback ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h₀)).obj
            ((Stacks.AlgebraicGeometry.Space.zariskiReadingFunctor T).obj (N₀)))
        (Y₂ := (Scheme.Modules.pullback ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h₀)).obj
            ((Stacks.AlgebraicGeometry.Space.zariskiReadingFunctor T).obj (M₀)))
        (W₁ := (Stacks.AlgebraicGeometry.Space.zariskiReadingFunctor T').obj ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS
            (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h₀)).obj (N₀)))
        (W₂ := (Stacks.AlgebraicGeometry.Space.zariskiReadingFunctor T').obj ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS
            (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h₀)).obj (M₀)))
        (GD' := (Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h₀)).obj
            ((MonoidalCategory.tensorObj (C := Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (yoneda.obj T)
            (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)) (N₀) (M₀))))
        (E' := (MonoidalCategory.tensorObj (C := Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (yoneda.obj T')
            (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T')) ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS
            (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h₀)).obj (N₀))
            ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h₀)).obj (M₀))))
        (Scheme.Modules.pullback ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h₀)) (Stacks.AlgebraicGeometry.Space.zariskiReadingFunctor T)
            (Stacks.AlgebraicGeometry.Space.zariskiReadingFunctor T') (Stacks.SheafOfModules.Tensor.sheafTensor
            ⟨((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T').presheaf,
          Presheaf.isSheaf_of_isSheaf_comp _ ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T').presheaf
            (forget₂ CommRingCat RingCat)
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T').ringCatSheaf.property⟩)
        ((Stacks.AlgebraicGeometry.Space.zariskiReadingTensorObjIso T (N₀) (M₀) hN₀ hM₀).hom ≫
            (Stacks.AlgebraicGeometry.Space.monoidalTensorSheafTensorIso ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)
            ((Stacks.AlgebraicGeometry.Space.zariskiReadingFunctor T).obj (N₀)) ((Stacks.AlgebraicGeometry.Space.zariskiReadingFunctor T).obj (M₀))).hom)
            ((Stacks.RingedSpace.comparisonBifunctorIso
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h₀).toLRSHom.toShHom).hom.app
            ((Stacks.AlgebraicGeometry.Space.zariskiReadingFunctor T).obj (N₀), (Stacks.AlgebraicGeometry.Space.zariskiReadingFunctor T).obj (M₀)))
            ((Stacks.AlgebraicGeometry.Space.zariskiReadingPullbackHom h₀).app (N₀)) ((Stacks.AlgebraicGeometry.Space.zariskiReadingPullbackHom h₀).app (M₀))
            ((Stacks.AlgebraicGeometry.Space.zariskiReadingPullbackHom h₀).app ((MonoidalCategory.tensorObj
            (C := Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)) (N₀)
            (M₀))))
        (Stacks.AlgebraicGeometry.Space.modulePullbackTensorIso B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h₀) N₀ M₀).hom
        ((Stacks.AlgebraicGeometry.Space.zariskiReadingTensorObjIso T' ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h₀)).obj
            (N₀)) ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h₀)).obj (M₀))
            (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS
            (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h₀) (N₀) hN₀)
            (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS
            (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h₀) (M₀) hM₀)).hom ≫
            (Stacks.AlgebraicGeometry.Space.monoidalTensorSheafTensorIso ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T')
            ((Stacks.AlgebraicGeometry.Space.zariskiReadingFunctor T').obj ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS
            (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h₀)).obj (N₀)))
            ((Stacks.AlgebraicGeometry.Space.zariskiReadingFunctor T').obj ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS
            (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h₀)).obj (M₀)))).hom))) :=
  fun a1 a2 a3 a4 a5 => (Stacks.CategoryTheory.Functor.tensorPasteUpper_of_comp
      (Stacks.AlgebraicGeometry.Space.modulesTensorObjIso B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T) N₀ M₀).hom
      (Stacks.AlgebraicGeometry.Space.zariskiReadingTensorIso T N₀ M₀ hN₀ hM₀).hom
      ((Stacks.AlgebraicGeometry.Space.zariskiReadingPullbackHom h₀).app
          (((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
          (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T))).obj N₀).obj
          M₀))
      ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h₀)).map
          (Stacks.AlgebraicGeometry.Space.modulesTensorObjIso B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T) N₀ M₀).hom)
      (Stacks.AlgebraicGeometry.Space.zariskiReadingSpaceTensorIso h₀ N₀ M₀).hom
      (Stacks.AlgebraicGeometry.Space.modulesTensorObjIso B S hS (yoneda.obj T') (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T')
          ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h₀)).obj N₀)
          ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h₀)).obj M₀)).hom
      (Stacks.AlgebraicGeometry.Space.zariskiReadingTensorIso T' ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h₀)).obj N₀)
          ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h₀)).obj M₀)
          (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS
          (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h₀) N₀ hN₀)
          (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS
          (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h₀) M₀ hM₀)).hom
      a1 a2 a3 a4 a5 :
    Stacks.CategoryTheory.Functor.TensorPasteUpper
      (ℬ := ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T').Modules)
      (iℬ := Scheme.Modules.instCategory)
      (𝒞 := ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T).Modules)
      (i𝒞 := Scheme.Modules.instCategory)
      (D' := (MonoidalCategory.tensorObj (C := Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (yoneda.obj T)
          (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)) (N₀) (M₀)))
      (C' := (((Stacks.SheafOfModules.Tensor.sheafTensor
          ⟨((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T).presheaf,
        Presheaf.isSheaf_of_isSheaf_comp _ ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T).presheaf
          (forget₂ CommRingCat RingCat)
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T).ringCatSheaf.property⟩)).obj
              ((Stacks.AlgebraicGeometry.Space.zariskiReadingFunctor T).obj (N₀))).obj ((Stacks.AlgebraicGeometry.Space.zariskiReadingFunctor T).obj (M₀)))
      (Y₁ := (Scheme.Modules.pullback ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h₀)).obj
          ((Stacks.AlgebraicGeometry.Space.zariskiReadingFunctor T).obj (N₀)))
      (Y₂ := (Scheme.Modules.pullback ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h₀)).obj
          ((Stacks.AlgebraicGeometry.Space.zariskiReadingFunctor T).obj (M₀)))
      (W₁ := (Stacks.AlgebraicGeometry.Space.zariskiReadingFunctor T').obj ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS
          (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h₀)).obj (N₀)))
      (W₂ := (Stacks.AlgebraicGeometry.Space.zariskiReadingFunctor T').obj ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS
          (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h₀)).obj (M₀)))
      (GD' := (Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h₀)).obj
          ((MonoidalCategory.tensorObj (C := Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (yoneda.obj T)
          (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)) (N₀) (M₀))))
      (E' := (MonoidalCategory.tensorObj (C := Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (yoneda.obj T')
          (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T')) ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS
          (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h₀)).obj (N₀))
          ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h₀)).obj (M₀))))
      (Scheme.Modules.pullback ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h₀)) (Stacks.AlgebraicGeometry.Space.zariskiReadingFunctor T)
          (Stacks.AlgebraicGeometry.Space.zariskiReadingFunctor T') (Stacks.SheafOfModules.Tensor.sheafTensor
          ⟨((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T').presheaf,
        Presheaf.isSheaf_of_isSheaf_comp _ ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T').presheaf
          (forget₂ CommRingCat RingCat)
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T').ringCatSheaf.property⟩)
      ((Stacks.AlgebraicGeometry.Space.zariskiReadingTensorObjIso T (N₀) (M₀) hN₀ hM₀).hom ≫
          (Stacks.AlgebraicGeometry.Space.monoidalTensorSheafTensorIso ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)
          ((Stacks.AlgebraicGeometry.Space.zariskiReadingFunctor T).obj (N₀)) ((Stacks.AlgebraicGeometry.Space.zariskiReadingFunctor T).obj (M₀))).hom)
          ((Stacks.RingedSpace.comparisonBifunctorIso
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h₀).toLRSHom.toShHom).hom.app
          ((Stacks.AlgebraicGeometry.Space.zariskiReadingFunctor T).obj (N₀), (Stacks.AlgebraicGeometry.Space.zariskiReadingFunctor T).obj (M₀)))
          ((Stacks.AlgebraicGeometry.Space.zariskiReadingPullbackHom h₀).app (N₀)) ((Stacks.AlgebraicGeometry.Space.zariskiReadingPullbackHom h₀).app (M₀))
          ((Stacks.AlgebraicGeometry.Space.zariskiReadingPullbackHom h₀).app ((MonoidalCategory.tensorObj
          (C := Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)) (N₀)
          (M₀))))
      (Stacks.AlgebraicGeometry.Space.modulePullbackTensorIso B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h₀) N₀ M₀).hom
      ((Stacks.AlgebraicGeometry.Space.zariskiReadingTensorObjIso T' ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h₀)).obj
          (N₀)) ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h₀)).obj (M₀))
          (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS
          (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h₀) (N₀) hN₀)
          (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS
          (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h₀) (M₀) hM₀)).hom ≫
          (Stacks.AlgebraicGeometry.Space.monoidalTensorSheafTensorIso ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T')
          ((Stacks.AlgebraicGeometry.Space.zariskiReadingFunctor T').obj ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS
          (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h₀)).obj (N₀)))
          ((Stacks.AlgebraicGeometry.Space.zariskiReadingFunctor T').obj ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS
          (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h₀)).obj (M₀)))).hom))

variable (h : T' ⟶ T) (N M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (yoneda.obj T)
    (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)) (hN : (Stacks.SheafOfModules.IsQuasicoherentOnSite N))
    (hM : (Stacks.SheafOfModules.IsQuasicoherentOnSite M))

/-- `CategoryTheory.comp_eq_comp_of_heq` at
`AlgebraicGeometry.Space.zariskiReadingTensorSquare_sheafTensor`: the third hypothesis of
`AlgebraicGeometry.Space.zariskiReadingPullbackTensorSquareUpperAux`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.zariskiReadingPullbackTensorSquareUpper_3Aux (h₀ : T' ⟶ T)
    (N₀ M₀ : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T))
    (hN₀ : (Stacks.SheafOfModules.IsQuasicoherentOnSite N₀)) (hM₀ : (Stacks.SheafOfModules.IsQuasicoherentOnSite M₀)) :
    type_of% (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => (Stacks.CategoryTheory.comp_eq_comp_of_heq
        (Stacks.AlgebraicGeometry.Space.zariskiReadingTensorSquare_sheafTensor h₀ N₀ M₀ hN₀ hM₀)
      a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Stacks.AlgebraicGeometry.Space.HypothesisOf₅_3
          (Stacks.AlgebraicGeometry.Space.zariskiReadingPullbackTensorSquareUpperAux h₀ N₀ M₀ hN₀ hM₀))) :=
  fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => (Stacks.CategoryTheory.comp_eq_comp_of_heq
      (Stacks.AlgebraicGeometry.Space.zariskiReadingTensorSquare_sheafTensor h₀ N₀ M₀ hN₀ hM₀)
    a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Stacks.AlgebraicGeometry.Space.HypothesisOf₅_3
        (Stacks.AlgebraicGeometry.Space.zariskiReadingPullbackTensorSquareUpperAux h₀ N₀ M₀ hN₀ hM₀))

/-- The hypothesis of an implication, as a proposition. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.HypothesisOf₁_1 {α1 β : Prop} (_ : α1 → β) : Prop := α1

/-- The fifth hypothesis of `AlgebraicGeometry.Space.zariskiReadingPullbackTensorSquareUpperAux`,
from `CategoryTheory.Iso.trans_trans_symm_hom_comp_hom`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.zariskiReadingPullbackTensorSquareUpper_5Aux (h₀ : T' ⟶ T)
    (N₀ M₀ : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T))
    (hN₀ : (Stacks.SheafOfModules.IsQuasicoherentOnSite N₀)) (hM₀ : (Stacks.SheafOfModules.IsQuasicoherentOnSite M₀)) :
    type_of% (fun hc => (Stacks.CategoryTheory.Iso.trans_trans_symm_hom_comp_hom _ _ _ hc : Stacks.AlgebraicGeometry.Space.HypothesisOf₅_5
        (Stacks.AlgebraicGeometry.Space.zariskiReadingPullbackTensorSquareUpperAux h₀ N₀ M₀ hN₀ hM₀))) :=
  fun hc => (Stacks.CategoryTheory.Iso.trans_trans_symm_hom_comp_hom _ _ _ hc : Stacks.AlgebraicGeometry.Space.HypothesisOf₅_5
      (Stacks.AlgebraicGeometry.Space.zariskiReadingPullbackTensorSquareUpperAux h₀ N₀ M₀ hN₀ hM₀))

/-- The hypothesis of
`AlgebraicGeometry.Space.zariskiReadingPullbackTensorSquareUpper_5Aux`: Stacks 03EL for the
morphism of represented spaces, read through the identity. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.zariskiReadingPullbackTensorSquareUpper_5_1 : Stacks.AlgebraicGeometry.Space.HypothesisOf₁_1
    (Stacks.AlgebraicGeometry.Space.zariskiReadingPullbackTensorSquareUpper_5Aux h N M hN hM) :=
  (Stacks.SheafOfModules.pullbackTensorIsoTransport_refl_hom
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h)) N M).symm

/-- Hypothesis 1 of `AlgebraicGeometry.Space.zariskiReadingPullbackTensorSquareUpperAux`:
the Zariski reading tensor isomorphism at `T` is the Zariski reading of the identification of
the monoidal product with the tensor product sheaf, followed by
`AlgebraicGeometry.Space.zariskiReadingTensorIso`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.zariskiReadingPullbackTensorSquareUpper_1 : Stacks.AlgebraicGeometry.Space.HypothesisOf₅_1
    (Stacks.AlgebraicGeometry.Space.zariskiReadingPullbackTensorSquareUpperAux h N M hN hM) :=
  Stacks.AlgebraicGeometry.Space.comp_monoidalTensorSheafTensorIso_hom _ _
/-- Hypothesis 2 of `AlgebraicGeometry.Space.zariskiReadingPullbackTensorSquareUpperAux`:
the same at `T'`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.zariskiReadingPullbackTensorSquareUpper_2 : Stacks.AlgebraicGeometry.Space.HypothesisOf₅_2
    (Stacks.AlgebraicGeometry.Space.zariskiReadingPullbackTensorSquareUpperAux h N M hN hM) :=
  Stacks.AlgebraicGeometry.Space.comp_monoidalTensorSheafTensorIso_hom _ _
/-- Hypothesis 3 of `AlgebraicGeometry.Space.zariskiReadingPullbackTensorSquareUpperAux`:
the monoidality square in the tensor product sheaf. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.zariskiReadingPullbackTensorSquareUpper_3 : Stacks.AlgebraicGeometry.Space.HypothesisOf₅_3
    (Stacks.AlgebraicGeometry.Space.zariskiReadingPullbackTensorSquareUpperAux h N M hN hM) :=
  Stacks.AlgebraicGeometry.Space.zariskiReadingPullbackTensorSquareUpper_3Aux h N M hN hM rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
      HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
/-- Hypothesis 4 of `AlgebraicGeometry.Space.zariskiReadingPullbackTensorSquareUpperAux`:
the naturality of the base change of the Zariski reading. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.zariskiReadingPullbackTensorSquareUpper_4 : Stacks.AlgebraicGeometry.Space.HypothesisOf₅_4
    (Stacks.AlgebraicGeometry.Space.zariskiReadingPullbackTensorSquareUpperAux h N M hN hM) :=
  (Stacks.AlgebraicGeometry.Space.zariskiReadingPullbackHom h).naturality _
/-- Hypothesis 5 of `AlgebraicGeometry.Space.zariskiReadingPullbackTensorSquareUpperAux`:
Stacks 03EL for the morphism of represented spaces in the two spellings. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.zariskiReadingPullbackTensorSquareUpper_5 : Stacks.AlgebraicGeometry.Space.HypothesisOf₅_5
    (Stacks.AlgebraicGeometry.Space.zariskiReadingPullbackTensorSquareUpperAux h N M hN hM) :=
  Stacks.AlgebraicGeometry.Space.zariskiReadingPullbackTensorSquareUpper_5Aux h N M hN hM
      (Stacks.AlgebraicGeometry.Space.zariskiReadingPullbackTensorSquareUpper_5_1 h N M hN hM)

/-- **The base change of the Zariski reading is monoidal on quasi-coherent modules**: the body of
`AlgebraicGeometry.Space.ZariskiReadingPullbackTensorSquare` holds for every `h : T' ⟶ T`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.zariskiReadingPullbackTensorSquare (h : T' ⟶ T) :
  ∀ (N M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (Stacks.AlgebraicGeometry.Space.yonedaSpace B S hS T).obj (Stacks.AlgebraicGeometry.Space.yonedaSpace B S hS T).property)
    (hN : (Stacks.SheafOfModules.IsQuasicoherentOnSite N)) (hM : (Stacks.SheafOfModules.IsQuasicoherentOnSite M)),
    Stacks.CategoryTheory.Functor.TensorPasteUpper
      (ℬ := ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T').Modules)
      (iℬ := Scheme.Modules.instCategory)
      (𝒞 := ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T).Modules)
      (i𝒞 := Scheme.Modules.instCategory)
      (D' := (MonoidalCategory.tensorObj (C := Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (yoneda.obj T)
          (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)) (N) (M)))
      (C' := (((Stacks.SheafOfModules.Tensor.sheafTensor
          ⟨((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T).presheaf,
        Presheaf.isSheaf_of_isSheaf_comp _ ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T).presheaf
          (forget₂ CommRingCat RingCat)
              ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T).ringCatSheaf.property⟩)).obj
              ((Stacks.AlgebraicGeometry.Space.zariskiReadingFunctor T).obj (N))).obj ((Stacks.AlgebraicGeometry.Space.zariskiReadingFunctor T).obj (M)))
      (Y₁ := (Scheme.Modules.pullback ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h)).obj
          ((Stacks.AlgebraicGeometry.Space.zariskiReadingFunctor T).obj (N)))
      (Y₂ := (Scheme.Modules.pullback ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h)).obj
          ((Stacks.AlgebraicGeometry.Space.zariskiReadingFunctor T).obj (M)))
      (W₁ := (Stacks.AlgebraicGeometry.Space.zariskiReadingFunctor T').obj ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS
          (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h)).obj (N)))
      (W₂ := (Stacks.AlgebraicGeometry.Space.zariskiReadingFunctor T').obj ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS
          (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h)).obj (M)))
      (GD' := (Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h)).obj
          ((MonoidalCategory.tensorObj (C := Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (yoneda.obj T)
          (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)) (N) (M))))
      (E' := (MonoidalCategory.tensorObj (C := Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (yoneda.obj T')
          (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T')) ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS
          (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h)).obj (N))
          ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h)).obj (M))))
      (Scheme.Modules.pullback ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h)) (Stacks.AlgebraicGeometry.Space.zariskiReadingFunctor T)
          (Stacks.AlgebraicGeometry.Space.zariskiReadingFunctor T') (Stacks.SheafOfModules.Tensor.sheafTensor
          ⟨((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T').presheaf,
        Presheaf.isSheaf_of_isSheaf_comp _ ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T').presheaf
          (forget₂ CommRingCat RingCat)
              ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T').ringCatSheaf.property⟩)
      ((Stacks.AlgebraicGeometry.Space.zariskiReadingTensorObjIso T (N) (M) hN hM).hom ≫
          (Stacks.AlgebraicGeometry.Space.monoidalTensorSheafTensorIso ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)
          ((Stacks.AlgebraicGeometry.Space.zariskiReadingFunctor T).obj (N)) ((Stacks.AlgebraicGeometry.Space.zariskiReadingFunctor T).obj (M))).hom)
          ((Stacks.RingedSpace.comparisonBifunctorIso
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h).toLRSHom.toShHom).hom.app
          ((Stacks.AlgebraicGeometry.Space.zariskiReadingFunctor T).obj (N), (Stacks.AlgebraicGeometry.Space.zariskiReadingFunctor T).obj (M)))
          ((Stacks.AlgebraicGeometry.Space.zariskiReadingPullbackHom h).app (N)) ((Stacks.AlgebraicGeometry.Space.zariskiReadingPullbackHom h).app (M))
          ((Stacks.AlgebraicGeometry.Space.zariskiReadingPullbackHom h).app ((MonoidalCategory.tensorObj
          (C := Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)) (N) (M))))
      (Stacks.AlgebraicGeometry.Space.modulePullbackTensorIso B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h) N M).hom
      ((Stacks.AlgebraicGeometry.Space.zariskiReadingTensorObjIso T' ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h)).obj
          (N)) ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h)).obj (M))
          (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS
          (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h) (N) hN)
          (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS
          (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h) (M) hM)).hom ≫
          (Stacks.AlgebraicGeometry.Space.monoidalTensorSheafTensorIso ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T')
          ((Stacks.AlgebraicGeometry.Space.zariskiReadingFunctor T').obj ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS
          (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h)).obj (N)))
          ((Stacks.AlgebraicGeometry.Space.zariskiReadingFunctor T').obj ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS
          (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS h)).obj (M)))).hom) := fun N M hN hM =>
  Stacks.AlgebraicGeometry.Space.zariskiReadingPullbackTensorSquareUpperAux h N M hN hM
      (Stacks.AlgebraicGeometry.Space.zariskiReadingPullbackTensorSquareUpper_1 h N M hN hM)
      (Stacks.AlgebraicGeometry.Space.zariskiReadingPullbackTensorSquareUpper_2 h N M hN hM)
    (Stacks.AlgebraicGeometry.Space.zariskiReadingPullbackTensorSquareUpper_3 h N M hN hM)
        (Stacks.AlgebraicGeometry.Space.zariskiReadingPullbackTensorSquareUpper_4 h N M hN hM)
        (Stacks.AlgebraicGeometry.Space.zariskiReadingPullbackTensorSquareUpper_5 h N M hN hM)

end AlgebraicGeometry.Space
