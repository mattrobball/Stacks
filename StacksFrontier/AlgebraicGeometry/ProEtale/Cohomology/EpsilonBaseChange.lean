module

public import StacksFrontier.AlgebraicGeometry.ProEtale.Cohomology.AbelianDerivedBaseChange
public import StacksFrontier.AlgebraicGeometry.ProEtale.Cohomology.DirectImageComparison
public import StacksFrontier.AlgebraicGeometry.ProEtale.Cohomology.ComparisonWithEtale
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.BaseChangeHorizontalMate
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.BaseChangeMapIsDerivedBaseChangeMap
public import StacksFrontier.CategoryTheory.Adjunction.MateCube
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.SetAbelianBaseChangeTransfer

/-!
# The pro-étale base change map at sheaves coming from the étale site

Let
```
X' --g'--> X
|f'        |f
v          v
Y' --g---> Y
```
be a commutative square of schemes. The base change maps `g⁻¹ f_* ⟶ f'_* (g')⁻¹` of abelian
sheaves on the small étale and on the small pro-étale sites are compared through the inverse
images `ε⁻¹` along the comparison morphisms `ε : X_proétale → X_étale`: the four faces of the
cube formed by the two base change squares and the comparison squares of `ε` are squares of
direct images along functors of sites, and the cube of direct images commutes. By the calculus of
mates (`CategoryTheory.mateEquiv_symm_vComp_eq_of_cube`) the cube of inverse images commutes,
which is the compatibility of the two base change maps with `ε⁻¹`.

## Main results

* `AlgebraicGeometry.ProEtale.epsilon_pushforwardCube`: the cube of direct images commutes.
* `AlgebraicGeometry.ProEtale.epsilon_baseChange_cube`: the two base change maps are compatible
  with `ε⁻¹`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TwoSquare
open Stacks.EtaleCohomology

universe u

namespace AlgebraicGeometry.ProEtale

section Squares

variable {Z W : Scheme.{u}} (h : Z ⟶ W)

/-- Viewing an étale `W`-scheme as a pro-étale one and base changing it along `h` is base
changing it and viewing it as a pro-étale `Z`-scheme, on the nose; so the square of direct images
`ε_* ⋙ h_{étale,*} = h_{proétale,*} ⋙ ε_*` is the identity. -/
abbrev _root_.Stacks.AlgebraicGeometry.ProEtale.epsilonDirectImageSquare :
    TwoSquare (Stacks.AlgebraicGeometry.ProEtale.epsilonDirectImage.{u, 0} Z) (Stacks.AlgebraicGeometry.ProEtale.proetaleAbelianDirectImage h)
      (etaleAbelianDirectImage.{u, 0} h) (Stacks.AlgebraicGeometry.ProEtale.epsilonDirectImage.{u, 0} W) :=
  𝟙 _

/-- The canonical map `ε⁻¹ h_{étale,*} ⟶ h_{proétale,*} ε⁻¹` of Stacks 09A6, the mate of the
square of direct images `AlgebraicGeometry.ProEtale.epsilonDirectImageSquare`. -/
abbrev _root_.Stacks.AlgebraicGeometry.ProEtale.epsilonDirectImageComparison :
    TwoSquare (etaleAbelianDirectImage.{u, 0} h) (Stacks.AlgebraicGeometry.ProEtale.epsilonInverseImage.{u, 0} Z)
      (Stacks.AlgebraicGeometry.ProEtale.epsilonInverseImage.{u, 0} W) (Stacks.AlgebraicGeometry.ProEtale.proetaleAbelianDirectImage h) :=
  (mateEquiv (Stacks.AlgebraicGeometry.ProEtale.epsilonAdjunction.{u, 0} Z) (Stacks.AlgebraicGeometry.ProEtale.epsilonAdjunction.{u, 0} W)).symm
    (Stacks.AlgebraicGeometry.ProEtale.epsilonDirectImageSquare h)

/-- The comparison `ε⁻¹ ⋙ h_{proétale}⁻¹ ⟶ h_{étale}⁻¹ ⋙ ε⁻¹` of inverse images: the
conjugate of the identity of the composite direct images. -/
abbrev _root_.Stacks.AlgebraicGeometry.ProEtale.epsilonInverseImageSquare :
    Stacks.AlgebraicGeometry.ProEtale.epsilonInverseImage.{u, 0} W ⋙ Stacks.AlgebraicGeometry.ProEtale.proetaleAbelianInverseImage h ⟶
      etaleAbelianInverseImage.{u, 0} h ⋙ Stacks.AlgebraicGeometry.ProEtale.epsilonInverseImage.{u, 0} Z :=
  (conjugateEquiv ((etaleAbelianInverseImageDirectImageAdj.{u, 0} h).comp
      (Stacks.AlgebraicGeometry.ProEtale.epsilonAdjunction.{u, 0} Z))
    ((Stacks.AlgebraicGeometry.ProEtale.epsilonAdjunction.{u, 0} W).comp (Stacks.AlgebraicGeometry.ProEtale.proetaleAbelianInverseImageAdjunction h))).symm
    (eqToHom rfl)

/-- The comparison `h_{étale}⁻¹ ⋙ ε⁻¹ ⟶ ε⁻¹ ⋙ h_{proétale}⁻¹`, the conjugate in the other
direction, inverse to `AlgebraicGeometry.ProEtale.epsilonInverseImageSquare`. -/
abbrev _root_.Stacks.AlgebraicGeometry.ProEtale.epsilonInverseImageSquareInv :
    etaleAbelianInverseImage.{u, 0} h ⋙ Stacks.AlgebraicGeometry.ProEtale.epsilonInverseImage.{u, 0} Z ⟶
      Stacks.AlgebraicGeometry.ProEtale.epsilonInverseImage.{u, 0} W ⋙ Stacks.AlgebraicGeometry.ProEtale.proetaleAbelianInverseImage h :=
  (conjugateEquiv ((Stacks.AlgebraicGeometry.ProEtale.epsilonAdjunction.{u, 0} W).comp (Stacks.AlgebraicGeometry.ProEtale.proetaleAbelianInverseImageAdjunction h))
    ((etaleAbelianInverseImageDirectImageAdj.{u, 0} h).comp
      (Stacks.AlgebraicGeometry.ProEtale.epsilonAdjunction.{u, 0} Z))).symm (eqToHom rfl)

/-- The comparison `ε⁻¹ ⋙ h_{proétale}⁻¹ ⟶ h_{étale}⁻¹ ⋙ ε⁻¹` of inverse images is an
isomorphism. -/
instance _root_.Stacks.AlgebraicGeometry.ProEtale.isIso_epsilonInverseImageSquare : IsIso (Stacks.AlgebraicGeometry.ProEtale.epsilonInverseImageSquare h) :=
  @conjugateEquiv_symm_iso _ _ _ _ _ _ _ _ _ _ _ (IsIso.id _)

/-- The comparison `h_{étale}⁻¹ ⋙ ε⁻¹ ⟶ ε⁻¹ ⋙ h_{proétale}⁻¹` of inverse images is an
isomorphism. -/
instance _root_.Stacks.AlgebraicGeometry.ProEtale.isIso_epsilonInverseImageSquareInv : IsIso (Stacks.AlgebraicGeometry.ProEtale.epsilonInverseImageSquareInv h) :=
  @conjugateEquiv_symm_iso _ _ _ _ _ _ _ _ _ _ _ (IsIso.id _)

/-- The square of direct images `ε_* ⋙ h_{étale,*} = h_{proétale,*} ⋙ ε_*` is an isomorphism. -/
instance _root_.Stacks.AlgebraicGeometry.ProEtale.isIso_epsilonDirectImageSquare : IsIso (Stacks.AlgebraicGeometry.ProEtale.epsilonDirectImageSquare h) :=
  IsIso.id _

end Squares

section Comparison

/-- A morphism `L A ⟶ B` into an object of the essential image of a fully faithful left adjoint
`L` is invertible as soon as its image under the right adjoint is. -/
theorem _root_.Stacks.AlgebraicGeometry.ProEtale.isIso_of_isIso_map_of_mem_essImage {C D : Type*} [Category* C] [Category* D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) [IsIso adj.unit] {A : C} {B : D} (φ : L.obj A ⟶ B)
    (hB : L.essImage B) (hφ : IsIso (R.map φ)) : IsIso φ := by
  have hff := adj.fullyFaithfulLOfIsIsoUnit
  have : L.Full := hff.full
  have : L.Faithful := hff.faithful
  have : IsIso (adj.counit.app B) := adj.isIso_counit_app_iff_mem_essImage.2 hB
  have : IsIso (adj.counit.app (L.obj A)) :=
    adj.isIso_counit_app_iff_mem_essImage.2 (L.obj_mem_essImage A)
  have e := adj.counit.naturality φ
  have : IsIso (adj.counit.app (L.obj A) ≫ φ) := by
    rw [← show (R ⋙ L).map φ ≫ adj.counit.app B = adj.counit.app (L.obj A) ≫ φ from e,
      Functor.comp_map]
    infer_instance
  exact IsIso.of_isIso_comp_left (adj.counit.app (L.obj A)) φ

variable {Z W : Scheme.{u}} (h : Z ⟶ W) [QuasiCompact h] [QuasiSeparated h]

/-- **Stacks 09A6 (1) for abelian sheaves, the canonical map**: for `h` quasi-compact and
quasi-separated, the canonical map `ε⁻¹ h_{étale,*} ⟶ h_{proétale,*} ε⁻¹` is invertible. -/
instance _root_.Stacks.AlgebraicGeometry.ProEtale.isIso_epsilonDirectImageComparison :
    IsIso (Stacks.AlgebraicGeometry.ProEtale.epsilonDirectImageComparison h) := by
  have : ∀ c, IsIso ((Stacks.AlgebraicGeometry.ProEtale.epsilonDirectImageComparison h).app c) := fun c =>
    Stacks.AlgebraicGeometry.ProEtale.isIso_of_isIso_map_of_mem_essImage (Stacks.AlgebraicGeometry.ProEtale.epsilonAdjunction.{u, 0} W) _
      (Stacks.AlgebraicGeometry.ProEtale.epsilonInverseImage_essImage_proetaleDirectImage.{u, 0} h c)
      (Stacks.CategoryTheory.isIso_map_mateEquiv_symm_app_of_isIso_unit (Stacks.AlgebraicGeometry.ProEtale.epsilonAdjunction.{u, 0} Z)
        (Stacks.AlgebraicGeometry.ProEtale.epsilonAdjunction.{u, 0} W) (Stacks.AlgebraicGeometry.ProEtale.epsilonDirectImageSquare h) c)
  exact NatIso.isIso_of_isIso_app _

end Comparison

section Cube

variable {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y) (g : Y' ⟶ Y) (g' : X' ⟶ X) (f' : X' ⟶ Y')
  (h : g' ≫ f = f' ≫ g)

/-- The identification of the two composite base change functors `Y_étale ⥤ X'_étale` around
the square. -/
def _root_.Stacks.AlgebraicGeometry.ProEtale.etaleBaseChangeCompSquareIso :
    Stacks.EtaleCohomology.smallEtaleBaseChange f ⋙ Stacks.EtaleCohomology.smallEtaleBaseChange g' ≅
      Stacks.EtaleCohomology.smallEtaleBaseChange g ⋙
        Stacks.EtaleCohomology.smallEtaleBaseChange f' :=
  (smallEtaleBaseChangeComp' g' f (g' ≫ f) rfl).symm ≪≫ smallEtaleBaseChangeComp' f' g (g' ≫ f) h

/-- The identification of the two composite base change functors `Y_proétale ⥤ X'_proétale`
around the square. -/
def _root_.Stacks.AlgebraicGeometry.ProEtale.proetaleBaseChangeCompSquareIso :
    Stacks.AlgebraicGeometry.Scheme.proetaleBaseChange f ⋙ Stacks.AlgebraicGeometry.Scheme.proetaleBaseChange g' ≅
      Stacks.AlgebraicGeometry.Scheme.proetaleBaseChange g ⋙ Stacks.AlgebraicGeometry.Scheme.proetaleBaseChange f' :=
  Stacks.AlgebraicGeometry.Scheme.proetaleBaseChangeCompIso g' f ≪≫ eqToIso (congrArg Stacks.AlgebraicGeometry.Scheme.proetaleBaseChange h) ≪≫
    (Stacks.AlgebraicGeometry.Scheme.proetaleBaseChangeCompIso f' g).symm

/-- For `p = q`, the image under `Z.etaleToProetale` of the components at `U` of the
identifications of étale base change functors along `p = q` and `q = q` composes to the component
at `U` of the identification of pro-étale base change functors along `p = q`. -/
theorem _root_.Stacks.AlgebraicGeometry.ProEtale.etaleToProetale_map_eqToHom_app_comp {Z W : Scheme.{u}} {p q : Z ⟶ W} (hpq : p = q)
    (hqq : q = q) (U : W.Etale) :
    (Stacks.AlgebraicGeometry.Scheme.etaleToProetale Z).map
        ((eqToHom (congrArg Stacks.EtaleCohomology.smallEtaleBaseChange hpq)).app U) ≫
      (Stacks.AlgebraicGeometry.Scheme.etaleToProetale Z).map
        ((eqToHom (congrArg Stacks.EtaleCohomology.smallEtaleBaseChange hqq)).app U) =
      (eqToHom (congrArg Stacks.AlgebraicGeometry.Scheme.proetaleBaseChange hpq)).app ((Stacks.AlgebraicGeometry.Scheme.etaleToProetale W).obj U) := by
  subst hpq
  simp only [eqToHom_refl, NatTrans.id_app]
  rw [(Stacks.AlgebraicGeometry.Scheme.etaleToProetale Z).map_id]
  exact Category.id_comp _

/-- **The cube of functors of sites commutes**: on the étale objects of `Y`, the identification
of the composite pro-étale base changes is the identification of the composite étale ones. -/
theorem _root_.Stacks.AlgebraicGeometry.ProEtale.epsilon_siteCore (U : Y.Etale) :
    (Stacks.AlgebraicGeometry.ProEtale.proetaleBaseChangeCompSquareIso f g g' f' h).inv.app ((Stacks.AlgebraicGeometry.Scheme.etaleToProetale Y).obj U) =
      (Stacks.AlgebraicGeometry.Scheme.etaleToProetale X').map ((Stacks.AlgebraicGeometry.ProEtale.etaleBaseChangeCompSquareIso f g g' f' h).inv.app U) := by
  simp only [Stacks.AlgebraicGeometry.ProEtale.proetaleBaseChangeCompSquareIso, Stacks.AlgebraicGeometry.ProEtale.etaleBaseChangeCompSquareIso, Iso.trans_inv,
    Iso.symm_inv, NatTrans.comp_app, Functor.map_comp, smallEtaleBaseChangeComp', Iso.trans_hom,
    eqToIso.inv, eqToIso.hom, Category.assoc]
  rw [← Stacks.AlgebraicGeometry.ProEtale.etaleToProetale_map_eqToHom_app_comp (p := f' ≫ g) (q := g' ≫ f) h.symm rfl U]
  exact congrArg ((Stacks.AlgebraicGeometry.Scheme.proetaleBaseChangeCompIso f' g).hom.app ((Stacks.AlgebraicGeometry.Scheme.etaleToProetale Y).obj U) ≫ ·)
    (Category.assoc _ _ _)

/-- **The cube of direct images commutes.** -/
theorem _root_.Stacks.AlgebraicGeometry.ProEtale.epsilon_pushforwardCube :
    TwoSquare.mk _ _ _ _ (Stacks.AlgebraicGeometry.ProEtale.proetaleAbelianDirectImageSquare f g f' g' h.symm).hom ≫ₕ
        Stacks.AlgebraicGeometry.ProEtale.epsilonDirectImageSquare f =
      ((Stacks.AlgebraicGeometry.ProEtale.epsilonDirectImageSquare f' ≫ₕ abelianDirectImageSquare f g g' f' h).whiskerBottom
        (𝟙 _)).whiskerTop (𝟙 _) := by
  ext M : 3
  refine NatTrans.ext (funext fun U => ?_)
  change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ M.obj.map _ ≫ 𝟙 _ =
    𝟙 _ ≫ ((𝟙 _ ≫ ((𝟙 _ ≫ M.obj.map _) ≫ (M.obj.map _ ≫ 𝟙 _)) ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _)
  simp only [Category.id_comp, Category.comp_id]
  refine (congrArg M.obj.map ?_).trans (M.obj.map_comp _ _)
  exact congrArg Quiver.Hom.op ((Stacks.AlgebraicGeometry.ProEtale.epsilon_siteCore f g g' f' h U.unop).trans
    ((Stacks.AlgebraicGeometry.Scheme.etaleToProetale X').map_comp _ _))

/-- **The cube of inverse images commutes**: the base change of the canonical map of
Stacks 09A6 for `f` along the pro-étale base change map is the étale base change map followed
by the canonical map for `f'`, read through the comparisons of `ε⁻¹` with the inverse images. -/
theorem _root_.Stacks.AlgebraicGeometry.ProEtale.epsilon_mateCube :
    Stacks.AlgebraicGeometry.ProEtale.epsilonDirectImageComparison f ≫ᵥ
        (mateEquiv (Stacks.AlgebraicGeometry.ProEtale.proetaleAbelianInverseImageAdjunction g')
          (Stacks.AlgebraicGeometry.ProEtale.proetaleAbelianInverseImageAdjunction g)).symm
          (TwoSquare.mk _ _ _ _ (Stacks.AlgebraicGeometry.ProEtale.proetaleAbelianDirectImageSquare f g f' g' h.symm).hom) =
      (((mateEquiv (etaleAbelianInverseImageDirectImageAdj.{u, 0} g')
          (etaleAbelianInverseImageDirectImageAdj.{u, 0} g)).symm
            (abelianDirectImageSquare f g g' f' h) ≫ᵥ
          Stacks.AlgebraicGeometry.ProEtale.epsilonDirectImageComparison f').whiskerRight (Stacks.AlgebraicGeometry.ProEtale.epsilonInverseImageSquare g)).whiskerLeft
        (Stacks.AlgebraicGeometry.ProEtale.epsilonInverseImageSquareInv g') := by
  refine Stacks.CategoryTheory.mateEquiv_symm_vComp_eq_of_cube (Stacks.AlgebraicGeometry.ProEtale.epsilonAdjunction.{u, 0} X) (Stacks.AlgebraicGeometry.ProEtale.epsilonAdjunction.{u, 0} Y)
    (Stacks.AlgebraicGeometry.ProEtale.epsilonAdjunction.{u, 0} X') (Stacks.AlgebraicGeometry.ProEtale.epsilonAdjunction.{u, 0} Y')
    (Stacks.AlgebraicGeometry.ProEtale.proetaleAbelianInverseImageAdjunction g') (Stacks.AlgebraicGeometry.ProEtale.proetaleAbelianInverseImageAdjunction g)
    (etaleAbelianInverseImageDirectImageAdj.{u, 0} g')
    (etaleAbelianInverseImageDirectImageAdj.{u, 0} g)
    _ _ _ _ _ _ ?_
  dsimp only [Stacks.AlgebraicGeometry.ProEtale.epsilonInverseImageSquare, Stacks.AlgebraicGeometry.ProEtale.epsilonInverseImageSquareInv]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact Stacks.AlgebraicGeometry.ProEtale.epsilon_pushforwardCube f g g' f' h

/-- **The étale and pro-étale base change maps are compatible with `ε⁻¹`**, at an abelian sheaf
`c` on `X_étale`. -/
theorem _root_.Stacks.AlgebraicGeometry.ProEtale.epsilon_baseChange_cube [QuasiCompact f'] [QuasiSeparated f']
    (c : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    (Stacks.AlgebraicGeometry.ProEtale.epsilonInverseImageSquare g).app ((etaleAbelianDirectImage.{u, 0} f).obj c) ≫
        (Stacks.AlgebraicGeometry.ProEtale.epsilonInverseImage.{u, 0} Y').map ((etaleAbelianBaseChange.{u, 0} f g g' f' h).app c) =
      (Stacks.AlgebraicGeometry.ProEtale.proetaleAbelianInverseImage g).map ((Stacks.AlgebraicGeometry.ProEtale.epsilonDirectImageComparison f).app c) ≫
        (Stacks.AlgebraicGeometry.ProEtale.proetaleAbelianBaseChange f g f' g' h.symm).app ((Stacks.AlgebraicGeometry.ProEtale.epsilonInverseImage.{u, 0} X).obj c) ≫
        (Stacks.AlgebraicGeometry.ProEtale.proetaleAbelianDirectImage f').map ((inv (Stacks.AlgebraicGeometry.ProEtale.epsilonInverseImageSquareInv g')).app c) ≫
        (inv (Stacks.AlgebraicGeometry.ProEtale.epsilonDirectImageComparison f')).app
          ((etaleAbelianInverseImage.{u, 0} g').obj c) := by
  have e := congrArg (fun t => t.app c) (Stacks.AlgebraicGeometry.ProEtale.epsilon_mateCube f g g' f' h)
  simp only [vComp_app, TwoSquare.whiskerLeft_app, TwoSquare.whiskerRight_app,
    Functor.comp_obj] at e
  rw [etaleAbelianBaseChange_eq_mateEquiv_symm_directImageCompIso f g g' f' h (g' ≫ f) rfl h,
    NatIso.isIso_inv_app, NatIso.isIso_inv_app]
  rw [Functor.map_inv]
  have e' := e =≫ (inv ((Stacks.AlgebraicGeometry.ProEtale.proetaleAbelianDirectImage f').map
      ((Stacks.AlgebraicGeometry.ProEtale.epsilonInverseImageSquareInv g').app c)) ≫
    inv ((Stacks.AlgebraicGeometry.ProEtale.epsilonDirectImageComparison f').app
      ((etaleAbelianInverseImage.{u, 0} g').obj c)))
  simp only [Category.assoc, IsIso.hom_inv_id_assoc, IsIso.hom_inv_id, Category.comp_id] at e'
  exact e'.symm

end Cube

end AlgebraicGeometry.ProEtale

end
