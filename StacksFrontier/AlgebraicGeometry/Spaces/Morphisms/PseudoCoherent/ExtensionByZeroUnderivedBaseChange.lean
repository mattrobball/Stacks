module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedToposPullbackModulesCompConjugate
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackStalkMateComp
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedToposPushforwardIsoSections
public import StacksFrontier.AlgebraicGeometry.Spaces.ModuleEtaleBaseChangeHFace
public import StacksFrontier.AlgebraicGeometry.Spaces.ModulePullbackSpellingBridge
public import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.PseudoCoherent.ExtensionByZeroBaseChangeComparison
public import StacksFrontier.CategoryTheory.Adjunction.MateTransportedAdjunctions
public import StacksFrontier.CategoryTheory.Sites.RingedLocalization.RingedToposHomModulesCompare

/-!
# The underived base change map for extension by zero

Let

```
T' --u'--> T
|t'        |t
v          v
U  --u-->  Z
```

be a cartesian square of algebraic spaces with `u` étale.  The base change map
`u'_!(t'^*F) ⟶ t^*(u_!F)` of sheaves of modules — the inverse mate, under the adjunctions of
extension by zero, of the identification `u^* ⋙ t'^* ≅ t^* ⋙ u'^*` built from the compositors of
the inverse images of the small étale ringed topoi — is an isomorphism.

## Main definitions

* `AlgebraicGeometry.Space.extensionByZeroBaseChangeModules`: the base change map
  `u'_!(t'^*F) ⟶ t^*(u_!F)` for extension by zero.

## Main results

* `AlgebraicGeometry.Space.isIso_extensionByZeroBaseChangeModules`: for a cartesian square with
  `u` étale, the base change map for extension by zero is an isomorphism.
* `AlgebraicGeometry.Space.modulePullbackAdjunction_eq_transport`: the adjunction of Stacks 03D7 of
  the modules development is that of the morphism of small étale ringed topoi, transported along
  the identifications of the two spellings of the inverse and direct images.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory

open _root_.CategoryTheory.Functor

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E] {F : Type u₄} [Category.{v₄} F]

/-- Two base change squares of direct images that are built from the same composition
comparisons `ca`, `cb` and comparisons `τa = Ta`, `τb = Tb`, and that differ only by renamings of
their functors along equalities, are related by those renamings. -/
theorem _root_.Stacks.CategoryTheory.baseChangeSquare_eq_of_eqToIso {Fu' Mu' : D ⥤ C} {Ft Mt : C ⥤ E} {Ft' Mt' : D ⥤ F}
    {Fu Mu : F ⥤ E} {Fa Ma Fb Mb Fca Fcb : D ⥤ E}
    (κu' : Fu' ≅ Mu') (κt : Ft ≅ Mt) (κt' : Ft' ≅ Mt') (κu : Fu ≅ Mu)
    (eu' : Fu' = Mu') (et : Ft = Mt) (et' : Ft' = Mt') (eu : Fu = Mu)
    (hu' : κu' = eqToIso eu') (ht : κt = eqToIso et) (ht' : κt' = eqToIso et')
    (hu : κu = eqToIso eu) (ea : Fa = Ma) (eb : Fb = Mb)
    (τa Ta : Fca ≅ Fa) (τb Tb : Fcb ≅ Fb) (hτa : τa = Ta) (hτb : τb = Tb)
    (ca : Fca ≅ Fu' ⋙ Ft) (cb : Fcb ≅ Ft' ⋙ Fu) (ma : Mu' ⋙ Mt = Fu' ⋙ Ft)
    (mb : Mt' ⋙ Mu = Ft' ⋙ Fu) (eF : Fa = Fb) (eM : Ma = Mb) :
    (τa.symm ≪≫ ca).inv ≫ eqToHom eF ≫ (τb.symm ≪≫ cb).hom =
      whiskerLeft Fu' κt.hom ≫ whiskerRight κu'.hom Mt ≫
        ((eqToIso ma ≪≫ ca.symm ≪≫ Ta ≪≫ eqToIso ea).hom ≫ eqToHom eM ≫
          (eqToIso mb ≪≫ cb.symm ≪≫ Tb ≪≫ eqToIso eb).inv) ≫
        whiskerLeft Mt' κu.inv ≫ whiskerRight κt'.inv Fu := by
  subst hu' ht ht' hu hτa hτb eu' et et' eu ea eb eF
  ext X
  simp

section Conjugates

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  {L₁ L₂ L₃ L₄ : A ⥤ B} {R₁ R₂ R₃ R₄ : B ⥤ A}

/-- The conjugate of a composite of three transformations of left adjoints, from the conjugates
of the factors. -/
theorem _root_.Stacks.CategoryTheory.conjugateEquiv_comp_comp_eq (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₃ : L₃ ⊣ R₃)
    (adj₄ : L₄ ⊣ R₄) (a : L₄ ⟶ L₃) (b : L₃ ⟶ L₂) (c : L₂ ⟶ L₁) {x : R₁ ⟶ R₂} {y : R₂ ⟶ R₃}
    {z : R₃ ⟶ R₄} (hc : conjugateEquiv adj₁ adj₂ c = x) (hb : conjugateEquiv adj₂ adj₃ b = y)
    (ha : conjugateEquiv adj₃ adj₄ a = z) :
    conjugateEquiv adj₁ adj₄ (a ≫ b ≫ c) = x ≫ y ≫ z := by
  rw [← hc, ← hb, ← ha, conjugateEquiv_comp, conjugateEquiv_comp, Category.assoc]

end Conjugates

section IteratedMates

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  {C : Type u₃} [Category.{v₃} C] {D : Type u₄} [Category.{v₄} D]
  {F₁ : A ⥤ C} {U₁ : C ⥤ A} {F₂ : B ⥤ D} {U₂ : D ⥤ B}
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C}

/-- **A mate is invertible when its own mate is the inverse mate of an invertible 2-cell.** For a
square of four left adjoints, the mate of `α` across `L₁ ⊣ R₁`, `L₂ ⊣ R₂` is invertible as soon as
the conjugate of `α` is a 2-cell `π` whose inverse mate across `F₂ ⊣ U₂`, `F₁ ⊣ U₁` is
invertible. -/
theorem _root_.Stacks.CategoryTheory.isIso_mateEquiv_natTrans_of_conjugateEquiv_eq (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (adj₃ : F₁ ⊣ U₁) (adj₄ : F₂ ⊣ U₂) (α : TwoSquare F₁ L₁ L₂ F₂) (π : U₂ ⋙ R₁ ⟶ R₂ ⋙ U₁)
    (h : conjugateEquiv (adj₁.comp adj₄) (adj₃.comp adj₂) α = π)
    (hπ : IsIso ((mateEquiv adj₄ adj₃).symm (TwoSquare.mk _ _ _ _ π))) :
    IsIso (mateEquiv adj₁ adj₂ α) := by
  have key : mateEquiv adj₁ adj₂ α = (mateEquiv adj₄ adj₃).symm (TwoSquare.mk _ _ _ _ π) := by
    rw [Equiv.eq_symm_apply]
    ext X
    rw [← h, ← iterated_mateEquiv_conjugateEquiv]
  rw [key]
  exact hπ

end IteratedMates

end CategoryTheory

namespace AlgebraicGeometry.RingedToposHom

open Stacks.Sheaves.RingedToposModules

universe v₁ u₁ w₁ v₂ u₂ w₂

variable {X : Stacks.AlgebraicGeometry.RingedSite.{u₁, v₁, w₁}} {Y : Stacks.AlgebraicGeometry.RingedSite.{u₂, v₂, w₂}}
  [X.J.HasSheafCompose (forget RingCat.{w₁})]
  [Y.J.HasSheafCompose (forget RingCat.{w₂})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w₁} RingCat.{w₁})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w₂} RingCat.{w₂})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w₁})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w₂})]

/-- The transport of the direct image of sheaves of modules along an equality of four-field
morphisms of ringed topoi is, on underlying sheaves of sets, the transport along the equality of
their underlying morphisms of topoi. -/
theorem
  _root_.Stacks.Sheaves.RingedToposModules.moduleSheafFunctor_map_eqToIso_pushforwardModules_hom_app
    {ψ ψ' : Stacks.Sheaves.RingedToposModules.RingedToposHom X Y} (h : ψ = ψ')
    (ht : ψ.toToposHom = ψ'.toToposHom)
    (N : SheafOfModules.{w₁} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)) :
    (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.SheafOfModules.Tensor.ringSheaf Y.O)).map
        ((eqToIso (congrArg (fun φ : Stacks.Sheaves.RingedToposModules.RingedToposHom X Y ↦
          Stacks.Sheaves.RingedToposModules.pushforwardModules φ) h)).hom.app N) =
      eqToHom (congrArg (fun T : Stacks.MorphismOfTopoi X.Topos Y.Topos ↦
        T.pushforward.obj (Stacks.CategoryTheory.Sheaf.moduleSheaf (Stacks.SheafOfModules.Tensor.ringSheaf X.O) N))
          ht) := by
  subst h
  exact (moduleSheafFunctor_map_eqToIso_hom_app rfl N).trans (eqToHom_refl _ _)

/-- The transport of the direct image of sheaves of modules along the equality of the two
four-field readings of a morphism of ringed topoi is the identity on underlying sheaves of sets. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedToposHom.moduleSheafFunctor_map_eqToIso_toModulesHom_eq_hom_app (f : Stacks.AlgebraicGeometry.RingedToposHom X Y)
    (N : SheafOfModules.{w₁} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)) :
    (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.SheafOfModules.Tensor.ringSheaf Y.O)).map
        ((eqToIso (congrArg (fun φ : Stacks.Sheaves.RingedToposModules.RingedToposHom X Y ↦
          Stacks.Sheaves.RingedToposModules.pushforwardModules φ)
            f.toModulesHom_eq_toRingedToposModulesHom)).hom.app N) =
      𝟙 (f.toToposHom.pushforward.obj
        (Stacks.CategoryTheory.Sheaf.moduleSheaf (Stacks.SheafOfModules.Tensor.ringSheaf X.O) N)) :=
  (moduleSheafFunctor_map_eqToIso_pushforwardModules_hom_app
    f.toModulesHom_eq_toRingedToposModulesHom rfl N).trans (eqToHom_refl _ _)

/-- The direct images of sheaves of modules attached to the two four-field readings of a morphism
of ringed topoi are identified with that of the morphism itself in two ways — through the equality
of the two readings, and directly — and the two agree. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedToposHom.eqToIso_trans_pushforwardModulesIso (f : Stacks.AlgebraicGeometry.RingedToposHom X Y) :
    eqToIso (congrArg (fun ψ : Stacks.Sheaves.RingedToposModules.RingedToposHom X Y ↦
          Stacks.Sheaves.RingedToposModules.pushforwardModules ψ)
          f.toModulesHom_eq_toRingedToposModulesHom) ≪≫ f.pushforwardModulesIso =
      f.toModulesPushforwardIso := by
  apply Iso.ext
  apply NatTrans.ext
  funext N
  apply hom_ext_moduleSheafFunctor
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.map_comp,
    Stacks.AlgebraicGeometry.RingedToposHom.moduleSheafFunctor_map_pushforwardModulesIso,
    Stacks.AlgebraicGeometry.RingedToposHom.moduleSheafFunctor_map_eqToIso_toModulesHom_eq_hom_app,
    Stacks.AlgebraicGeometry.RingedToposHom.moduleSheafFunctor_map_toModulesPushforwardIso_hom_app_eq_id]
  change 𝟙 (f.toToposHom.pushforward.obj
      (Stacks.CategoryTheory.Sheaf.moduleSheaf (Stacks.SheafOfModules.Tensor.ringSheaf X.O) N)) ≫
    𝟙 (f.toToposHom.pushforward.obj
      (Stacks.CategoryTheory.Sheaf.moduleSheaf (Stacks.SheafOfModules.Tensor.ringSheaf X.O) N)) = 𝟙 _
  exact Category.id_comp _

/-- A 2-isomorphism of morphisms of ringed topoi and the transport of the direct image of sheaves
of modules along its underlying isomorphism of direct images give the same comparison of direct
images of sheaves of modules. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedToposHom.TwoIso.pushforwardModulesIso_eq_pushforwardModulesIsoOfNatIso {φ ψ : Stacks.AlgebraicGeometry.RingedToposHom X Y}
    (t : Stacks.AlgebraicGeometry.RingedToposHom.TwoIso φ ψ)
    (he : φ.fSharpRing ≫ Stacks.Sheaves.ToposPullback.pullbackRingSheafMapOfNatTrans Y.J
      ((Stacks.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O) t.e.hom = ψ.fSharpRing) :
    t.pushforwardModulesIso = Stacks.AlgebraicGeometry.RingedToposHom.pushforwardModulesIsoOfNatIso φ ψ t.e he :=
  Iso.ext (NatTrans.ext (funext fun _ ↦ hom_ext_moduleSheafFunctor rfl))

end AlgebraicGeometry.RingedToposHom

namespace AlgebraicGeometry.Space

universe u

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Spelling

variable {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}

/-- The four-field morphism of ringed topoi underlying the derived pullback is that of the modules
development. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom_toModulesHom_eq (f : X ⟶ Y) :
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).toModulesHom = Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B S hS f :=
  Stacks.AlgebraicGeometry.RingedToposHom.toModulesHom_eq_toRingedToposModulesHom.{u, u + 1, u, u, u + 1, u} _

/-- The adjunction of Stacks 03D7 of a four-field morphism of small étale ringed topoi, with its
right adjoint renamed along `β`, transported along an equality of four-field morphisms. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.pullbackAdjPushforwardModules_ofNatIsoRight_eq
    {φ φ' : Stacks.Sheaves.RingedToposModules.RingedToposHom (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS X)
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y)} (h : φ = φ')
    {R₀ R : SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.ringedToposStructureRingSheaf B S hS X) ⥤
      SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.ringedToposStructureRingSheaf B S hS Y)}
    (α : Stacks.Sheaves.RingedToposModules.pushforwardModules.{u, u, u, u + 1, u, u + 1} φ ≅ R₀)
    (β : Stacks.Sheaves.RingedToposModules.pushforwardModules.{u, u, u, u + 1, u, u + 1} φ' ≅ R) :
    (Stacks.Sheaves.RingedToposModules.pullbackAdjPushforwardModules φ').ofNatIsoRight β =
      (((Stacks.Sheaves.RingedToposModules.pullbackAdjPushforwardModules φ).ofNatIsoRight
          α).ofNatIsoLeft (eqToIso (congrArg
            (fun ψ : Stacks.Sheaves.RingedToposModules.RingedToposHom
            (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS X) (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y) ↦ ψ.pullbackModules)
              h))).ofNatIsoRight
        (α.symm ≪≫ eqToIso (congrArg (fun ψ : Stacks.Sheaves.RingedToposModules.RingedToposHom
            (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS X) (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y) ↦
              Stacks.Sheaves.RingedToposModules.pushforwardModules.{u, u, u, u + 1, u, u + 1} ψ)
                h) ≪≫ β) := by
  subst h
  apply Adjunction.ext
  ext M
  simp

/-- The two spellings of the inverse image of modules along a morphism of algebraic spaces. -/
def _root_.Stacks.AlgebraicGeometry.Space.smallEtaleToposPullbackSpellingIso (f : X ⟶ Y) :
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).toModulesHom.pullbackModules ≅ Stacks.AlgebraicGeometry.Space.modulePullback B S hS f :=
  eqToIso (congrArg (fun ψ : Stacks.Sheaves.RingedToposModules.RingedToposHom
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS X) (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y) ↦ ψ.pullbackModules)
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom_toModulesHom_eq f))

/-- The two spellings of the direct image of modules along a morphism of algebraic spaces. -/
def _root_.Stacks.AlgebraicGeometry.Space.smallEtaleToposPushforwardSpellingIso (f : X ⟶ Y) :=
  (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).toModulesPushforwardIso.symm ≪≫
    eqToIso (congrArg (fun ψ : Stacks.Sheaves.RingedToposModules.RingedToposHom
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS X) (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y) ↦
        Stacks.Sheaves.RingedToposModules.pushforwardModules.{u, u, u, u + 1, u, u + 1} ψ)
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom_toModulesHom_eq f)) ≪≫ Stacks.AlgebraicGeometry.Space.modulePushforwardIso B S hS f

/-- The identification of the two spellings of the direct image of modules, unfolded. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.smallEtaleToposPushforwardSpellingIso_eq_trans (f : X ⟶ Y) :
    Stacks.AlgebraicGeometry.Space.smallEtaleToposPushforwardSpellingIso f =
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).toModulesPushforwardIso.symm ≪≫
        ((eqToIso (congrArg (fun ψ : Stacks.Sheaves.RingedToposModules.RingedToposHom
            (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS X) (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y) ↦
              Stacks.Sheaves.RingedToposModules.pushforwardModules.{u, u, u, u + 1, u, u + 1} ψ)
            (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).toModulesHom_eq_toRingedToposModulesHom)) ≪≫
          ((Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).pushforwardModulesIso ≪≫
            Stacks.AlgebraicGeometry.Space.pushforwardModulesIsoModulePushforward B S hS f)) := rfl

private theorem _root_.Stacks.AlgebraicGeometry.Space.smallEtaleToposPushforwardSpellingIso_eq_aux₁ (f : X ⟶ Y) :
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).toModulesPushforwardIso.symm ≪≫
        ((eqToIso (congrArg (fun ψ : Stacks.Sheaves.RingedToposModules.RingedToposHom
            (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS X) (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y) ↦
              Stacks.Sheaves.RingedToposModules.pushforwardModules.{u, u, u, u + 1, u, u + 1} ψ)
            (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).toModulesHom_eq_toRingedToposModulesHom)) ≪≫
          ((Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).pushforwardModulesIso ≪≫
            Stacks.AlgebraicGeometry.Space.pushforwardModulesIsoModulePushforward B S hS f)) =
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).toModulesPushforwardIso.symm ≪≫
        (((eqToIso (congrArg (fun ψ : Stacks.Sheaves.RingedToposModules.RingedToposHom
            (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS X) (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y) ↦
              Stacks.Sheaves.RingedToposModules.pushforwardModules.{u, u, u, u + 1, u, u + 1} ψ)
            (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).toModulesHom_eq_toRingedToposModulesHom)) ≪≫
          (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).pushforwardModulesIso) ≪≫
          Stacks.AlgebraicGeometry.Space.pushforwardModulesIsoModulePushforward B S hS f) :=
  congrArg ((Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).toModulesPushforwardIso.symm ≪≫ ·)
    (Iso.trans_assoc _ _ _).symm

private theorem _root_.Stacks.AlgebraicGeometry.Space.smallEtaleToposPushforwardSpellingIso_eq_aux₂ (f : X ⟶ Y) :
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).toModulesPushforwardIso.symm ≪≫
        (((eqToIso (congrArg (fun ψ : Stacks.Sheaves.RingedToposModules.RingedToposHom
            (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS X) (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y) ↦
              Stacks.Sheaves.RingedToposModules.pushforwardModules.{u, u, u, u + 1, u, u + 1} ψ)
            (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).toModulesHom_eq_toRingedToposModulesHom)) ≪≫
          (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).pushforwardModulesIso) ≪≫
          Stacks.AlgebraicGeometry.Space.pushforwardModulesIsoModulePushforward B S hS f) =
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).toModulesPushforwardIso.symm ≪≫
        ((Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).toModulesPushforwardIso ≪≫
          Stacks.AlgebraicGeometry.Space.pushforwardModulesIsoModulePushforward B S hS f) := by
  have h := Stacks.AlgebraicGeometry.RingedToposHom.eqToIso_trans_pushforwardModulesIso (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f)
  exact congrArg (fun e ↦ (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).toModulesPushforwardIso.symm ≪≫
    (e ≪≫ Stacks.AlgebraicGeometry.Space.pushforwardModulesIsoModulePushforward B S hS f)) h

private theorem _root_.Stacks.AlgebraicGeometry.Space.smallEtaleToposPushforwardSpellingIso_eq_aux₃ (f : X ⟶ Y) :
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).toModulesPushforwardIso.symm ≪≫
          ((Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).toModulesPushforwardIso ≪≫
            Stacks.AlgebraicGeometry.Space.pushforwardModulesIsoModulePushforward B S hS f) =
        Stacks.AlgebraicGeometry.Space.pushforwardModulesIsoModulePushforward B S hS f :=
  Iso.symm_self_id_assoc _ _

/-- The identification of the two spellings of the direct image of modules is the component-wise
identification `AlgebraicGeometry.Space.pushforwardModulesIsoModulePushforward`, whose components
are the identity on sections. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.smallEtaleToposPushforwardSpellingIso_eq (f : X ⟶ Y) :
    Stacks.AlgebraicGeometry.Space.smallEtaleToposPushforwardSpellingIso f = Stacks.AlgebraicGeometry.Space.pushforwardModulesIsoModulePushforward B S hS f :=
  (Stacks.AlgebraicGeometry.Space.smallEtaleToposPushforwardSpellingIso_eq_trans f).trans
    ((Stacks.AlgebraicGeometry.Space.smallEtaleToposPushforwardSpellingIso_eq_aux₁ f).trans
      ((Stacks.AlgebraicGeometry.Space.smallEtaleToposPushforwardSpellingIso_eq_aux₂ f).trans
        (Stacks.AlgebraicGeometry.Space.smallEtaleToposPushforwardSpellingIso_eq_aux₃ f)))

/-- The identification of the two spellings of the direct image of modules is the transport
along their equality. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.smallEtaleToposPushforwardSpellingIso_eq_eqToIso (f : X ⟶ Y) :
    Stacks.AlgebraicGeometry.Space.smallEtaleToposPushforwardSpellingIso f =
      eqToIso (Stacks.AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward B S hS f) :=
  (Stacks.AlgebraicGeometry.Space.smallEtaleToposPushforwardSpellingIso_eq f).trans
    (Stacks.AlgebraicGeometry.Space.pushforwardModulesIsoModulePushforward_eq_eqToIso B S hS f)

/-- **The adjunction of Stacks 03D7 of the modules development is that of the morphism of small
étale ringed topoi**, transported along the identifications of the two spellings of the inverse
and direct images. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction_eq_transport (f : X ⟶ Y) :
    Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction B S hS f =
      ((Stacks.AlgebraicGeometry.RingedToposHom.pullbackAdjPushforwardModules
          (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f)).ofNatIsoLeft
        (Stacks.AlgebraicGeometry.Space.smallEtaleToposPullbackSpellingIso f)).ofNatIsoRight
        (Stacks.AlgebraicGeometry.Space.smallEtaleToposPushforwardSpellingIso f) :=
  Stacks.AlgebraicGeometry.Space.pullbackAdjPushforwardModules_ofNatIsoRight_eq (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom_toModulesHom_eq f) _ _

end Spelling

/-- **Stacks 03LX for the base change map of direct images, across the transported adjunctions of
the ringed topoi.**  For a cartesian square with `u` étale, the base change map
`u^*(t_*F) ⟶ t'_*(u'^*F)` of the modules development, read as the inverse mate across the
adjunctions of the morphisms of small étale ringed topoi transported along the identifications of
the two spellings of the inverse and direct images, is an isomorphism. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_moduleBaseChangeMap_transport {T T' U Z : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (u' : T' ⟶ T)
    (t : T ⟶ Z) (t' : T' ⟶ U)
    (u : U ⟶ Z) (sq : IsPullback u' t' t u) (hu : Stacks.AlgebraicGeometry.Space.IsEtale B S hS u.hom) :
    IsIso ((mateEquiv
      ((Stacks.AlgebraicGeometry.RingedToposHom.pullbackAdjPushforwardModules
          (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS u')).ofNatIsoLeft
        (Stacks.AlgebraicGeometry.Space.smallEtaleToposPullbackSpellingIso u') |>.ofNatIsoRight
        (Stacks.AlgebraicGeometry.Space.smallEtaleToposPushforwardSpellingIso u'))
      ((Stacks.AlgebraicGeometry.RingedToposHom.pullbackAdjPushforwardModules
          (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS u)).ofNatIsoLeft
        (Stacks.AlgebraicGeometry.Space.smallEtaleToposPullbackSpellingIso u) |>.ofNatIsoRight
        (Stacks.AlgebraicGeometry.Space.smallEtaleToposPushforwardSpellingIso u))).symm
      (TwoSquare.mk _ _ _ _
        ((Stacks.AlgebraicGeometry.Space.modulePushforwardCompIso B S hS u' t).hom ≫
          eqToHom (congrArg (fun k : T' ⟶ Z => Stacks.AlgebraicGeometry.Space.modulePushforward B S hS k) sq.w) ≫
          (Stacks.AlgebraicGeometry.Space.modulePushforwardCompIso B S hS t' u).inv))) := by
  rw [← Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction_eq_transport, ← Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction_eq_transport]
  exact Stacks.AlgebraicGeometry.Space.isIso_moduleBaseChangeMap_of_isEtale B S hS u' t' t u sq hu

section Factor

variable {X Y Z : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}

/-- The identification `g^* ⋙ f^* ≅ (f ≫ g)^*` of inverse images of modules along the morphisms
of small étale ringed topoi. -/
def _root_.Stacks.AlgebraicGeometry.Space.smallEtaleToposPullbackCompIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS g).toModulesHom.pullbackModules ⋙
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).toModulesHom.pullbackModules ≅
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS (f ≫ g)).toModulesHom.pullbackModules :=
  (Stacks.AlgebraicGeometry.RingedToposHom.pullbackModulesCompIso (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f)
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS g)).symm ≪≫
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom_compTwoIso B S hS f g).pullbackModulesIso

/-- **The identification of inverse images along a composite is conjugate to that of direct
images**, across the adjunctions of Stacks 03D7. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.conjugateEquiv_smallEtaleToposPullbackCompIso_hom (f : X ⟶ Y) (g : Y ⟶ Z) :
    conjugateEquiv
      (Stacks.AlgebraicGeometry.RingedToposHom.pullbackAdjPushforwardModules (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS (f ≫ g)))
      ((Stacks.AlgebraicGeometry.RingedToposHom.pullbackAdjPushforwardModules (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS g)).comp
        (Stacks.AlgebraicGeometry.RingedToposHom.pullbackAdjPushforwardModules (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f)))
      (Stacks.AlgebraicGeometry.Space.smallEtaleToposPullbackCompIso f g).hom =
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom_compTwoIso B S hS f g).pushforwardModulesIso.inv ≫
          (Stacks.AlgebraicGeometry.RingedToposHom.pushforwardModulesCompIso (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f)
            (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS g)).hom :=
  Stacks.AlgebraicGeometry.RingedToposHom.conjugateEquiv_pullbackModulesCompIso_inv_comp
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f) (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS g)
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom_compTwoIso B S hS f g)

/-- The identification `(f ≫ g)_* ≅ f_* ⋙ g_*` of direct images of modules along the morphisms of
small étale ringed topoi. -/
def _root_.Stacks.AlgebraicGeometry.Space.smallEtaleToposPushforwardCompIso (f : X ⟶ Y) (g : Y ⟶ Z) :=
  (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom_compTwoIso B S hS f g).pushforwardModulesIso.symm ≪≫
    Stacks.AlgebraicGeometry.RingedToposHom.pushforwardModulesCompIso (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f)
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS g)

/-- The conjugate of the inverse of the identification of inverse images along a composite is
the inverse of the identification of direct images. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.conjugateEquiv_smallEtaleToposPullbackCompIso_inv (f : X ⟶ Y) (g : Y ⟶ Z) :
    conjugateEquiv
      ((Stacks.AlgebraicGeometry.RingedToposHom.pullbackAdjPushforwardModules (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS g)).comp
        (Stacks.AlgebraicGeometry.RingedToposHom.pullbackAdjPushforwardModules (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f)))
      (Stacks.AlgebraicGeometry.RingedToposHom.pullbackAdjPushforwardModules (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS (f ≫ g)))
      (Stacks.AlgebraicGeometry.Space.smallEtaleToposPullbackCompIso f g).inv =
        (Stacks.AlgebraicGeometry.Space.smallEtaleToposPushforwardCompIso f g).inv :=
  Stacks.CategoryTheory.conjugateEquiv_inv_of_hom _ _ (Stacks.AlgebraicGeometry.Space.smallEtaleToposPullbackCompIso f g)
    (Stacks.AlgebraicGeometry.Space.smallEtaleToposPushforwardCompIso f g) (Stacks.AlgebraicGeometry.Space.conjugateEquiv_smallEtaleToposPullbackCompIso_hom f g)

/-- The conjugate of a renaming of the inverse image along an equality of morphisms is the
renaming of the direct image. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.conjugateEquiv_eqToHom_pullbackModules {k₁ k₂ : X ⟶ Z} (h : k₁ = k₂) :
    conjugateEquiv
      (Stacks.AlgebraicGeometry.RingedToposHom.pullbackAdjPushforwardModules (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS k₂))
      (Stacks.AlgebraicGeometry.RingedToposHom.pullbackAdjPushforwardModules (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS k₁))
      (eqToHom (congrArg (fun m : X ⟶ Z ↦
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS m).toModulesHom.pullbackModules) h)) =
      eqToHom (congrArg (fun m : X ⟶ Z ↦
        Stacks.AlgebraicGeometry.RingedToposHom.pushforwardModules.{u, u + 1, u, u, u + 1, u}
          (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS m)) h.symm) := by
  subst h
  exact conjugateEquiv_id _

/-- The renaming of the direct image of modules along an equality of morphisms commutes with the
identification of its two spellings. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.eqToHom_comp_smallEtaleToposPushforwardSpellingIso_hom {k₁ k₂ : X ⟶ Y} (h : k₁ = k₂) :
    eqToHom (congrArg (fun m : X ⟶ Y ↦ Stacks.AlgebraicGeometry.RingedToposHom.pushforwardModules.{u, u + 1, u, u, u + 1, u}
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS m)) h) ≫ (Stacks.AlgebraicGeometry.Space.smallEtaleToposPushforwardSpellingIso k₂).hom =
      (Stacks.AlgebraicGeometry.Space.smallEtaleToposPushforwardSpellingIso k₁).hom ≫
        eqToHom (congrArg (fun m : X ⟶ Y ↦ Stacks.AlgebraicGeometry.Space.modulePushforward B S hS m) h) := by
  subst h
  exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- **The base change square of direct images of the small étale ringed topoi is that of the
modules development**, across the identifications of the two spellings of the direct images: for
a commutative square `u' ≫ t = t' ≫ u` of algebraic spaces, the square
`u'_* ⋙ t_* ⟶ (u' ≫ t)_* = (t' ≫ u)_* ⟶ t'_* ⋙ u_*` of the ringed topoi, built from their
composition comparisons, is the square of `AlgebraicGeometry.Space.modulePushforwardCompIso`
(Stacks 03LU) conjugated by the identifications. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.smallEtaleToposPushforwardCompIso_square_eq {T T' U W : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}
    (u' : T' ⟶ T) (t : T ⟶ W) (t' : T' ⟶ U) (u : U ⟶ W) (h : u' ≫ t = t' ≫ u) :
    (Stacks.AlgebraicGeometry.Space.smallEtaleToposPushforwardCompIso u' t).inv ≫
        eqToHom (congrArg (fun m : T' ⟶ W ↦
          Stacks.AlgebraicGeometry.RingedToposHom.pushforwardModules.{u, u + 1, u, u, u + 1, u}
            (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS m)) h) ≫
        (Stacks.AlgebraicGeometry.Space.smallEtaleToposPushforwardCompIso t' u).hom =
      Functor.whiskerLeft (Stacks.AlgebraicGeometry.RingedToposHom.pushforwardModules.{u, u + 1, u, u, u + 1, u}
          (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS u'))
          (Stacks.AlgebraicGeometry.Space.smallEtaleToposPushforwardSpellingIso t).hom ≫
        Functor.whiskerRight (Stacks.AlgebraicGeometry.Space.smallEtaleToposPushforwardSpellingIso u').hom
          (Stacks.AlgebraicGeometry.Space.modulePushforward B S hS t) ≫
        ((Stacks.AlgebraicGeometry.Space.modulePushforwardCompIso B S hS u' t).hom ≫
          eqToHom (congrArg (fun k : T' ⟶ W ↦ Stacks.AlgebraicGeometry.Space.modulePushforward B S hS k) h) ≫
          (Stacks.AlgebraicGeometry.Space.modulePushforwardCompIso B S hS t' u).inv) ≫
        Functor.whiskerLeft (Stacks.AlgebraicGeometry.Space.modulePushforward B S hS t')
          (Stacks.AlgebraicGeometry.Space.smallEtaleToposPushforwardSpellingIso u).inv ≫
        Functor.whiskerRight (Stacks.AlgebraicGeometry.Space.smallEtaleToposPushforwardSpellingIso t').inv
          (Stacks.AlgebraicGeometry.RingedToposHom.pushforwardModules.{u, u + 1, u, u, u + 1, u}
            (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS u)) := by
  have hτa := Stacks.AlgebraicGeometry.RingedToposHom.TwoIso.pushforwardModulesIso_eq_pushforwardModulesIsoOfNatIso
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom_compTwoIso B S hS u' t)
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom_comp_fSharpRing B S hS u' t)
  have hτb := Stacks.AlgebraicGeometry.RingedToposHom.TwoIso.pushforwardModulesIso_eq_pushforwardModulesIsoOfNatIso
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom_compTwoIso B S hS t' u)
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom_comp_fSharpRing B S hS t' u)
  exact Stacks.CategoryTheory.baseChangeSquare_eq_of_eqToIso _ _ _ _ _ _ _ _
    (Stacks.AlgebraicGeometry.Space.smallEtaleToposPushforwardSpellingIso_eq_eqToIso u')
    (Stacks.AlgebraicGeometry.Space.smallEtaleToposPushforwardSpellingIso_eq_eqToIso t)
    (Stacks.AlgebraicGeometry.Space.smallEtaleToposPushforwardSpellingIso_eq_eqToIso t')
    (Stacks.AlgebraicGeometry.Space.smallEtaleToposPushforwardSpellingIso_eq_eqToIso u) _ _ _ _ _ _ hτa hτb _ _ _ _ _ _

/-- **Stacks 03LX across the small étale ringed topoi.**  For a cartesian square of algebraic
spaces with `u` étale, the base change map `u^*(t_*F) ⟶ t'_*(u'^*F)` of direct images of the
small étale ringed topoi — the inverse mate, under the adjunctions of Stacks 03D7, of the square
of their composition comparisons — is an isomorphism. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_mateEquiv_symm_smallEtaleToposPushforwardCompIso_square
    {T T' U W : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}
    (u' : T' ⟶ T) (t : T ⟶ W) (t' : T' ⟶ U) (u : U ⟶ W) (sq : IsPullback u' t' t u)
    (hu : Stacks.AlgebraicGeometry.Space.IsEtale B S hS u.hom) :
    IsIso ((mateEquiv
      (Stacks.AlgebraicGeometry.RingedToposHom.pullbackAdjPushforwardModules (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS u'))
      (Stacks.AlgebraicGeometry.RingedToposHom.pullbackAdjPushforwardModules (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS u))).symm
      (TwoSquare.mk _ _ _ _
        ((Stacks.AlgebraicGeometry.Space.smallEtaleToposPushforwardCompIso u' t).inv ≫
          eqToHom (congrArg (fun m : T' ⟶ W ↦
            Stacks.AlgebraicGeometry.RingedToposHom.pushforwardModules.{u, u + 1, u, u, u + 1, u}
              (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS m)) sq.w) ≫
          (Stacks.AlgebraicGeometry.Space.smallEtaleToposPushforwardCompIso t' u).hom))) := by
  have := Stacks.AlgebraicGeometry.Space.isIso_moduleBaseChangeMap_transport u' t t' u sq hu
  exact @Stacks.CategoryTheory.Adjunction.isIso_mateEquiv_symm_of_transport _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ (Stacks.AlgebraicGeometry.Space.smallEtaleToposPullbackSpellingIso u') (Stacks.AlgebraicGeometry.Space.smallEtaleToposPushforwardSpellingIso u')
    (Stacks.AlgebraicGeometry.Space.smallEtaleToposPullbackSpellingIso u) (Stacks.AlgebraicGeometry.Space.smallEtaleToposPushforwardSpellingIso u)
    (Stacks.AlgebraicGeometry.Space.smallEtaleToposPushforwardSpellingIso t) (Stacks.AlgebraicGeometry.Space.smallEtaleToposPushforwardSpellingIso t') _ _
    (Stacks.AlgebraicGeometry.Space.smallEtaleToposPushforwardCompIso_square_eq u' t t' u sq.w) this

/-- **The square of inverse images of a commutative square is conjugate to the square of direct
images**: for `u' ≫ t = t' ≫ u`, the conjugate of
`u^* ⋙ t'^* ≅ (t' ≫ u)^* = (u' ≫ t)^* ≅ t^* ⋙ u'^*` across the composite adjunctions of
Stacks 03D7 is `u'_* ⋙ t_* ≅ (u' ≫ t)_* = (t' ≫ u)_* ≅ t'_* ⋙ u_*`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.conjugateEquiv_smallEtaleToposPullbackCompIso_square {T T' U W : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}
    (u' : T' ⟶ T) (t : T ⟶ W) (t' : T' ⟶ U) (u : U ⟶ W) (h : u' ≫ t = t' ≫ u) :
    conjugateEquiv
      ((Stacks.AlgebraicGeometry.RingedToposHom.pullbackAdjPushforwardModules (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS t)).comp
        (Stacks.AlgebraicGeometry.RingedToposHom.pullbackAdjPushforwardModules (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS u')))
      ((Stacks.AlgebraicGeometry.RingedToposHom.pullbackAdjPushforwardModules (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS u)).comp
        (Stacks.AlgebraicGeometry.RingedToposHom.pullbackAdjPushforwardModules (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS t')))
      ((Stacks.AlgebraicGeometry.Space.smallEtaleToposPullbackCompIso t' u).hom ≫
        eqToHom (congrArg (fun m : T' ⟶ W ↦
          (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS m).toModulesHom.pullbackModules) h.symm) ≫
        (Stacks.AlgebraicGeometry.Space.smallEtaleToposPullbackCompIso u' t).inv) =
      (Stacks.AlgebraicGeometry.Space.smallEtaleToposPushforwardCompIso u' t).inv ≫
        eqToHom (congrArg (fun m : T' ⟶ W ↦
          Stacks.AlgebraicGeometry.RingedToposHom.pushforwardModules.{u, u + 1, u, u, u + 1, u}
            (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS m)) h) ≫
        (Stacks.AlgebraicGeometry.Space.smallEtaleToposPushforwardCompIso t' u).hom := by
  have hc := Stacks.AlgebraicGeometry.Space.conjugateEquiv_smallEtaleToposPullbackCompIso_inv u' t
  have hb := Stacks.AlgebraicGeometry.Space.conjugateEquiv_eqToHom_pullbackModules h.symm
  have ha := Stacks.AlgebraicGeometry.Space.conjugateEquiv_smallEtaleToposPullbackCompIso_hom t' u
  exact Stacks.CategoryTheory.conjugateEquiv_comp_comp_eq _ _ _ _ _ _ _ hc hb ha

/-- **The base change map of inverse images of a cartesian square with an étale side is
invertible**, for the small étale ringed topoi: the mate `t_* ⋙ u^* ⟶ u'^* ⋙ t'_*` of the square of
inverse images is invertible. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_mateEquiv_smallEtaleToposPullbackCompIso_square {T T' U W : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}
    (u' : T' ⟶ T) (t : T ⟶ W) (t' : T' ⟶ U) (u : U ⟶ W) (sq : IsPullback u' t' t u)
    (hu : Stacks.AlgebraicGeometry.Space.IsEtale B S hS u.hom) :
    IsIso (mateEquiv
      (Stacks.AlgebraicGeometry.RingedToposHom.pullbackAdjPushforwardModules (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS t))
      (Stacks.AlgebraicGeometry.RingedToposHom.pullbackAdjPushforwardModules (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS t'))
      (TwoSquare.mk _ _ _ _ ((Stacks.AlgebraicGeometry.Space.smallEtaleToposPullbackCompIso t' u).hom ≫
        eqToHom (congrArg (fun m : T' ⟶ W ↦
          (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS m).toModulesHom.pullbackModules) sq.w.symm) ≫
        (Stacks.AlgebraicGeometry.Space.smallEtaleToposPullbackCompIso u' t).inv))) :=
  Stacks.CategoryTheory.isIso_mateEquiv_natTrans_of_conjugateEquiv_eq _ _
    (Stacks.AlgebraicGeometry.RingedToposHom.pullbackAdjPushforwardModules (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS u))
    (Stacks.AlgebraicGeometry.RingedToposHom.pullbackAdjPushforwardModules (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS u')) _ _
    (Stacks.AlgebraicGeometry.Space.conjugateEquiv_smallEtaleToposPullbackCompIso_square u' t t' u sq.w)
    (Stacks.AlgebraicGeometry.Space.isIso_mateEquiv_symm_smallEtaleToposPushforwardCompIso_square u' t t' u sq hu)

/-- **Extension by zero is left adjoint to the inverse image of modules along an étale morphism**
of algebraic spaces, the inverse image being that of the morphism of small étale ringed topoi:
Stacks 03DJ read through the identification of Stacks 03LW. -/
def _root_.Stacks.AlgebraicGeometry.Space.etaleLowerShriekToposAdjunction {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : Stacks.AlgebraicGeometry.Space.IsEtale B S hS f.hom) :
    Stacks.AlgebraicGeometry.Space.etaleExtensionByZero B S hS f hf ⊣
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).toModulesHom.pullbackModules :=
  (Stacks.AlgebraicGeometry.Space.etaleModuleLowerShriekAdjunction B S hS f hf).ofNatIsoRight
    (Stacks.AlgebraicGeometry.Space.pullbackModulesIsoEtaleRestriction B S hS f hf).symm

/-- **The base change map for extension by zero**, `u'_!(t'^*F) ⟶ t^*(u_!F)`, for a commutative
square `u' ≫ t = t' ≫ u` with `u` and `u'` étale: the inverse mate, under the adjunctions of
extension by zero, of the identification `u^* ⋙ t'^* ≅ t^* ⋙ u'^*` of inverse images. -/
def _root_.Stacks.AlgebraicGeometry.Space.extensionByZeroBaseChangeModules {T T' U W : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (u' : T' ⟶ T)
    (t : T ⟶ W) (t' : T' ⟶ U) (u : U ⟶ W) (hu : Stacks.AlgebraicGeometry.Space.IsEtale B S hS u.hom)
    (hu' : Stacks.AlgebraicGeometry.Space.IsEtale B S hS u'.hom) (h : u' ≫ t = t' ≫ u) :
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS t').toModulesHom.pullbackModules ⋙
        Stacks.AlgebraicGeometry.Space.etaleExtensionByZero B S hS u' hu' ⟶
      Stacks.AlgebraicGeometry.Space.etaleExtensionByZero B S hS u hu ⋙
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS t).toModulesHom.pullbackModules :=
  ((mateEquiv (Stacks.AlgebraicGeometry.Space.etaleLowerShriekToposAdjunction u hu) (Stacks.AlgebraicGeometry.Space.etaleLowerShriekToposAdjunction u' hu')).symm
    (TwoSquare.mk _ _ _ _ ((Stacks.AlgebraicGeometry.Space.smallEtaleToposPullbackCompIso t' u).hom ≫
      eqToHom (congrArg (fun m : T' ⟶ W ↦
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS m).toModulesHom.pullbackModules) h.symm) ≫
      (Stacks.AlgebraicGeometry.Space.smallEtaleToposPullbackCompIso u' t).inv)))

/-- **Extension by zero commutes with base change** (Stacks 03DJ with 03LX): for a cartesian
square of algebraic spaces with `u` étale, the base change map `u'_!(t'^*F) ⟶ t^*(u_!F)` is an
isomorphism of modules. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_extensionByZeroBaseChangeModules {T T' U W : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}
    (u' : T' ⟶ T) (t : T ⟶ W) (t' : T' ⟶ U) (u : U ⟶ W) (sq : IsPullback u' t' t u)
    (hu : Stacks.AlgebraicGeometry.Space.IsEtale B S hS u.hom) (hu' : Stacks.AlgebraicGeometry.Space.IsEtale B S hS u'.hom) :
    IsIso (Stacks.AlgebraicGeometry.Space.extensionByZeroBaseChangeModules u' t t' u hu hu' sq.w) :=
  @Stacks.CategoryTheory.Adjunction.isIso_mateEquiv_symm_natTrans_of_isIso _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Stacks.AlgebraicGeometry.Space.etaleLowerShriekToposAdjunction u hu) (Stacks.AlgebraicGeometry.Space.etaleLowerShriekToposAdjunction u' hu')
    (Stacks.AlgebraicGeometry.RingedToposHom.pullbackAdjPushforwardModules (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS t))
    (Stacks.AlgebraicGeometry.RingedToposHom.pullbackAdjPushforwardModules (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS t')) _
    (Stacks.AlgebraicGeometry.Space.isIso_mateEquiv_smallEtaleToposPullbackCompIso_square u' t t' u sq hu)

end Factor

end AlgebraicGeometry.Space
