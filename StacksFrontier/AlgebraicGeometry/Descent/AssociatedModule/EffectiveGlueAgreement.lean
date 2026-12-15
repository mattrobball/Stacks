module

public import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.ObjRestrictRestrFunBridgeEffectivity

/-!
# The agreement of the local isomorphisms of Stacks 03DX (1) over a fibre product

The file `ObjRestrictRestrFunBridgeEffectivity.lean` (in
`StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/`) reduces the essential
surjectivity of Stacks 03DX (1) to **one** statement: that the local isomorphisms

    `𝓕^a|_{(Sch/X_i)_fppf} ≅ 𝒢|_{(Sch/X_i)_fppf}`

read off the effectivity of the descent datum agree over the fibre products `X i ×_S X j`.  Its
implementation notes name the two unconditional reductions the agreement decomposes into.  **This
file carries out both of them**, and proves the agreement in the `objRestrict` spelling:
`AlgebraicGeometry.BigFppfOver.restrictObjRestrictIso_effectiveGlueObjRestrictIso_eq`.

## The two reductions

Write `g₁ : Z ⟶ X i` and `g₂ : Z ⟶ X j` for the two projections of `Z = X i ×_S X j`, `𝓕` for
the glued module, `ι_i` for the component of the effectivity isomorphism and `lac` for
`AlgebraicGeometry.BigFppfOver.localAssociatedModuleComparison`.

* **The naturality computation.**  Restricting the local isomorphism at `X i` to `Z` gives

      `lac(g₁, (objHom (X i))^*𝓕, 03DV at 𝓕)⁻¹ ≫ (g₁^*ι_i)^a ≫ lac(g₁, 𝓕_i, e_i)`,

  which is naturality of `AlgebraicGeometry.BigFppfOver.associatedModuleObjRestrictNatIso` in the
  module and nothing else.  It is `Stacks.restrict_comparison_trans`, proved at abstract
  categories, instantiated by
  `AlgebraicGeometry.BigFppfOver.restrict_effectiveGlueObjRestrictIso`.
* **The descent condition.**  `CategoryTheory.Pseudofunctor.DescentData.Hom.comm` of the
  effectivity isomorphism identifies the two middle factors up to the transition of the canonical
  descent datum of `𝓕`; and the compatibility of Stacks 03DV with composition — the component at
  `𝓕` of `AlgebraicGeometry.BigFppfOver.NatIsoCompSquare`, unconditional by
  `…natIsoCompSquare_of_sectionsCocycle` fed `…sectionsCocycle` — identifies that transition with
  the difference of the two comparisons of the ambient module `𝓕^a`.

## Main definitions

* `AlgebraicGeometry.BigFppfOver.restrictObjRestrictIso`: the restriction of a local isomorphism
  along a morphism of the big fppf site, contracted by
  `AlgebraicGeometry.BigFppfOver.objRestrictComp`.

## Main results

* `Stacks.restrict_comparison_trans`, `Stacks.map_eq_of_comp_eq`, `Stacks.hom_comp_inv_eq` and
  `Stacks.iso_trans_eq_of_squares_map`: the category theory, at abstract categories.
* `AlgebraicGeometry.canonicalDescentFunctor_obj_obj_hom` and
  `AlgebraicGeometry.map_canonicalDescentFunctor_obj_obj_hom`: the transitions of the canonical
  descent datum of a quasi-coherent module, in the `AlgebraicGeometry.pullModComp` spelling.
* `AlgebraicGeometry.descentDataHom_conjugate_agree`: **the agreement, at abstract schemes.**
* `AlgebraicGeometry.BigFppfOver`
  `.associatedModule_map_pullModComp_comp_localAssociatedModuleComparison`: the compatibility of
  Stacks 03DV with composition, read at a module on `S`.
* `AlgebraicGeometry.BigFppfOver.restrict_effectiveGlueObjRestrictIso`: the naturality
  computation.
* `AlgebraicGeometry.BigFppfOver.associatedModule_map_memberDatum_hom` and
  `…localAssociatedModuleComparison_glue_hom_comp_inv`: the two halves of the descent condition,
  at an arbitrary pair of morphisms into two members.
* `AlgebraicGeometry.BigFppfOver.restrictObjRestrictIso_effectiveGlueObjRestrictIso_eq`: **the
  agreement of the local isomorphisms of Stacks 03DX (1) along two morphisms `a₁ : Z ⟶ X i` and
  `a₂ : Z ⟶ X j` into two members**, in the `objRestrict` spelling, unconditionally.  At the two
  projections of `X i ×_S X j` this is the agreement
  `AlgebraicGeometry.BigFppfOver.essImage_associatedModuleQcoh_of_agree` asks for, read in that
  spelling.  It is stated at an arbitrary pair because every pair factors through the fibre
  product (`AlgebraicGeometry.BigFppfOver.exists_hom_memberProd`) and because the transport
  across the bridge needs it at the pair `(A.hom ≫ a₁, A.hom ≫ a₂)` for every object `A` of the
  slice at `Z`.

## Implementation notes

Nothing here carries a `stacks` attribute.

Every statement that mentions both spellings of the pullback of sheaves of modules on a scheme —
`AlgebraicGeometry.Scheme.Modules.pullback` on one side, the pullback functor of
`AlgebraicGeometry.modulePullbackPseudofunctor` on the other — is a declaration of its own, and
the identification is performed where the schemes, the covering family and the module are
variables.  That is not decoration: at the concrete family of Stacks 03DX (1) each such
identification costs a sizeable fraction of the heartbeat budget, and a single declaration
performing four of them does not elaborate.  `AlgebraicGeometry.descentDataHom_conjugate_agree`
is where they are concentrated; its consumer matches it by first-order unification alone.

**How this reaches the `homRestr` spelling.**  The hypothesis of
`AlgebraicGeometry.BigFppfOver.essImage_associatedModuleQcoh_of_agree` is stated with `homRestr`,
the relocalization of the internal hom, while what is proved here is the equality of the two
restrictions in the `objRestrict` spelling.  `homRestr_app_eq` reduces the first to the equality,
for every object `A` of the slice at `Z`, of the components

    `(objRestrictPreimageIso θ_i).hom.val.app (op ((Over.map a₁).obj A))`

for the two members; `Stacks.SectionsComponents.pushforward_map_val_app` and
`AlgebraicGeometry.BigFppfOver.objRestrictFunctor_map_objRestrictPreimageIso` rewrite each of
those as a component of `θ_i` at an object of the big fppf site of the scheme of `X i`, and
`AlgebraicGeometry.BigFppfOver.restrictObjRestrictIso` relates the two through the components of
`AlgebraicGeometry.BigFppfOver.objRestrictComp`.  Two indices of the site occur,
`(Over.map a₁).obj A` and `CategoryTheory.Over.iteratedSliceBackward` of its image downstairs,
and they differ by `CategoryTheory.Over.w` of `a₁` together with associativity — exactly the
transport that `objRestrictComp` performs; so the identity to prove is the naturality of the
component of `θ_i` along the canonical arrow of the site that has the identity underneath,
matched against the component of `objRestrictComp`.

The delicate step is the component of `objRestrictComp`, and it is carried out in two files on
top of this one.
`StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/EffectiveGlueAgreementBridge.lean`
exhibits that component as restriction along a reassociation arrow of the site, and
`StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/EffectiveGlueAgreementTransport.lean`
assembles the transport and closes the clause.  What they must avoid, and what every statement
added here must avoid too, is a statement in which the elaborator has to *discover* that the
sections of two restrictions are the sections of the module itself: neither

    `((objRestrictComp B S hS g).app M).hom.val.app (Opposite.op W) = M.val.map u.op`

nor the underlying carrier-type identification

    `↥(((objRestrict B S hS T ⋙ objRestrict B _ _ (Over.mk g.left)).obj M).val.obj (op W)) =
      ↥(M.val.obj (op (Over.mk ((W.hom ≫ g.left) ≫ T.hom))))`

fits in the heartbeat budget, because the base of the inner restriction is
`AlgebraicGeometry.BigFppfOver.objScheme` of `T` and the identification of
`AlgebraicGeometry.BigFppfOver.structureSheaf` there with the restriction of the structure sheaf
of the whole site unfolds a semireducible definition.  The same identification *one* restriction
deep is cheap — `((objRestrict B S hS T).obj M).val.obj (op V) =
M.val.obj (op ((Over.map T.hom).obj V))` is `rfl` in a second — so the composite is reached by
composing two instances of that single-step identity stated with the base as a variable, and
every statement downstream carries it as an explicit `cast`: the design of
`StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SectionsComponentsInduced.lean`.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03DV](https://stacks.math.columbia.edu/tag/03DV)
* [Stacks Project, Tag 023T](https://stacks.math.columbia.edu/tag/023T)
* [Stacks Project, Tag 023B](https://stacks.math.columbia.edu/tag/023B)
-/

@[expose] public section

open CategoryTheory Opposite

universe t v' v u' u w

namespace Stacks

section Abstract

variable {𝔄 : Type*} [Category 𝔄] {𝔅 : Type*} [Category 𝔅] {ℭ : Type*} [Category ℭ]
  {𝔛 : Type*} [Category 𝔛] {𝔵 : Type*} [Category 𝔵]
  {P : 𝔄 ⥤ 𝔅} {P' : 𝔄 ⥤ ℭ} {Q : 𝔅 ⥤ ℭ} (κ : P ⋙ Q ≅ P')
  {aX : 𝔛 ⥤ 𝔅} {aZ : 𝔵 ⥤ ℭ} {pb : 𝔛 ⥤ 𝔵} (N : pb ⋙ aZ ≅ aX ⋙ Q)

/-- **The restriction of a transported comparison, abstractly.**  The conjugate by `κ` of a
comparison `aX.obj F₀ ≅ P.obj M` corrected by an isomorphism `ι : F₀ ≅ F₁` and a second
comparison `e : aX.obj F₁ ≅ P.obj G` is the composite of the two transported comparisons with
the image of `ι`.  This is naturality of `N` at `ι` and nothing else. -/
public theorem restrict_comparison_trans {F₀ F₁ : 𝔛} {M G : 𝔄} (ι : F₀ ≅ F₁)
    (d : aX.obj F₀ ≅ P.obj M) (e : aX.obj F₁ ≅ P.obj G) :
    (κ.app M).symm ≪≫ Q.mapIso (d.symm ≪≫ aX.mapIso ι ≪≫ e) ≪≫ κ.app G =
      (N.app F₀ ≪≫ Q.mapIso d ≪≫ κ.app M).symm ≪≫ aZ.mapIso (pb.mapIso ι) ≪≫
        (N.app F₁ ≪≫ Q.mapIso e ≪≫ κ.app G) := by
  have key : N.inv.app F₀ ≫ aZ.map (pb.map ι.hom) ≫ N.hom.app F₁ = Q.map (aX.map ι.hom) := by
    rw [show aZ.map (pb.map ι.hom) ≫ N.hom.app F₁ = (pb ⋙ aZ).map ι.hom ≫ N.hom.app F₁ from rfl,
      N.hom.naturality ι.hom, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
    rfl
  refine Iso.ext ?_
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
    Functor.mapIso_hom, Functor.mapIso_inv, Functor.map_comp, Category.assoc]
  rw [reassoc_of% key]

end Abstract

/-- **An identity between composites is carried by a functor**, in the orientation that keeps the
two factors apart.  This is `CategoryTheory.Functor.map_comp` twice; it is stated at abstract
categories so that no composition at a concrete category of sheaves of modules has to be
recognized through its instance. -/
public theorem map_eq_of_comp_eq {𝒞 : Type*} [Category 𝒞] {𝒟 : Type*} [Category 𝒟]
    (A : 𝒞 ⥤ 𝒟) {a b c d : 𝒞} (u : a ⟶ b) (v : b ⟶ d) (x : a ⟶ c) (y : c ⟶ d)
    (h : u ≫ v = x ≫ y) : A.map u ≫ A.map v = A.map x ≫ A.map y :=
  (A.map_comp u v).symm.trans ((congrArg A.map h).trans (A.map_comp x y))

/-- **Two comparisons with a common target are related by the composite of two comparisons with
a common source**, as soon as both are compatible with one comparison out of that source. -/
public theorem hom_comp_inv_eq {𝒞 : Type*} [Category 𝒞] {U₁ U₂ V R : 𝒞} (L₁ : U₁ ≅ V)
    (L₂ : U₂ ≅ V) (NZ : R ≅ V) (c₁ : R ≅ U₁) (c₂ : R ≅ U₂)
    (h₁ : c₁.hom ≫ L₁.hom = NZ.hom) (h₂ : c₂.hom ≫ L₂.hom = NZ.hom) :
    L₁.hom ≫ L₂.inv = c₁.inv ≫ c₂.hom := by
  have hL₁ : L₁.hom = c₁.inv ≫ NZ.hom := by rw [← h₁, Iso.inv_hom_id_assoc]
  rw [hL₁, Category.assoc, ← h₂, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- **The algebra of the combination step.**  A square `h` in a category, carried by a functor
`A`, together with comparisons `L₁`, `L₂` out of the two sources and `K₁`, `K₂` out of the two
targets: the two conjugates agree as soon as `A.map v` is the composite of the comparisons of the
targets and the composite of the comparisons of the sources is `A.map x`.

Everything is phrased with `A.map` of a morphism of the source category, which is what lets a
consumer match it against a goal by first-order unification alone: the four morphisms are read
off the goal, and the only identification left is the one between the square's own factors and
their spellings in the goal. -/
public theorem iso_trans_eq_of_squares_map {𝒞 : Type*} [Category 𝒞] {𝒟 : Type*} [Category 𝒟]
    (A : 𝒞 ⥤ 𝒟) {a b c d : 𝒞} {V Y : 𝒟} (L₁ : A.obj a ≅ V) (L₂ : A.obj c ≅ V)
    (K₁ : A.obj b ≅ Y) (K₂ : A.obj d ≅ Y) (u : a ⟶ b) (v : b ⟶ d) (x : a ⟶ c) (y : c ⟶ d)
    (hv : A.map v = K₁.hom ≫ K₂.inv) (ht : L₁.hom ≫ L₂.inv = A.map x)
    (h : u ≫ v = x ≫ y) :
    L₁.inv ≫ A.map u ≫ K₁.hom = L₂.inv ≫ A.map y ≫ K₂.hom := by
  have hm := map_eq_of_comp_eq A u v x y h
  rw [hv, ← ht] at hm
  simpa using congr(L₁.inv ≫ $hm ≫ K₂.hom)

end Stacks

namespace AlgebraicGeometry

/-- **The transitions of the canonical descent datum of a quasi-coherent module**, in the
`AlgebraicGeometry.pullModComp` spelling: the transition over an object mapping to two members
of the family is the inverse of the comparison of iterated pullbacks at the first index followed
by the comparison at the second. -/
public theorem _root_.Stacks.AlgebraicGeometry.canonicalDescentFunctor_obj_obj_hom {Iw : Type t} {S : Scheme.{u}}
    {Y : Iw → Scheme.{u}} (f : ∀ i, Y i ⟶ S)
    (W : (SheafOfModules.isQuasicoherent S.ringCatSheaf).FullSubcategory)
    {V : Scheme.{u}} (q : V ⟶ S) (i j : Iw) (f₁ : V ⟶ Y i) (f₂ : V ⟶ Y j)
    (h₁ : f₁ ≫ f i = q) (h₂ : f₂ ≫ f j = q) :
    (((Stacks.AlgebraicGeometry.canonicalDescentFunctor f).obj W).obj).hom q f₁ f₂ h₁ h₂ =
      (Stacks.AlgebraicGeometry.pullModComp f₁ (f i) q h₁ W.obj).inv ≫ (Stacks.AlgebraicGeometry.pullModComp f₂ (f j) q h₂ W.obj).hom := rfl

/-- **The pullback functor of the pullback pseudofunctor is the pullback of modules**, on
morphisms.  The two spellings are the same functor; the identity is recorded at arbitrary
morphisms of schemes, where it is `rfl` at no cost. -/
public theorem _root_.Stacks.AlgebraicGeometry.modulePullbackPseudofunctor_map_toFunctor_map {Y Z : Scheme.{u}} (f : Y ⟶ Z)
    {M N : Z.Modules} (φ : M ⟶ N) :
    (Scheme.Modules.pullback f).map φ =
      (Stacks.AlgebraicGeometry.modulePullbackPseudofunctor.map f.op.toLoc).toFunctor.map φ := rfl

/-- **The same, carried by a functor and split** into the two comparisons. -/
public theorem _root_.Stacks.AlgebraicGeometry.map_canonicalDescentFunctor_obj_obj_hom {Iw : Type t} {S : Scheme.{u}}
    {Y : Iw → Scheme.{u}} (f : ∀ i, Y i ⟶ S)
    (W : (SheafOfModules.isQuasicoherent S.ringCatSheaf).FullSubcategory)
    {V : Scheme.{u}} (q : V ⟶ S) (i j : Iw) (f₁ : V ⟶ Y i) (f₂ : V ⟶ Y j)
    (h₁ : f₁ ≫ f i = q) (h₂ : f₂ ≫ f j = q)
    {𝒟 : Type*} [CategoryTheory.Category 𝒟] (A : V.Modules ⥤ 𝒟) :
    A.map ((((Stacks.AlgebraicGeometry.canonicalDescentFunctor f).obj W).obj).hom q f₁ f₂ h₁ h₂) =
      A.map (Stacks.AlgebraicGeometry.pullModComp f₁ (f i) q h₁ W.obj).inv ≫
        A.map (Stacks.AlgebraicGeometry.pullModComp f₂ (f j) q h₂ W.obj).hom :=
  (congrArg A.map (Stacks.AlgebraicGeometry.canonicalDescentFunctor_obj_obj_hom f W q i j f₁ f₂ h₁ h₂)).trans
    (A.map_comp _ _)

/-- **The agreement of two transported comparisons over a morphism of descent data, abstractly.**
Let `Ψ` be a morphism from the canonical descent datum of a quasi-coherent module `W` to a
descent datum `D`, let `V` be a scheme mapping to two members of the family, let `A` be any
functor out of the modules on `V`, and let `L₁`, `L₂` and `K₁`, `K₂` be comparisons of the
images under `A` of the two pullbacks of `W` and of the two components of `D`.  If `A` carries
the transition of `D` to the composite of the comparisons of the components (`hv`), and the
composite of the comparisons of the pullbacks of `W` is the transition of the canonical datum
(`ht`), then the two conjugates of the components of `Ψ` agree.

Every identification between the two spellings of the pullback of sheaves of modules on a scheme
and every unfolding of the canonical descent datum happens here, where the schemes, the family
and the module are variables; a consumer at a concrete site matches the statement by first-order
unification alone. -/
public theorem _root_.Stacks.AlgebraicGeometry.descentDataHom_conjugate_agree {Iw : Type t} {S : Scheme.{u}}
    {Y : Iw → Scheme.{u}} (f : ∀ i, Y i ⟶ S)
    (W : (SheafOfModules.isQuasicoherent S.ringCatSheaf).FullSubcategory)
    {D : Stacks.AlgebraicGeometry.modulePullbackPseudofunctor.DescentData f}
    (Ψ : ((Stacks.AlgebraicGeometry.canonicalDescentFunctor f).obj W).obj ⟶ D)
    {V : Scheme.{u}} (q : V ⟶ S) (i j : Iw) (f₁ : V ⟶ Y i) (f₂ : V ⟶ Y j)
    (h₁ : f₁ ≫ f i = q) (h₂ : f₂ ≫ f j = q)
    {𝒟 : Type*} [CategoryTheory.Category 𝒟] (A : V.Modules ⥤ 𝒟) {Vt Yt : 𝒟}
    (L₁ : A.obj ((Scheme.Modules.pullback f₁).obj
      ((Scheme.Modules.pullback (f i)).obj W.obj)) ≅ Vt)
    (L₂ : A.obj ((Scheme.Modules.pullback f₂).obj
      ((Scheme.Modules.pullback (f j)).obj W.obj)) ≅ Vt)
    (K₁ : A.obj ((Scheme.Modules.pullback f₁).obj (D.obj i)) ≅ Yt)
    (K₂ : A.obj ((Scheme.Modules.pullback f₂).obj (D.obj j)) ≅ Yt)
    (hv : A.map (D.hom q f₁ f₂ h₁ h₂) = K₁.hom ≫ K₂.inv)
    (ht : L₁.hom ≫ L₂.inv =
      A.map (Stacks.AlgebraicGeometry.pullModComp f₁ (f i) q h₁ W.obj).inv ≫
        A.map (Stacks.AlgebraicGeometry.pullModComp f₂ (f j) q h₂ W.obj).hom) :
    L₁.inv ≫ A.map ((Scheme.Modules.pullback f₁).map (Ψ.hom i)) ≫ K₁.hom =
      L₂.inv ≫ A.map ((Scheme.Modules.pullback f₂).map (Ψ.hom j)) ≫ K₂.hom :=
  Stacks.iso_trans_eq_of_squares_map A L₁ L₂ K₁ K₂
    ((Scheme.Modules.pullback f₁).map (Ψ.hom i)) (D.hom q f₁ f₂ h₁ h₂)
    ((((Stacks.AlgebraicGeometry.canonicalDescentFunctor f).obj W).obj).hom q f₁ f₂ h₁ h₂)
    ((Scheme.Modules.pullback f₂).map (Ψ.hom j)) hv
    (ht.trans (Stacks.AlgebraicGeometry.map_canonicalDescentFunctor_obj_obj_hom f W q i j f₁ f₂ h₁ h₂ A).symm)
    (Ψ.comm q f₁ f₂ h₁ h₂)

end AlgebraicGeometry

namespace AlgebraicGeometry.BigFppfOver

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **The restriction of a local isomorphism along a morphism of the big fppf site.**  An
isomorphism of the restrictions of two modules to the big fppf site of the scheme of `T` is
carried to `T'` by restricting along `g : T' ⟶ T` and contracting the iterated restriction with
`AlgebraicGeometry.BigFppfOver.objRestrictComp`. -/
public noncomputable def _root_.Stacks.AlgebraicGeometry.BigFppfOver.restrictObjRestrictIso {T T' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (g : T' ⟶ T)
    {M N : SheafOfModules.{u} (Stacks.AlgebraicGeometry.BigFppfOver.structureSheaf B S hS)}
    (θ : (Stacks.AlgebraicGeometry.BigFppfOver.objRestrict B S hS T).obj M ≅ (Stacks.AlgebraicGeometry.BigFppfOver.objRestrict B S hS T).obj N) :
    (Stacks.AlgebraicGeometry.BigFppfOver.objRestrict B S hS T').obj M ≅ (Stacks.AlgebraicGeometry.BigFppfOver.objRestrict B S hS T').obj N :=
  ((Stacks.AlgebraicGeometry.BigFppfOver.objRestrictComp B S hS g).app M).symm ≪≫
    (Stacks.AlgebraicGeometry.BigFppfOver.objRestrict B (Stacks.AlgebraicGeometry.BigFppfOver.objScheme B S hS T) (Stacks.AlgebraicGeometry.BigFppfOver.contains_objScheme B S hS T)
      (Over.mk g.left)).mapIso θ ≪≫ (Stacks.AlgebraicGeometry.BigFppfOver.objRestrictComp B S hS g).app N

/-- **The compatibility of Stacks 03DV with composition, read at a module on `S`.**  The
comparison of Stacks 03DV at `T'` is the comparison of iterated pullbacks followed by the
comparison `AlgebraicGeometry.BigFppfOver.localAssociatedModuleComparison` at `g` of the local
datum of `𝓕^a` on `T` supplied by Stacks 03DV itself.

This is the component at `𝓕` of `AlgebraicGeometry.BigFppfOver.NatIsoCompSquare`, which
`AlgebraicGeometry.BigFppfOver.natIsoCompSquare_of_sectionsCocycle` proves unconditionally. -/
public theorem _root_.Stacks.AlgebraicGeometry.BigFppfOver.associatedModule_map_pullModComp_comp_localAssociatedModuleComparison
    {T T' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (g : T' ⟶ T) (𝓕 : S.Modules) :
    (Stacks.AlgebraicGeometry.BigFppfOver.associatedModule B (Stacks.AlgebraicGeometry.BigFppfOver.objScheme B S hS T') (Stacks.AlgebraicGeometry.BigFppfOver.contains_objScheme B S hS T')).map
          (Stacks.AlgebraicGeometry.pullModComp (Stacks.AlgebraicGeometry.BigFppfOver.objHom B (Stacks.AlgebraicGeometry.BigFppfOver.objScheme B S hS T) (Stacks.AlgebraicGeometry.BigFppfOver.contains_objScheme B S hS T)
              (Over.mk g.left)) (Stacks.AlgebraicGeometry.BigFppfOver.objHom B S hS T) (Stacks.AlgebraicGeometry.BigFppfOver.objHom B S hS T')
            (Stacks.AlgebraicGeometry.BigFppfOver.objHom_comp B S hS g) 𝓕).hom ≫
        (Stacks.AlgebraicGeometry.BigFppfOver.localAssociatedModuleComparison B S hS ((Stacks.AlgebraicGeometry.BigFppfOver.associatedModule B S hS).obj 𝓕) g
          ((Scheme.Modules.pullback (Stacks.AlgebraicGeometry.BigFppfOver.objHom B S hS T)).obj 𝓕)
          ((Stacks.AlgebraicGeometry.BigFppfOver.associatedModuleObjRestrictNatIso B S hS T).app 𝓕)).hom =
      ((Stacks.AlgebraicGeometry.BigFppfOver.associatedModuleObjRestrictNatIso B S hS T').app 𝓕).hom := by
  have hsq := NatTrans.congr_app
    (congrArg Iso.hom (Stacks.AlgebraicGeometry.BigFppfOver.natIsoCompSquare_of_sectionsCocycle B S hS g (Stacks.AlgebraicGeometry.BigFppfOver.sectionsCocycle B S hS g))) 𝓕
  have hc0 : (Stacks.AlgebraicGeometry.pullModComp (Stacks.AlgebraicGeometry.BigFppfOver.objHom B (Stacks.AlgebraicGeometry.BigFppfOver.objScheme B S hS T) (Stacks.AlgebraicGeometry.BigFppfOver.contains_objScheme B S hS T)
          (Over.mk g.left)) (Stacks.AlgebraicGeometry.BigFppfOver.objHom B S hS T) (Stacks.AlgebraicGeometry.BigFppfOver.objHom B S hS T')
        (Stacks.AlgebraicGeometry.BigFppfOver.objHom_comp B S hS g) 𝓕).hom =
      (Scheme.Modules.pullbackCongr (Stacks.AlgebraicGeometry.BigFppfOver.objHom_comp B S hS g)).inv.app 𝓕 ≫
        (Scheme.Modules.pullbackComp (Stacks.AlgebraicGeometry.BigFppfOver.objHom B (Stacks.AlgebraicGeometry.BigFppfOver.objScheme B S hS T)
          (Stacks.AlgebraicGeometry.BigFppfOver.contains_objScheme B S hS T) (Over.mk g.left)) (Stacks.AlgebraicGeometry.BigFppfOver.objHom B S hS T)).inv.app 𝓕 :=
    congrArg Iso.inv (Stacks.AlgebraicGeometry.pullModComp_symm_app (Stacks.AlgebraicGeometry.BigFppfOver.objHom B (Stacks.AlgebraicGeometry.BigFppfOver.objScheme B S hS T)
      (Stacks.AlgebraicGeometry.BigFppfOver.contains_objScheme B S hS T) (Over.mk g.left)) (Stacks.AlgebraicGeometry.BigFppfOver.objHom B S hS T)
      (Stacks.AlgebraicGeometry.BigFppfOver.objHom B S hS T') (Stacks.AlgebraicGeometry.BigFppfOver.objHom_comp B S hS g) 𝓕)
  rw [show ((Stacks.AlgebraicGeometry.BigFppfOver.associatedModuleObjRestrictNatIso B S hS T').app 𝓕).hom =
      (Stacks.AlgebraicGeometry.BigFppfOver.associatedModuleObjRestrictNatIso B S hS T').hom.app 𝓕 from rfl, ← hsq]
  simp only [Stacks.AlgebraicGeometry.BigFppfOver.localAssociatedModuleComparison, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.app_hom, Functor.mapIso_hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerRight_inv, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
    NatTrans.comp_app, Category.id_comp]
  rw [hc0]
  congr 1

variable {I : Type w} (X : I → Stacks.AlgebraicGeometry.BigFppfOver B S hS) (G : SheafOfModules.{u} (Stacks.AlgebraicGeometry.BigFppfOver.structureSheaf B S hS))
  (F : ∀ i, (Stacks.AlgebraicGeometry.BigFppfOver.objScheme B S hS (X i)).Modules) (hF : ∀ i, (F i).IsQuasicoherent)
  (e : ∀ i, (Stacks.AlgebraicGeometry.BigFppfOver.associatedModule B (Stacks.AlgebraicGeometry.BigFppfOver.objScheme B S hS (X i))
    (Stacks.AlgebraicGeometry.BigFppfOver.contains_objScheme B S hS (X i))).obj (F i) ≅ (Stacks.AlgebraicGeometry.BigFppfOver.objRestrict B S hS (X i)).obj G)

/-- **The naturality computation**: the restriction of the local isomorphism of Stacks 03DX (1)
at `X i` along `g : Z ⟶ X i` is the comparison at `g` of the local datum of `𝓕^a` on `X i`
supplied by Stacks 03DV, inverted, followed by the pullback of the component of the effectivity
isomorphism and by the comparison at `g` of the given local datum of `𝒢`. -/
public theorem _root_.Stacks.AlgebraicGeometry.BigFppfOver.restrict_effectiveGlueObjRestrictIso
    (heff : (Stacks.AlgebraicGeometry.BigFppfOver.memberQcohDatum B S hS X G F hF e).IsEffective) (i : I)
    {Z : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (g : Z ⟶ X i) :
    Stacks.AlgebraicGeometry.BigFppfOver.restrictObjRestrictIso B S hS g
        (Stacks.AlgebraicGeometry.BigFppfOver.effectiveGlueObjRestrictIso B S hS X G F hF e heff i) =
      (Stacks.AlgebraicGeometry.BigFppfOver.localAssociatedModuleComparison B S hS
          ((Stacks.AlgebraicGeometry.BigFppfOver.associatedModule B S hS).obj (Stacks.AlgebraicGeometry.BigFppfOver.effectiveGlueModule B S hS X G F hF e heff)) g
          ((Scheme.Modules.pullback (Stacks.AlgebraicGeometry.BigFppfOver.objHom B S hS (X i))).obj
            (Stacks.AlgebraicGeometry.BigFppfOver.effectiveGlueModule B S hS X G F hF e heff))
          ((Stacks.AlgebraicGeometry.BigFppfOver.associatedModuleObjRestrictNatIso B S hS (X i)).app
            (Stacks.AlgebraicGeometry.BigFppfOver.effectiveGlueModule B S hS X G F hF e heff))).symm ≪≫
        (Stacks.AlgebraicGeometry.BigFppfOver.associatedModule B (Stacks.AlgebraicGeometry.BigFppfOver.objScheme B S hS Z) (Stacks.AlgebraicGeometry.BigFppfOver.contains_objScheme B S hS Z)).mapIso
            ((Scheme.Modules.pullback (Stacks.AlgebraicGeometry.BigFppfOver.objHomOver B S hS g)).mapIso
              (Stacks.AlgebraicGeometry.BigFppfOver.effectiveGlueComponentIso B S hS X G F hF e heff i)) ≪≫
          Stacks.AlgebraicGeometry.BigFppfOver.localAssociatedModuleComparison B S hS G g (F i) (e i) :=
  Stacks.restrict_comparison_trans (Stacks.AlgebraicGeometry.BigFppfOver.objRestrictComp B S hS g)
    (Stacks.AlgebraicGeometry.BigFppfOver.associatedModuleObjRestrictNatIso B (Stacks.AlgebraicGeometry.BigFppfOver.objScheme B S hS (X i))
      (Stacks.AlgebraicGeometry.BigFppfOver.contains_objScheme B S hS (X i)) (Over.mk g.left))
    (Stacks.AlgebraicGeometry.BigFppfOver.effectiveGlueComponentIso B S hS X G F hF e heff i)
    ((Stacks.AlgebraicGeometry.BigFppfOver.associatedModuleObjRestrictNatIso B S hS (X i)).app
      (Stacks.AlgebraicGeometry.BigFppfOver.effectiveGlueModule B S hS X G F hF e heff)) (e i)

/-- **The transition of the datum of Stacks 03DX (1) over an object mapping to two members,
read through Stacks 03DV.**  Its associated module on the scheme of `Z` is the comparison of
Stacks 03DV at `a₁` followed by the inverse of the comparison at `a₂`.

Every pair of morphisms into two members factors through the fibre product by
`AlgebraicGeometry.BigFppfOver.exists_hom_memberProd`, so the identification holds at an
arbitrary pair and not only at the two projections. -/
public theorem _root_.Stacks.AlgebraicGeometry.BigFppfOver.associatedModule_map_memberDatum_hom {Z : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {i j : I}
    (a₁ : Z ⟶ X i) (a₂ : Z ⟶ X j) :
    (Stacks.AlgebraicGeometry.BigFppfOver.associatedModule B (Stacks.AlgebraicGeometry.BigFppfOver.objScheme B S hS Z) (Stacks.AlgebraicGeometry.BigFppfOver.contains_objScheme B S hS Z)).map
        (X := (Scheme.Modules.pullback (Stacks.AlgebraicGeometry.BigFppfOver.objHomOver B S hS a₁)).obj (F i))
        (Y := (Scheme.Modules.pullback (Stacks.AlgebraicGeometry.BigFppfOver.objHomOver B S hS a₂)).obj (F j))
        ((Stacks.AlgebraicGeometry.BigFppfOver.memberDatum B S hS X G F hF e).hom (Stacks.AlgebraicGeometry.BigFppfOver.objHom B S hS Z)
          (Stacks.AlgebraicGeometry.BigFppfOver.objHomOver B S hS a₁) (Stacks.AlgebraicGeometry.BigFppfOver.objHomOver B S hS a₂)
          (Stacks.AlgebraicGeometry.BigFppfOver.objHom_comp B S hS a₁) (Stacks.AlgebraicGeometry.BigFppfOver.objHom_comp B S hS a₂)) =
      (Stacks.AlgebraicGeometry.BigFppfOver.localAssociatedModuleComparison B S hS G a₁ (F i) (e i)).hom ≫
        (Stacks.AlgebraicGeometry.BigFppfOver.localAssociatedModuleComparison B S hS G a₂ (F j) (e j)).inv := by
  obtain ⟨m, hm₁, hm₂⟩ := Stacks.AlgebraicGeometry.BigFppfOver.exists_hom_memberProd B S hS X a₁ a₂
  exact (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.associatedModule B (Stacks.AlgebraicGeometry.BigFppfOver.objScheme B S hS Z) (Stacks.AlgebraicGeometry.BigFppfOver.contains_objScheme B S hS Z)).map
      (Stacks.AlgebraicGeometry.BigFppfOver.memberDatum_hom_eq_transitionIso B S hS X G F hF e m hm₁.symm hm₂.symm
        (Stacks.AlgebraicGeometry.BigFppfOver.objHom B S hS Z) (Stacks.AlgebraicGeometry.BigFppfOver.objHom_comp B S hS a₁) (Stacks.AlgebraicGeometry.BigFppfOver.objHom_comp B S hS a₂))).trans
    (Stacks.AlgebraicGeometry.BigFppfOver.associatedModule_map_transitionIso B S hS G a₁ a₂ (hF i) (e i) (hF j) (e j))

/-- The component of the effectivity isomorphism, read as a component of the isomorphism of
descent data it is formed from. -/
public theorem _root_.Stacks.AlgebraicGeometry.BigFppfOver.effectiveGlueComponentIso_hom
    (heff : (Stacks.AlgebraicGeometry.BigFppfOver.memberQcohDatum B S hS X G F hF e).IsEffective) (i : I) :
    (Stacks.AlgebraicGeometry.BigFppfOver.effectiveGlueComponentIso B S hS X G F hF e heff i).hom =
      (Stacks.AlgebraicGeometry.BigFppfOver.effectiveGlueDatumIso B S hS X G F hF e heff).hom.hom i := rfl

/-- **The two comparisons of the ambient module at two morphisms into two members differ by the
transition of the canonical descent datum of the glued module.**  Both are compatible, by
`AlgebraicGeometry.BigFppfOver`
`.associatedModule_map_pullModComp_comp_localAssociatedModuleComparison`, with the comparison of
Stacks 03DV at `Z` itself. -/
public theorem _root_.Stacks.AlgebraicGeometry.BigFppfOver.localAssociatedModuleComparison_glue_hom_comp_inv
    (heff : (Stacks.AlgebraicGeometry.BigFppfOver.memberQcohDatum B S hS X G F hF e).IsEffective) {Z : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {i j : I}
    (a₁ : Z ⟶ X i) (a₂ : Z ⟶ X j) :
    (Stacks.AlgebraicGeometry.BigFppfOver.localAssociatedModuleComparison B S hS
        ((Stacks.AlgebraicGeometry.BigFppfOver.associatedModule B S hS).obj (Stacks.AlgebraicGeometry.BigFppfOver.effectiveGlueModule B S hS X G F hF e heff)) a₁
        ((Scheme.Modules.pullback (Stacks.AlgebraicGeometry.BigFppfOver.objHom B S hS (X i))).obj
          (Stacks.AlgebraicGeometry.BigFppfOver.effectiveGlueModule B S hS X G F hF e heff))
        ((Stacks.AlgebraicGeometry.BigFppfOver.associatedModuleObjRestrictNatIso B S hS (X i)).app
          (Stacks.AlgebraicGeometry.BigFppfOver.effectiveGlueModule B S hS X G F hF e heff))).hom ≫
      (Stacks.AlgebraicGeometry.BigFppfOver.localAssociatedModuleComparison B S hS
          ((Stacks.AlgebraicGeometry.BigFppfOver.associatedModule B S hS).obj (Stacks.AlgebraicGeometry.BigFppfOver.effectiveGlueModule B S hS X G F hF e heff)) a₂
          ((Scheme.Modules.pullback (Stacks.AlgebraicGeometry.BigFppfOver.objHom B S hS (X j))).obj
            (Stacks.AlgebraicGeometry.BigFppfOver.effectiveGlueModule B S hS X G F hF e heff))
          ((Stacks.AlgebraicGeometry.BigFppfOver.associatedModuleObjRestrictNatIso B S hS (X j)).app
            (Stacks.AlgebraicGeometry.BigFppfOver.effectiveGlueModule B S hS X G F hF e heff))).inv =
      (Stacks.AlgebraicGeometry.BigFppfOver.associatedModule B (Stacks.AlgebraicGeometry.BigFppfOver.objScheme B S hS Z) (Stacks.AlgebraicGeometry.BigFppfOver.contains_objScheme B S hS Z)).map
          (Stacks.AlgebraicGeometry.pullModComp (Stacks.AlgebraicGeometry.BigFppfOver.objHomOver B S hS a₁) (Stacks.AlgebraicGeometry.BigFppfOver.memberStructureHom B S hS X i)
            (Stacks.AlgebraicGeometry.BigFppfOver.objHom B S hS Z) (Stacks.AlgebraicGeometry.BigFppfOver.objHom_comp B S hS a₁)
            (Functor.essImage.witness heff).obj).inv ≫
        (Stacks.AlgebraicGeometry.BigFppfOver.associatedModule B (Stacks.AlgebraicGeometry.BigFppfOver.objScheme B S hS Z) (Stacks.AlgebraicGeometry.BigFppfOver.contains_objScheme B S hS Z)).map
          (Stacks.AlgebraicGeometry.pullModComp (Stacks.AlgebraicGeometry.BigFppfOver.objHomOver B S hS a₂) (Stacks.AlgebraicGeometry.BigFppfOver.memberStructureHom B S hS X j)
            (Stacks.AlgebraicGeometry.BigFppfOver.objHom B S hS Z) (Stacks.AlgebraicGeometry.BigFppfOver.objHom_comp B S hS a₂)
            (Functor.essImage.witness heff).obj).hom :=
  Stacks.hom_comp_inv_eq _ _
    ((Stacks.AlgebraicGeometry.BigFppfOver.associatedModuleObjRestrictNatIso B S hS Z).app (Stacks.AlgebraicGeometry.BigFppfOver.effectiveGlueModule B S hS X G F hF e heff))
    ((Stacks.AlgebraicGeometry.BigFppfOver.associatedModule B (Stacks.AlgebraicGeometry.BigFppfOver.objScheme B S hS Z) (Stacks.AlgebraicGeometry.BigFppfOver.contains_objScheme B S hS Z)).mapIso
      (Stacks.AlgebraicGeometry.pullModComp (Stacks.AlgebraicGeometry.BigFppfOver.objHomOver B S hS a₁) (Stacks.AlgebraicGeometry.BigFppfOver.objHom B S hS (X i)) (Stacks.AlgebraicGeometry.BigFppfOver.objHom B S hS Z)
        (Stacks.AlgebraicGeometry.BigFppfOver.objHom_comp B S hS a₁) (Stacks.AlgebraicGeometry.BigFppfOver.effectiveGlueModule B S hS X G F hF e heff)))
    ((Stacks.AlgebraicGeometry.BigFppfOver.associatedModule B (Stacks.AlgebraicGeometry.BigFppfOver.objScheme B S hS Z) (Stacks.AlgebraicGeometry.BigFppfOver.contains_objScheme B S hS Z)).mapIso
      (Stacks.AlgebraicGeometry.pullModComp (Stacks.AlgebraicGeometry.BigFppfOver.objHomOver B S hS a₂) (Stacks.AlgebraicGeometry.BigFppfOver.objHom B S hS (X j)) (Stacks.AlgebraicGeometry.BigFppfOver.objHom B S hS Z)
        (Stacks.AlgebraicGeometry.BigFppfOver.objHom_comp B S hS a₂) (Stacks.AlgebraicGeometry.BigFppfOver.effectiveGlueModule B S hS X G F hF e heff)))
    (Stacks.AlgebraicGeometry.BigFppfOver.associatedModule_map_pullModComp_comp_localAssociatedModuleComparison B S hS a₁
      (Stacks.AlgebraicGeometry.BigFppfOver.effectiveGlueModule B S hS X G F hF e heff))
    (Stacks.AlgebraicGeometry.BigFppfOver.associatedModule_map_pullModComp_comp_localAssociatedModuleComparison B S hS a₂
      (Stacks.AlgebraicGeometry.BigFppfOver.effectiveGlueModule B S hS X G F hF e heff))

/-- **The restrictions of the local isomorphisms of Stacks 03DX (1) along two morphisms into two
members agree.**  Everything the agreement needs is now in place: the naturality computation
`AlgebraicGeometry.BigFppfOver.restrict_effectiveGlueObjRestrictIso` rewrites each restriction as
a comparison of Stacks 03DV conjugating the component of the effectivity isomorphism;
`CategoryTheory.Pseudofunctor.DescentData.Hom.comm` of that isomorphism, read through Stacks 03DV
by `AlgebraicGeometry.BigFppfOver.associatedModule_map_memberDatum_hom`, identifies the two
conjugates up to the transition of the canonical descent datum of the glued module; and the
compatibility of Stacks 03DV with composition — the component at `𝓕` of
`AlgebraicGeometry.BigFppfOver.NatIsoCompSquare`, unconditional by
`…natIsoCompSquare_of_sectionsCocycle` — identifies that transition with the difference of the
two comparisons of the ambient module `𝓕^a`.

Taken at the two projections of `X i ×_S X j` this is the agreement that
`AlgebraicGeometry.BigFppfOver.essImage_associatedModuleQcoh_of_agree` asks for, read in the
`objRestrict` spelling. -/
public theorem _root_.Stacks.AlgebraicGeometry.BigFppfOver.restrictObjRestrictIso_effectiveGlueObjRestrictIso_eq
    (heff : (Stacks.AlgebraicGeometry.BigFppfOver.memberQcohDatum B S hS X G F hF e).IsEffective) {Z : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {i j : I}
    (a₁ : Z ⟶ X i) (a₂ : Z ⟶ X j) :
    Stacks.AlgebraicGeometry.BigFppfOver.restrictObjRestrictIso B S hS a₁
        (Stacks.AlgebraicGeometry.BigFppfOver.effectiveGlueObjRestrictIso B S hS X G F hF e heff i) =
      Stacks.AlgebraicGeometry.BigFppfOver.restrictObjRestrictIso B S hS a₂
        (Stacks.AlgebraicGeometry.BigFppfOver.effectiveGlueObjRestrictIso B S hS X G F hF e heff j) := by
  rw [Stacks.AlgebraicGeometry.BigFppfOver.restrict_effectiveGlueObjRestrictIso, Stacks.AlgebraicGeometry.BigFppfOver.restrict_effectiveGlueObjRestrictIso]
  refine Iso.ext ?_
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  exact Stacks.AlgebraicGeometry.descentDataHom_conjugate_agree (Stacks.AlgebraicGeometry.BigFppfOver.memberStructureHom B S hS X)
    (Functor.essImage.witness heff) (Stacks.AlgebraicGeometry.BigFppfOver.effectiveGlueDatumIso B S hS X G F hF e heff).hom
    (Stacks.AlgebraicGeometry.BigFppfOver.objHom B S hS Z) i j (Stacks.AlgebraicGeometry.BigFppfOver.objHomOver B S hS a₁) (Stacks.AlgebraicGeometry.BigFppfOver.objHomOver B S hS a₂)
    (Stacks.AlgebraicGeometry.BigFppfOver.objHom_comp B S hS a₁) (Stacks.AlgebraicGeometry.BigFppfOver.objHom_comp B S hS a₂)
    (Stacks.AlgebraicGeometry.BigFppfOver.associatedModule B (Stacks.AlgebraicGeometry.BigFppfOver.objScheme B S hS Z) (Stacks.AlgebraicGeometry.BigFppfOver.contains_objScheme B S hS Z)) _ _ _ _
    (Stacks.AlgebraicGeometry.BigFppfOver.associatedModule_map_memberDatum_hom B S hS X G F hF e a₁ a₂)
    (Stacks.AlgebraicGeometry.BigFppfOver.localAssociatedModuleComparison_glue_hom_comp_inv B S hS X G F hF e heff a₁ a₂)

end AlgebraicGeometry.BigFppfOver

end
